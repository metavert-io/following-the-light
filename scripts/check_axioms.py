#!/usr/bin/env python3
"""Print the axioms of every solution theorem and fail on anything nonstandard.

Run from the repository root after `lake build`:

    python3 scripts/check_axioms.py            # all targets below
    python3 scripts/check_axioms.py mo_76832   # only targets whose module contains this text

For each target the script writes a small Lean file that imports the module, re-states the
theorem's expected type with every name taken from the root namespace (the same statement guard
Left to Solve's checker appends, so a file that proved something else would not compile), and
asks `#print axioms`. It runs that file with `lake env lean` and accepts only the axioms
propext, Classical.choice and Quot.sound. `sorryAx`, a new `axiom` or `Lean.ofReduceBool`
(native_decide) would show up in the list and fail the check.
"""
import os
import re
import subprocess
import sys
import tempfile

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# (module, theorem, guard): the guard is a type the theorem must have, or None.
TARGETS = [
    ("mo_76832", "OMA.solution", "type_of% @_root_.OMA.S_mo_76832.main"),
    ("mo_171439", "OMA.solution", "type_of% @_root_.OMA.S_mo_171439.main"),
    ("mo_350565", "OMA.solution", "type_of% @_root_.OMA.S_mo_350565.main"),
    ("mo_89807", "OMA.solution", "type_of% @_root_.OMA.S_mo_89807.main"),
    ("mo_500956", "OMA.disproof", "¬ (type_of% @_root_.OMA.S_mo_500956.main)"),
    ("mo_35017", "OMA.solution", "type_of% @_root_.OMA.S_mo_35017.main"),
    ("mo_309912", "OMA.solution", "type_of% @_root_.OMA.S_mo_309912.main"),
    ("mo_332167", "OMA.solution", "type_of% @_root_.OMA.S_mo_332167.main"),
    # Appendix: the reduction R1 of the illumination conjecture and the proof of its step H1.
    ("OMAReductions.R_wpc_illumination_conjecture_R1", "OMA.R_wpc_illumination_conjecture_R1.main",
     "_root_.OMA.R_wpc_illumination_conjecture_R1.H1 → _root_.OMA.R_wpc_illumination_conjecture_R1.H2 → "
     "type_of% @_root_.OMA.S_wpc_illumination_conjecture.main"),
    ("wpc_illumination_conjecture_R1_H1", "OMA.solution", "_root_.OMA.R_wpc_illumination_conjecture_R1.H1"),
    # Toolkits: one or two headline theorems each.
    ("Rays", "Rays.four_lit_faces", None),
    ("Rays", "Rays.mt_hit_iff", None),
    ("RigidMotions", "RigidMotions.quatMat_surjective", None),
    ("PlanarGraphs", "PlanarGraphs.not_isPlaneDrawing_K5", None),
    ("PlanarGraphs", "PlanarGraphs.not_isPlaneDrawing_K33", None),
    ("SphereGeometry", "SphereGeometry.arrangement_six_pieces", None),
    ("SphereGeometry", "SphereGeometry.not_isSphereDrawing_K5", None),
    ("Refraction", "Refraction.not_rayEquationFromSnell", None),
    ("ConfocalQuadrics", "Sol35017.jacobi_system", None),
    ("Discrepancy", "Discrepancy.schmidt_anchored", None),
    ("Halton", "Halton.halton_discrepancy", None),
    ("Illumination", "Illumination.levi_full", None),
    ("SolidAngle", "SolidAngle.girard", None),
    ("SolidAngle", "SolidAngle.van_oosterom_strackee", None),
    ("SolidAngle", "SolidAngle.Simplex.minSolidAngle_bounds", None),
    ("SolidAngle", "SolidAngle.Simplex.lower_order_attained", None),
    ("SolidAngle", "SolidAngle.Simplex.upper_order_attained", None),
    # Partial result for mo-389307 (the 3-cube needs five chord maps). No guard: the statement's `main`
    # is not proved, and these files copy its definitions instead of importing it.
    ("CubeTheorem", "CubeChord.honest_dirs5", None),
    ("CubeTheorem", "CubeChord.no_closed_chain_dirs5", None),
    ("CubeTheorem", "CubeChord.cube_five", None),
    ("CubeTheorem", "CubeChord.cube_main_honest", None),
    ("CubeTheorem", "CubeChord.cube_main", None),
    ("CubeTheorem", "CubeChord.cube_le_three", None),
    ("CubeTheorem", "CubeChord.cube_not_three", None),
    ("CubeTheorem", "CubeChord.admissible_iff_ne_zero", None),
    ("XRayBound", "CubeChord.alone_of_not_xrayed", None),
    ("XRayBound", "CubeChord.xrayed_of_no_closed_chain", None),
]


def check(module, theorem, guard):
    marker = "AXIOM_REPORT_" + module.replace(".", "_")
    lines = [f"import {module}", ""]
    if guard:
        lines.append(f"example : {guard} := _root_.{theorem}")
    lines += [f'#print "{marker}"', f"#print axioms {theorem}", ""]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as f:
        f.write("\n".join(lines))
        path = f.name
    try:
        run = subprocess.run(["lake", "env", "lean", path], capture_output=True, text=True, cwd=ROOT)
    finally:
        os.unlink(path)
    log = run.stdout + run.stderr
    if run.returncode != 0 or re.search(r":\d+:\d+: error", log):
        return False, "does not compile:\n" + log[-3000:]
    cut = log.rfind(marker)
    if cut < 0:
        return False, "no axiom report:\n" + log[-3000:]
    log = log[cut + len(marker):]
    name = re.escape("'" + theorem + "'")
    if re.search(name + r" does not depend on any axioms", log):
        return True, "no axioms"
    m = re.search(name + r" depends on axioms: \[(.*?)\]", log, re.S)
    if not m:
        return False, "no axiom report:\n" + log[-3000:]
    axioms = [a.strip() for a in m.group(1).replace("\n", " ").split(",") if a.strip()]
    bad = sorted(set(axioms) - ALLOWED)
    text = "[" + ", ".join(axioms) + "]"
    return (not bad), (text if not bad else text + "  NOT ALLOWED: " + ", ".join(bad))


def main():
    only = sys.argv[1:]
    targets = [t for t in TARGETS if not only or any(o in t[0] for o in only)]
    if not targets:
        print("no target matches", only)
        return 2
    failed = 0
    for module, theorem, guard in targets:
        ok, detail = check(module, theorem, guard)
        print(f"{'ok  ' if ok else 'FAIL'} {module:48} {theorem:42} {detail}", flush=True)
        failed += not ok
    print(f"\n{len(targets) - failed} of {len(targets)} targets use only propext, Classical.choice, Quot.sound.")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
