"""Recompute in a scratch directory, checking faults and restored inputs."""
import runpy
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKETS = ROOT / "gate0"


def check(ok, message):
    if not ok:
        raise SystemExit(message)


def run(cmd, *args, fault=False, control=False):
    p = subprocess.run([*cmd, *args], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, text=True)
    ok = p.returncode == (10 if fault else 0)
    if fault:
        ok &= "VIOLATION:" in p.stdout
    if control:
        ok &= "CONTROL_OK" in p.stdout.splitlines()
    check(ok, f"Unexpected result from {cmd} {args} ({p.returncode})\n{p.stdout}")
    return p.stdout


def compare(path):
    check(path.read_bytes() == (PACKETS / path.parent.name / path.name).read_bytes(),
          f"Changed calculation: {path.parent.name}/{path.name}")


def check_tables(path):
    v = runpy.run_path(str(path))
    source = v["source"](*v["verify"](v["TEST"], 3)[:2], 3)
    check(source == (ROOT / "Selfridge.lean").read_text(), "Selfridge table or tree mismatch")
    half = v["verify_half"](v["HALF"])[2]
    text = (ROOT / "Half.lean").read_text()
    check(text[text.index("def rows16"):text.index("\n\ntheorem half_cover")] == half,
          "Half table or tree mismatch")
    check(set(q for q, _ in v["HALF"]) == runpy.run_path(str(PACKETS / "blocks/verify.py"))["FIXED"],
          "Reserved moduli mismatch")
    check(v["HALF"] == runpy.run_path(str(PACKETS / "layouts/verify.py"))["QO16_PAIRS"],
          "Parity translate mismatch")


def verify(work):
    packets = shutil.copytree(PACKETS, work / "gate0")
    check_tables(packets / "tables/verify.py")
    modes = {"crosscheck": ["--write-constants"], "head": ["--emit"]}
    faults = {"tables": "threshold hole duplicate composite large residue half".split(),
              "head": ["layout", "margin", "seed"]}
    for name in ("tables", "seed", "cut", "blocks", "periods", "head", "crosscheck", "layouts"):
        folder = packets / name
        cmd = [sys.executable, "-B", folder / "verify.py"]
        (folder / "constants.json").unlink()
        if name == "head":
            (folder / "pivots.json").unlink()
        output = run(cmd, *modes.get(name, []))
        compare(folder / "constants.json")
        if name in {"crosscheck", "layouts"}:
            # Their self-tests run multiple negative cases and restore all inputs.
            run(cmd, "--self-test", control=True)
        else:
            for case in faults.get(name, ["fault"]):
                run(cmd, "--self-test", case, fault=True)
            run(cmd, "--self-test", *(["control"] if name in faults else []), control=True)
        if name == "head":
            compare(folder / "pivots.json")
            check(run(cmd, "--table") == (packets / "crosscheck/s11_asc_2048.txt").read_text(),
                  "Split table mismatch")
            replay = [sys.executable, "-B", folder / "replay.py"]
            run(replay, "--self-test", fault=True)
            run(replay, "--self-test", "control", control=True)
        if name in {"seed", "blocks"}:
            exe = work / name
            subprocess.run(["g++", "-std=c++17", "-O3", "-fsanitize=undefined",
                            "-fno-sanitize-recover=all", folder / "recount.cpp", "-o", exe], check=True)
            prefix = "bounds " if name == "seed" else "replay "
            expected = [s for s in output.splitlines() if s.startswith(prefix)]
            check(len(expected) == 1 and run([exe]).splitlines() == expected, f"{name} recount")
            run([exe], "--self-test", "fault", fault=True)
            run([exe], "--self-test", control=True)
        print(f"PASS {name} arithmetic, planted faults and controls", flush=True)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        verify(Path(tmp))
