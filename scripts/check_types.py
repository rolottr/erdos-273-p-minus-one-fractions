"""Check the pinned definitions and compare the two proposition texts verbatim."""
import hashlib
import json
import subprocess
from pathlib import Path


def require(ok, label):
    if not ok:
        raise SystemExit("Mismatch: " + label)


def pinned(path, digest):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, str(path))
    return data.decode()


def proposition(text, header):
    require(text.count(header) == 1, header)
    return text.split(header)[1].split(" :=", 1)[0]


deps = Path(".lake/packages")
for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    path = deps / package["name"]
    rev = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    require(rev == package["rev"], package["name"])
    subprocess.run(["git", "-C", path, "diff", "--quiet", "HEAD", "--", "*.lean"], check=True)

fc = deps / "formal_conjectures"
pinned(fc / "FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean",
       "7709679df239310a0a3b6e277bb3cfd82a3ceac5cdf9cb8533de6780e0813821")
source = pinned(fc / "FormalConjectures/ErdosProblems/273.lean",
                "4887dcf4ac24df1cc8d5aa6364d13c97186dfd87bce9289645e9cebd22522426")
bridge = Path("Bridge.lean").read_text()
three = proposition(source, "theorem erdos_273.variants.three : ")
main = proposition(source, "theorem erdos_273 : ")
require(three == proposition(bridge, "theorem matches_three : "), "matches_three")
require(three == proposition(Path("Selfridge.lean").read_text(), "theorem variants.three : "),
        "variants.three")
require(main == proposition(bridge, "theorem conditional_main {rows : Checked.Table} "
                            "{tree : Checked.CoverTree}\n    (h : Checked.accept 5 rows tree) : "),
        "conditional_main")
require(main == proposition(Path("Erdos273.lean").read_text(),
                            "theorem of_certificate {rows : Table} {t : CoverTree} "
                            "(h : accept 5 rows t) :\n    "), "of_certificate")
print("PASS pinned packages, covering definitions and both upstream propositions")
