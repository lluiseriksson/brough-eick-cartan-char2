"""Pytest suite (Layer 3) for the Brough-Eick (2015) resolution repository."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
PYTHON = sys.executable


def test_zero_float_replay_and_ast():
    proc = subprocess.run(
        [PYTHON, "verify/verify_zero_float.py", "--check"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    assert "VERIFY_OK" in proc.stdout
    assert "AST_AUDIT=(0,0,0)" in proc.stdout
    assert "REPLAY=BYTE_IDENTICAL" in proc.stdout


def test_certificate_theorem1_disproof_and_classification():
    cert = json.loads((ROOT / "verify" / "certificate.json").read_text(encoding="utf-8"))
    assert cert["status"] == "VERIFY_OK"
    assert cert["ast_audit"] == [0, 0, 0]
    t1 = cert["thm1_table"]
    assert len(t1) == 13
    disproofs = [r for r in t1 if not r["expected_iso"]]
    assert [r["m3"] for r in disproofs] == [[2, 1, 2], [3, 1, 2], [2, 1, 3], [2, 2, 2]]
    for r in disproofs:
        assert r["dim_K1_H"] != r["dim_K1_S"]
        if r["m3"][1] == 1:
            assert r["codim_K1_H"] == 11 and r["codim_K1_S"] == 9
        else:
            assert r["codim_K1_H"] == 12 and r["codim_K1_S"] == 11
    isos = [r for r in t1 if r["expected_iso"]]
    for r in isos:
        assert r["min_m1_m3"] == 1
        assert r["weisfeiler_H"] == r["weisfeiler_S"]


def test_certificate_explicit_isomorphism_and_ker_div():
    cert = json.loads((ROOT / "verify" / "certificate.json").read_text(encoding="utf-8"))
    for row in cert["thm1_isomorphism_checks"]:
        assert row["mismatches"] == 0
        assert row["bracket_pairs_verified"] == row["dim"] * (row["dim"] - 1) // 2
    for row in cert["thm1_ker_div_checks"]:
        assert row["codim_in_ker_div"] == 3


def test_certificate_theorem2_contact_splitting():
    cert = json.loads((ROOT / "verify" / "certificate.json").read_text(encoding="utf-8"))
    for row in cert["thm2_contact_table"]:
        m = row["m"]
        mn = m[-1]
        assert row["dim_ker_DK"] == (1 << mn)
        assert row["dim_im_DK"] == row["dim_A"] - (1 << mn)
        assert row["dim_K"] == (1 << mn) * ((1 << sum(m[:-1])) - 2)
        if row["n"] == 3 and m[:2] == [1, 1]:
            assert row["dim_K_prime"] == 0
        else:
            assert row["dim_K_prime"] == row["dim_K"]


def test_certificate_h2_perfection_and_nilpotency():
    cert = json.loads((ROOT / "verify" / "certificate.json").read_text(encoding="utf-8"))
    for row in cert["h2_perfection_and_quotient"]:
        assert row["perfect"] is True
        assert row["dim_W1_prime"] == (1 << row["m2"]) - 1
        assert row["dim_N_H"] == (1 << row["m2"]) - 1
    for row in cert["nilpotency_class_checks"]:
        assert row["lcs_dims"][-1] == 0
        assert row["nilpotency_class"] <= (1 << row["mn"])


def test_hp_check_independent_verifier():
    proc = subprocess.run(
        [PYTHON, "verify/hp_check.py"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    data = json.loads(proc.stdout)
    assert data["status"] == "HP_CHECK_OK"
    assert data["gf4_check"]["deg_minus2_independent"] is True


def test_tex_parity_and_hygiene():
    proc = subprocess.run(
        [PYTHON, "scripts/check_tex_parity.py"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    )
    assert "TEX_PARITY_OK" in proc.stdout


def test_sha256sums_manifest():
    manifest = ROOT / "SHA256SUMS"
    if not manifest.exists():
        return
    raw = manifest.read_bytes()
    assert b"\r" not in raw, "SHA256SUMS must use LF line endings"
    for line in raw.decode("utf-8").splitlines():
        if not line.strip():
            continue
        expected, rel = line.split("  ", 1)
        p = ROOT / rel
        assert p.exists(), f"Missing file in SHA256SUMS: {rel}"
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        assert actual == expected, f"SHA256 mismatch for {rel}: {actual} != {expected}"
