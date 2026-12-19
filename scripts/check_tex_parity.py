"""Verify exact parity between LaTeX table cells in paper/main.tex and verify/certificate.json.

Also enforces strict manuscript hygiene:
  - zero non-ASCII bytes
  - zero '--' or Unicode em/en dashes
  - zero /srv/ or local path leaks
  - zero hardcoded 40-char commit SHAs
  - single \\documentclass declaration
"""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
TEX_PATH = ROOT / "paper" / "main.tex"
CERT_PATH = ROOT / "verify" / "certificate.json"


def check_hygiene(text: str) -> None:
    non_ascii = [ch for ch in text if ord(ch) > 127]
    assert not non_ascii, f"Non-ASCII characters found: {non_ascii[:10]}"
    assert text.count(r"\documentclass") == 1, "Expected exactly 1 \\documentclass"
    assert "/srv/" not in text, "Found /srv/ leak in main.tex"
    assert "C:\\Users" not in text, "Found Windows path leak in main.tex"
    assert "—" not in text and "–" not in text, "Found Unicode dash in main.tex"
    assert "--" not in text, "Found '--' in main.tex"
    # Check for hardcoded 40-hex commit SHAs (exclude SHA256 which are 64-hex if any; actually zero hex hashes inside paper/main.tex!)
    hex40 = re.findall(r"\b[0-9a-f]{40}\b", text)
    assert not hex40, f"Found hardcoded 40-hex SHA in main.tex: {hex40}"
    assert "axiom-free" not in text.lower(), "Avoid vague 'axiom-free' phrasing in main.tex"
    assert "Lluís" not in text, "Author name must have no accent (Lluis Eriksson)"


def parse_table_rows(text: str, marker_begin: str, marker_end: str) -> list[list[str]]:
    start = text.index(marker_begin)
    end = text.index(marker_end, start)
    block = text[start:end]
    rows = []
    for raw in block.splitlines():
        line = raw.strip()
        if not line or line.startswith("%"):
            continue
        if any(line.startswith(cmd) for cmd in (r"\begin", r"\end", r"\toprule", r"\midrule", r"\bottomrule", r"\caption", r"\label")):
            continue
        if "&" in line and r"\\" in line:
            body = line.split(r"\\")[0]
            cells = [c.strip().strip("$") for c in body.split("&")]
            rows.append(cells)
    return rows


def main() -> int:
    text = TEX_PATH.read_text(encoding="utf-8")
    cert = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    check_hygiene(text)

    # Table 1: Theorem 1 classification (V, K1, codim)
    t1_rows = parse_table_rows(text, "% BEGIN_TABLE_THM1", "% END_TABLE_THM1")
    assert len(t1_rows) == len(cert["thm1_table"]), f"Table 1 rows {len(t1_rows)} != {len(cert['thm1_table'])}"
    for cells, entry in zip(t1_rows, cert["thm1_table"]):
        m_str = "(" + ",".join(str(x) for x in entry["m3"]) + ")"
        assert cells[0].replace(" ", "") == m_str, f"T1 m mismatch: {cells[0]} vs {m_str}"
        assert int(cells[1]) == entry["dim"]
        assert int(cells[2]) == entry["dim_V_H"]
        assert int(cells[3]) == entry["dim_V_S"]
        assert int(cells[4]) == entry["dim_K1_H"]
        assert int(cells[5]) == entry["dim_K1_S"]
        assert int(cells[6]) == entry["codim_K1_H"]
        assert int(cells[7]) == entry["codim_K1_S"]
        verdict = "Iso" if entry["expected_iso"] else "Non-iso"
        assert cells[8] == verdict, f"T1 verdict mismatch: {cells[8]} vs {verdict}"

    # Table 2: Theorem 1 explicit isomorphism bracket checks
    t2_rows = parse_table_rows(text, "% BEGIN_TABLE_ISO", "% END_TABLE_ISO")
    assert len(t2_rows) == len(cert["thm1_isomorphism_checks"])
    for cells, entry in zip(t2_rows, cert["thm1_isomorphism_checks"]):
        m_str = "(" + ",".join(str(x) for x in entry["m"]) + ")"
        assert cells[0].replace(" ", "") == m_str
        assert int(cells[1]) == entry["dim"]
        assert int(cells[2]) == entry["bracket_pairs_verified"]
        assert int(cells[3]) == entry["mismatches"]

    # Table 3: Theorem 2 contact algebra splitting
    t3_rows = parse_table_rows(text, "% BEGIN_TABLE_THM2", "% END_TABLE_THM2")
    assert len(t3_rows) == len(cert["thm2_contact_table"])
    for cells, entry in zip(t3_rows, cert["thm2_contact_table"]):
        m_str = "(" + ",".join(str(x) for x in entry["m"]) + ")"
        assert int(cells[0]) == entry["n"]
        assert cells[1].replace(" ", "") == m_str
        assert int(cells[2]) == entry["dim_A"]
        assert int(cells[3]) == entry["dim_ker_DK"]
        assert int(cells[4]) == entry["dim_im_DK"]
        assert int(cells[5]) == entry["dim_K"]
        assert int(cells[6]) == entry["dim_K_prime"]
        assert int(cells[7]) == entry["expected_dim_N"]
        assert int(cells[8]) == entry["expected_dim_quot"]

    # Table 4: Lean 4.36.0 theorem list check (35 theorems)
    t4_rows = parse_table_rows(text, "% BEGIN_TABLE_LEAN", "% END_TABLE_LEAN")
    assert len(t4_rows) == 35, f"Lean table has {len(t4_rows)} rows, expected 35"

    print(f"TEX_PARITY_OK: T1={len(t1_rows)} T2={len(t2_rows)} T3={len(t3_rows)} T4={len(t4_rows)} HYGIENE=OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
