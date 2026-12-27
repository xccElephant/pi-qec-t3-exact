# Exact Minimum Length of Three-Error-Correcting Permutation-Invariant Qubit Codes: $n_{\min}^{\mathrm{PI}}(3) = 37$

**Author:** Chucheng Xiang (`xcc2020@mail.ustc.edu.cn`, ORCID: [`0009-0000-3310-5528`](https://orcid.org/0009-0000-3310-5528))  
**Preprint:** [`paper/paper.pdf`](paper/paper.pdf) ([LaTeX source](paper/paper.tex)) · [aiXiv:2612.02960](https://aixiv.online/abs/2612.02960)  
**Zenodo DOI:** [`10.5281/zenodo.25003938`](https://doi.org/10.5281/zenodo.25003938) (Concept DOI: [`10.5281/zenodo.25003937`](https://doi.org/10.5281/zenodo.25003937), [Record `25003938`](https://zenodo.org/records/25003938))  
**Repository:** `https://github.com/xccElephant/pi-qec-t3-exact`

---

## Main Result

We rigorously establish that the exact minimum physical block length of a fully permutation-invariant quantum error-correcting code $\mathcal{C} \subseteq \mathrm{Sym}^n(\mathbb{C}^2)$ encoding one logical qubit ($K = 2$) and correcting arbitrary errors on at most $t = 3$ qubits is

$$n_{\min}^{\mathrm{PI}}(3) = 37.$$

This resolves the $t = 3$ case of Conjecture 3.1 of Bond, Minář, Ozols, Safavi-Naini, and Visnevskyi (`arXiv:2603.10981v1`), predicting $n_{\min}^{\mathrm{PI}}(t) = 3t^2 + 3t + 1$, and closes the entire previously open interval $13 \le n_{\min}^{\mathrm{PI}}(3) \le 43$ (quantum Singleton bound $13$ versus Aydin–Alekseyev–Barg 2024 explicit $43$-qubit code).

All claims hold over arbitrary complex Dicke amplitudes, both parities of $n$, and degenerate (impure, $c(E) \neq 0$) codes, with **zero floating-point trust** across all $37$ block lengths:

| Lengths $n$ | Proof Method / Certificate | Cert Size (`.gz`) | Pure-Stdlib Replay | Lean 4.36.0 + `leanchecker` |
| :---: | :--- | :---: | :---: | :---: |
| $1\dots 12$ | Quantum Singleton bound ($n \ge 4t + 1$) | Analytic | — | `PIQEC/Lower/Singleton.lean` |
| $13\dots 32$ | 20 exact rational $\mathrm{SU}(2)$ scalar Farkas LP certificates | `2.5 KB` | `0.19s` | `PIQEC/Lower/N13..N32.lean` |
| $33, 34$ | 2 exact rational 3-copy $\mathrm{SU}(2)$ + PPT $LDL^T$ certificates | `41 KB` / `46 KB` | `9.95s` / `11.71s` | `PIQEC/Lower/N33, N34.lean` |
| $35, 36$ | 2 exact rational 4-copy $(2,2)$ pure-state $\wedge^2(\mathrm{range}(P))$ + $L \le 12$ KL4 + $\Theta_{34}$ $LL^T + \mathrm{SDD}$ certificates | `6.80 MB` / `7.56 MB` | `793.4s` / `943.8s` | Modular plug-in ready |
| $37$ | Exact rational quadratic Banach/Krawczyk existence + exact $\mathbb{Q}$-span over all 84 Pauli weight classes ($w \le 6$) | `2.2 KB` / `3.7 KB` | `< 1s` | `PIQEC/Upper/Upper37.lean` |

---

## Zero-Dependency Verification (Python 3.12+ Standard Library Only)

Requires only Python 3.12+ (**zero third-party packages** — no `numpy`, no `scipy`, no `mpmath`, and zero floating-point arithmetic in verification):

```bash
# 1. Verify SHA-256 checksums of all certificates, scripts, and paper files
sha256sum -c SHA256SUMS.txt

# 2. Run 4-copy soundness negative regression suite under both -I and -O
#    (verifies crafted n=7, t=1 empty-S-block counterexample and tampered blocks are rejected)
python3 -I scripts/test_4copy_negative_regressions.py
python3 -O scripts/test_4copy_negative_regressions.py

# 3. Fast exact verification (~42s, safe under -O):
#    - All 20 scalar LP certificates (n = 13..32)
#    - Both 3-copy SU(2)+PPT LDL^T certificates (n = 33, 34)
#    - Both Banach/Krawczyk existence certificates + 84-class Pauli Q-span (n = 37)
#    - Full 4-copy verifier check on the t = 2 control (n = 18) + n = 35, 36 cert integrity
python3 -I -O scripts/verify_all.py --fast

# 4. Full exact verification across EVERY length n = 13..37:
#    - Parallel mode runs n = 35 and n = 36 concurrently (~16 min on 2 cores)
python3 -I -O scripts/verify_all.py --parallel
```

Individual verifiers can also be invoked directly (all checks are unconditional and never rely on `assert`):
- `python3 -I -O scripts/verify_scalar_lp_13_32.py` (`~0.2s`)
- `python3 -I -O scripts/verify_3copy_n33_n34.py` (`~24s`)
- `python3 -I -O scripts/verify_n37_existence.py` (`< 1s`)
- `python3 -I -O scripts/test_4copy_negative_regressions.py` (`~35s`)
- `python3 -I -O scripts/verify_4copy_n35_n36.py --control` (`~16s`, `n = 18, t = 2` validation)
- `python3 -I -O scripts/verify_4copy_n35_n36.py --n35` (`~13 min`)
- `python3 -I -O scripts/verify_4copy_n35_n36.py --n36` (`~16 min`)

---

## Lean 4.36.0 + `leanchecker` Verification ($35 \le n_{\min}^{\mathrm{PI}}(3) \le 37$)

The `lean/` directory contains a complete, self-contained 141-file Lean 4.36.0 + Mathlib (`v4.36.0`) formalization proving

```lean
theorem PIQEC.pi_qec_t3_certified_bounds :
    (∀ n : ℕ, n ≤ 34 → ¬ piCodeExists n 3) ∧ piCodeExists 37 3
```

directly from the computational-basis Pauli and permutation-invariance definitions (`PIQEC/Defs.lean`), with zero `sorry`, zero `native_decide`, zero custom axioms (strictly `[propext, Classical.choice, Quot.sound]`), and independent kernel replay verified by `leanchecker`:

```bash
# Static hygiene scan (0 sorry / admit / axiom / native_decide / unsafe / extern)
python3 lean/scripts/check_hygiene.py

# Build and externally kernel-check PIQEC.Main
cd lean
lake exe cache get
lake build PIQEC.Main
lake env leanchecker PIQEC.Main
```

---

## Archive Contents and SHA-256 Checksums

Every file in `certificates/` is compact gzipped JSON well under GitHub's 100 MB limit (max `7.56 MB`, total `15 MB`):

| File | Size | SHA-256 |
| --- | :---: | --- |
| `certificates/exact_rational_scalar_lp_certs_t3_n13_32.json.gz` | `2.5 KB` | `0bc6864ffd44e93d648c597b89aec147aee33cae451b7a17c9516e75af939c8d` |
| `certificates/exact_ldlt_cert_n33_t3.json.gz` | `40.2 KB` | `45c9f4897700e98e86f7a79bd6f3f63801bcd74a1d038ee2b5b3c0294b475751` |
| `certificates/exact_ldlt_cert_n34_t3.json.gz` | `45.3 KB` | `2855988e0b4f1bf254e2b9168a53db3c777c5d745b0937ccbb1918ef4c5c7b47` |
| `certificates/exact_rational_4copy_cert_n35_t3.json.gz` | `6.80 MB` | `b50675c375707461d4c2b41804e12b20da115ac4e7f3a958034cd6841f527ba5` |
| `certificates/exact_rational_4copy_cert_n36_t3.json.gz` | `7.56 MB` | `7b04197a6295c82c27fff16188d15fadd9ce3db5354738c0b62c85db2a508246` |
| `certificates/exact_rational_cert_n37_t3_compact.json.gz` | `2.2 KB` | `babd8f9a8e555ebfa6c0cf7e057be61a78e456fe33900534a768fd87d52a634d` |
| `certificates/exact_rational_cert_n37_t3.json.gz` | `3.7 KB` | `b3f4b1eb216bc7326be1b825f4216a8fc9dc8a581dc19d161ac63ba58d9f403c` |
| `certificates/exact_rational_4copy_cert_n18_t2.json.gz` | `179.2 KB` | `5adbbe28ebaf2551b5200fd5d7bb10ff579be7f0e51590382f61aea9962eb0b3` |
| `paper/paper.tex` | `54.4 KB` | `86a12f7867305ed6808c3bb2cf257041c06284b65b8246bcf19cabd9395556d5` |
| `paper/paper.pdf` | `450.2 KB` | `22fc32163b3b48efbaf198b8bbd77236ae2d564ba8fce3808bf878296310b195` |

---

## Provenance and AI-Assistance Disclosure

AI-assisted coding and mathematical reasoning tools assisted with SDP engineering, certificate extraction, Lean 4 proof scripting, and manuscript preparation under the direction and review of Chucheng Xiang. No mathematical result relies on any AI system: all lower-bound certificates ($n = 13..36$) and the existence proof ($n = 37$) are exact rational proofs verified with zero floating-point operations in pure Python standard library, and the two-sided theorem $35 \le n_{\min}^{\mathrm{PI}}(3) \le 37$ is independently verified by the Lean 4.36.0 kernel and `leanchecker`.

## Citation

See [`CITATION.cff`](CITATION.cff) or cite:

```bibtex
@misc{xiang2026piqect3,
  author       = {Xiang, Chucheng},
  title        = {Exact Minimum Length of Three-Error-Correcting Permutation-Invariant Qubit Codes: $n_{\min}^{\mathrm{PI}}(3) = 37$},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/xccElephant/pi-qec-t3-exact}},
  doi          = {10.5281/zenodo.25003937},
  note         = {Preprint, exact rational certificates, and Lean 4.36.0 formalization, v2.0.0; aiXiv:2612.02960}
}
```

## License

Released under the [MIT License](LICENSE).
