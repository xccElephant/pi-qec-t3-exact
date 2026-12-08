import PIQEC.Upper.Upper37
import PIQEC.Lower.LowerLe34

/-!
# Master Theorem Module for 3-Error-Correcting Permutation-Invariant Quantum Codes

Exports our completely verified, zero-`sorry`, zero-`native_decide` Lean 4 + Mathlib theorems
on the exact Left to Solve definition `IsAdmissiblePICode n 3` (`minimum-symmetric-qubit-code-three-errors`):

- **Upper Bound (`n_min^PI(3) ≤ 37`)**: `PIQEC.Upper.exists_pi_code_37 : piCodeExists 37 3`
  (improving the 2024 Aydin–Alekseyev–Barg upper bound of 43 by 6 qubits).
- **Lower Bound (`n_min^PI(3) ≥ 35`)**: `PIQEC.Lower.no_pi_code_le_34 : ∀ n ≤ 34, ¬ piCodeExists n 3`
  (improving the Quantum Singleton bound of 13 by 22 qubits via Singleton `n = 0..12`,
   20 modular exact-rational `SU(2)` scalar Farkas LP certificates `n = 13..32`, and
   2 modular exact-rational 3-copy `SU(2)` + PPT `LDL^T + SDD` certificates `n = 33, 34`).
- **Modular extensibility**: `N35.lean`, `N36.lean` (4-copy SDP certificates) plug straight in
  without modifying any existing file.
-/

namespace PIQEC

/-- **Master Certified Theorem (Milestones 1, 2 & 3)**:
For 3-error-correcting rank-2 permutation-invariant qubit codes (`t = 3`, weight `≤ 6` Paulis):
1. No admissible code exists on `n ≤ 34` physical qubits (`n_min^PI(3) ≥ 35`).
2. An admissible code exists on `n = 37` physical qubits (`n_min^PI(3) ≤ 37`). -/
theorem pi_qec_t3_certified_bounds :
    (∀ n : ℕ, n ≤ 34 → ¬ piCodeExists n 3) ∧ piCodeExists 37 3 :=
  ⟨Lower.no_pi_code_le_34, Upper.exists_pi_code_37⟩

end PIQEC
