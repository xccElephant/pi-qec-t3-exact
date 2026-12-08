import PIQEC.Lower.LowerLe32
import PIQEC.Lower.N33
import PIQEC.Lower.N34

/-!
# Complete Lower Bound `n ≤ 34 → ¬ piCodeExists n 3` (Milestones 2 & 3)

Combines:
- Quantum Singleton Bound (`n = 0..12`, `PIQEC.Lower.Singleton`)
- 20 modular `SU(2)` scalar Farkas LP certificates (`n = 13..32`, `PIQEC.Lower.LowerLe32`)
- 2 modular 3-copy `SU(2)` + PPT `LDL^T + SDD` certificates (`n = 33, 34`, `PIQEC.Lower.N33`, `PIQEC.Lower.N34`)
-/

namespace PIQEC.Lower

theorem no_pi_code_le_34 : ∀ n : ℕ, n ≤ 34 → ¬ piCodeExists n 3 := by
  intro n hn
  by_cases h32 : n ≤ 32
  · exact no_pi_code_le_32 n h32
  · interval_cases n
    · exact no_pi_code_33
    · exact no_pi_code_34

end PIQEC.Lower
