import PIQEC.Lower.Singleton
import Mathlib.Tactic.IntervalCases
import PIQEC.Lower.N13
import PIQEC.Lower.N14
import PIQEC.Lower.N15
import PIQEC.Lower.N16
import PIQEC.Lower.N17
import PIQEC.Lower.N18
import PIQEC.Lower.N19
import PIQEC.Lower.N20
import PIQEC.Lower.N21
import PIQEC.Lower.N22
import PIQEC.Lower.N23
import PIQEC.Lower.N24
import PIQEC.Lower.N25
import PIQEC.Lower.N26
import PIQEC.Lower.N27
import PIQEC.Lower.N28
import PIQEC.Lower.N29
import PIQEC.Lower.N30
import PIQEC.Lower.N31
import PIQEC.Lower.N32

/-!
# Complete Lower Bound `n ≤ 32 → ¬ piCodeExists n 3` (Milestone 2)

Combines the Quantum Singleton Bound (`n = 0..12`) with the 20 modular
exact-rational `SU(2)` scalar Farkas LP certificates (`n = 13..32`).
-/

namespace PIQEC.Lower

theorem no_pi_code_le_32 : ∀ n : ℕ, n ≤ 32 → ¬ piCodeExists n 3 := by
  intro n hn
  by_cases h12 : n ≤ 12
  · exact no_pi_code_le_four_t (t := 3) (by omega)
  · interval_cases n
    · exact N13.no_pi_code_13
    · exact N14.no_pi_code_14
    · exact N15.no_pi_code_15
    · exact N16.no_pi_code_16
    · exact N17.no_pi_code_17
    · exact N18.no_pi_code_18
    · exact N19.no_pi_code_19
    · exact N20.no_pi_code_20
    · exact N21.no_pi_code_21
    · exact N22.no_pi_code_22
    · exact N23.no_pi_code_23
    · exact N24.no_pi_code_24
    · exact N25.no_pi_code_25
    · exact N26.no_pi_code_26
    · exact N27.no_pi_code_27
    · exact N28.no_pi_code_28
    · exact N29.no_pi_code_29
    · exact N30.no_pi_code_30
    · exact N31.no_pi_code_31
    · exact N32.no_pi_code_32

end PIQEC.Lower
