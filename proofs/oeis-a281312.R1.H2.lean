import OMAReductions.R_oeis_a281312_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.IntervalCases

-- Step oeis-a281312.R1.H2: hypothesis H2 of reduction oeis-a281312.R1
-- Credit: @Halldon
-- H2 := ∀ p : ℕ, p ≤ 127 →   ((2 ^ p - 1).Prime ↔ p ∈ ({2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127} : Finset ℕ))

set_option maxHeartbeats 2000000 in
private theorem mersenne_exponents_through_127 (p : ℕ) (hp : p ≤ 127) :
    Nat.Prime (2 ^ p - 1) ↔
      p ∈ ({2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127} : Finset ℕ) := by
  rcases le_or_gt p 2 with hp' | hp'
  · interval_cases p <;> decide
  change (mersenne p).Prime ↔ _
  have ht : (mersenne p).Prime ↔ LucasLehmerTest p :=
    ⟨lucas_lehmer_necessity p (by omega), lucas_lehmer_sufficiency p (by omega)⟩
  rw [ht]
  interval_cases p <;> norm_num [Finset.mem_insert, Finset.mem_singleton]

theorem OMA.solution : OMA.R_oeis_a281312_R1.H2 :=
  mersenne_exponents_through_127
