import OMAStatements.S_oeis_a250128
import Mathlib

open OMA.S_oeis_a250128

private theorem history_succ (n : ℕ) : history (n + 1) = a (n + 1) :: history n := by
  simp [a, history]

private theorem recurrence (n : ℕ) :
    a (n + 2) = firstRow (n + 2) + 3 * weightedRows (history n) := by
  change (history ((n + 1) + 1)).headD 0 = _
  rw [history, history_succ n]
  rfl

private theorem weighted_relation (n : ℕ) :
    3 * geometricSum (history n) = 2 * weightedRows (history n) + a n := by
  cases n with
  | zero => rfl
  | succ n =>
    change 3 * geometricSum (history (n + 1)) = 2 * weightedRows (history (n + 1)) + a (n + 1)
    rw [history_succ n]
    simp only [geometricSum, weightedRows]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a250128.main := by
  intro n
  change a ((n + 1) + 2) = 2 * a (n + 2) + 3 * a (n + 1) + 3 * a n
  rw [recurrence (n + 1), recurrence n, history_succ n]
  change 2 * firstRow (n + 2) + 3 * (a (n + 1) + 3 * geometricSum (history n)) = _
  have h := weighted_relation n
  omega
