import Mathlib

/-!
# Sperner families that are inverse images along a surjection

Source: https://mathoverflow.net/questions/425071
Credit: @Halldon

The question asks when a family of subsets of B is the inverse image of a
Sperner family on A under a surjection from B to A. The profiles distinguish
points by the sets of the given family that contain them. The criterion uses
cardinals so that it also applies to infinite sets.
-/

universe u

namespace OMA.S_mo_425071

def profile {B : Type u} (T : Set (Set B)) (b : B) : Set (Set B) :=
  {X | X ∈ T ∧ b ∈ X}

theorem main :
    ∀ (A B : Type u) (T : Set (Set B)), IsAntichain (· ⊆ ·) T →
      ((∃ (f : B → A) (S : Set (Set A)), Function.Surjective f ∧
          IsAntichain (· ⊆ ·) S ∧ (fun X : Set A => f ⁻¹' X) '' S = T) ↔
        Cardinal.mk (Set.range (profile T)) ≤ Cardinal.mk A ∧
        Cardinal.mk A ≤ Cardinal.mk B) := by
  sorry

end OMA.S_mo_425071
