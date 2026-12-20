import Multislice.Reduction
import Multislice.Binary
import Multislice.Domain

/-! The sharp entropy constant on a multislice. -/

open Finset
namespace Multislice

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {r : C → ℕ}

/-- A formulation permitting unused colour labels. -/
theorem exact_constant (hr : ∑ i, r i = n) (h : 2 ≤ (active r).card) :
    ∃ k : ℝ, IsGreatest {K | feasible n r K} k ∧ IsLeast (candidates n r) k :=
  exact_constant_of_binary binary_bound hr h

/-- The finite statement with functions on the exact word space and
one term for each unordered pair of positions. -/
theorem exact_constant_on_words {m n : ℕ} (r : Fin m → ℕ) (hm : 2 ≤ m)
    (hpos : ∀ i, 0 < r i) (hr : ∑ i, r i = n) :
    ∃ k : ℝ, IsGreatest {K | admissible n r K} k ∧
      IsLeast {D | ∃ p : Fin m → Fin m,
        2 ≤ (active (push r p)).card ∧ D = ratio n (push r p)} k := by
  have ha : active r = univ := by
    ext i
    simp [active, hpos i]
  have hc : 2 ≤ (active r).card := by simpa only [ha, card_univ, Fintype.card_fin] using hm
  have heq : {K | admissible n r K} = {K | feasible n r K} := by
    ext K
    exact admissible_iff_feasible n r K
  rw [heq]
  exact exact_constant hr hc

end Multislice
