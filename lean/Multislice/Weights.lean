import Multislice.Basic

/-! Aggregating symmetric edge weights under a coarsening of the colours. -/

open Finset
noncomputable section
namespace Multislice.Greedy

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Sum the weights between the two fibres, discarding loops. -/
def pushW (w : C → C → ℝ) (p : C → C) (a b : C) : ℝ :=
  if a = b then 0 else
    ∑ i ∈ univ.filter (fun i => p i = a), ∑ j ∈ univ.filter (fun j => p j = b), w i j

variable {w : C → C → ℝ} {r : C → ℕ} {x : ℝ} {a b : C}

theorem pushW_diag (p : C → C) (a : C) : pushW w p a a = 0 := by
  simp [pushW]

theorem pushW_symm (p : C → C) (hw : ∀ i j, w i j = w j i) :
    ∀ a b, pushW w p a b = pushW w p b a := by
  intro a b
  by_cases h : a = b
  · rw [h]
  simp only [pushW, if_neg h, if_neg (Ne.symm h)]
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => hw i j))

private theorem distinct_fibres {p : C → C} {i j : C} (h : a ≠ b)
    (hi : i ∈ univ.filter (fun k => p k = a)) (hj : j ∈ univ.filter (fun k => p k = b)) :
    i ≠ j := by
  rintro rfl
  exact h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

theorem pushW_nonneg (p : C → C) (hw : ∀ i j, i ≠ j → 0 ≤ w i j) :
    ∀ a b, a ≠ b → 0 ≤ pushW w p a b := by
  intro a b hab
  rw [pushW, if_neg hab]
  exact sum_nonneg (fun i hi => sum_nonneg (fun j hj => hw i j (distinct_fibres hab hi hj)))

/-- A lower bound on weight per pair of sites persists under every coarsening. -/
theorem pushW_lower (p : C → C) (hw : ∀ i j, i ≠ j → x * ((r i : ℝ) * r j) ≤ w i j) :
    ∀ a b, a ≠ b → x * ((push r p a : ℝ) * push r p b) ≤ pushW w p a b := by
  intro a b hab
  rw [pushW, if_neg hab]
  simp only [push, Nat.cast_sum]
  rw [sum_mul]
  simp only [mul_sum]
  exact sum_le_sum (fun i hi => sum_le_sum (fun j hj => hw i j (distinct_fibres hab hi hj)))

/-- Regroup both endpoints. Only the pairs still separated by the map survive. -/
theorem sum_pushW (w : C → C → ℝ) (p : C → C) :
    (∑ a, ∑ b, pushW w p a b) = ∑ i, ∑ j, if p i = p j then 0 else w i j := by
  let e (i j : C) := if p i = p j then 0 else w i j
  have hp (a b : C) : pushW w p a b =
      ∑ i ∈ univ.filter (fun i => p i = a), ∑ j ∈ univ.filter (fun j => p j = b), e i j := by
    rw [pushW]
    by_cases h : a = b
    · rw [if_pos h]
      symm
      refine sum_eq_zero (fun i hi => sum_eq_zero (fun j hj => ?_))
      simp only [e, (mem_filter.mp hi).2, (mem_filter.mp hj).2, if_pos h]
    · rw [if_neg h]
      refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
      simp only [e, (mem_filter.mp hi).2, (mem_filter.mp hj).2, if_neg h]
  calc
    _ = ∑ a, ∑ i ∈ univ.filter (fun i => p i = a),
          ∑ b, ∑ j ∈ univ.filter (fun j => p j = b), e i j := by
      simp_rw [hp]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
    _ = ∑ i, ∑ j, e i j := by simp_rw [Finset.sum_fiberwise univ p]

/-- A merge removes exactly the two orientations of its edge. -/
theorem total_pushW_merge (hw : ∀ i j, w i j = w j i) (hw0 : ∀ i, w i i = 0)
    (hab : a ≠ b) : total (pushW w (merge a b)) = total w - w a b := by
  have h (i j : C) :
      (if merge a b i = merge a b j then 0 else w i j) =
        w i j - (if j = b then (if i = a then w a b else 0) else 0)
              - (if j = a then (if i = b then w b a else 0) else 0) := by
    by_cases hi : i = b
    · subst i
      by_cases hj : j = b
      · subst j
        simp [hab.symm, hw0]
      by_cases ha : j = a
      · subst j
        simp [merge, hab]
      simp [merge, hj, ha, Ne.symm ha]
    by_cases hj : j = b
    · subst j
      by_cases ha : i = a
      · subst i
        simp [merge, hab, hab.symm]
      simp [merge, hi, ha]
    by_cases he : i = j
    · subst j
      simp [hi, hw0]
    simp [merge, hi, hj, he]
  unfold total
  rw [sum_pushW]
  simp only [h, sum_sub_distrib, Finset.sum_ite_eq', mem_univ, if_true]
  rw [hw b a]
  ring

end Multislice.Greedy
