import Multislice.WordOps

/-! Changes of the logarithmic count and degree at a merger. -/

open Finset
namespace Multislice
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {r : C → ℕ} {a b : C}

private theorem merge_sum_diff (r : C → ℕ) (hab : a ≠ b) (g : ℕ → ℝ) :
    (∑ c, g (r c)) - (∑ c, g (push r (merge a b) c)) =
      g (r a) + g (r b) - g (r a + r b) - g 0 := by
  rw [← sum_sub_distrib]
  let d := fun c => g (r c) - g (push r (merge a b) c)
  have hd : ∑ c ∈ ({a, b} : Finset C), d c = ∑ c, d c := by
    apply sum_subset (subset_univ _)
    intro c _ hc
    simp only [mem_insert, mem_singleton, not_or] at hc
    dsimp [d]
    rw [push_merge_other r hc.1 hc.2, sub_self]
  change (∑ c, d c) = _
  rw [← hd, sum_pair hab]
  dsimp [d]
  rw [push_merge_left r hab, push_merge_right r hab]
  ring

theorem degree_merge (n : ℕ) (r : C → ℕ) (hab : a ≠ b) :
    degree n r = degree n (push r (merge a b)) + (r a : ℝ) * r b := by
  have h := merge_sum_diff r hab (fun k => (k : ℝ) * ((n : ℝ) - k))
  simp only [Nat.cast_add, Nat.cast_zero, zero_mul, sub_zero] at h
  unfold degree
  linarith only [h]

omit [DecidableEq C] in
private theorem logCount_expansion (n : ℕ) (r : C → ℕ) :
    logCount n r = Real.log n.factorial - ∑ c, Real.log (r c).factorial := by
  have hp : ∀ c ∈ (univ : Finset C), ((r c).factorial : ℝ) ≠ 0 :=
    fun c _ => by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [logCount, Real.log_div (by exact_mod_cast (Nat.factorial_pos n).ne')
    (prod_ne_zero_iff.mpr hp), Real.log_prod hp]

private theorem log_add_choose (x y : ℕ) :
    Real.log ((x + y).choose x) =
      Real.log (x+y).factorial - Real.log x.factorial - Real.log y.factorial := by
  have hc : (0 : ℝ) < (x + y).choose x := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right x y)
  have hx : (0 : ℝ) < x.factorial := by exact_mod_cast Nat.factorial_pos _
  have hy : (0 : ℝ) < y.factorial := by exact_mod_cast Nat.factorial_pos _
  have h : ((x + y).choose x : ℝ) * x.factorial * y.factorial = (x+y).factorial := by
    exact_mod_cast (show (x + y).choose x * x.factorial * y.factorial = (x+y).factorial by
      simpa only [Nat.add_sub_cancel_left] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right x y))
  have hl := congrArg Real.log h
  rw [Real.log_mul (mul_pos hc hx).ne' hy.ne', Real.log_mul hc.ne' hx.ne'] at hl
  linarith only [hl]

theorem logCount_merge (n : ℕ) (r : C → ℕ) (hab : a ≠ b) :
    logCount n r = logCount n (push r (merge a b)) + Real.log ((r a + r b).choose (r a)) := by
  have h := merge_sum_diff r hab (fun k => Real.log k.factorial)
  simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one, sub_zero] at h
  rw [logCount_expansion, logCount_expansion, log_add_choose]
  linarith only [h]

omit [DecidableEq C] in
private theorem terminal_sum (hr : ∑ c, r c = n) (ht : (active r).card ≤ 1)
    (g : ℕ → ℝ) (hg : g 0 = 0) : ∑ c, g (r c) = g n := by
  by_cases h : ∃ a, 0 < r a
  · obtain ⟨i, hi⟩ := h
    have hz (j : C) (hj : j ≠ i) : r j = 0 := by
      by_contra h'
      have hi' : i ∈ active r := mem_filter.mpr ⟨mem_univ _, hi⟩
      have hj' : j ∈ active r := mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero h'⟩
      exact hj (card_le_one.mp ht j hj' i hi')
    have hn : r i = n := by
      rw [← hr, sum_eq_single_of_mem i (mem_univ _) (fun j _ hji => hz j hji)]
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hji => by rw [hz j hji, hg]), hn]
  · have hz (i : C) : r i = 0 := Nat.eq_zero_of_not_pos (fun hi => h ⟨i, hi⟩)
    rw [← hr]
    simp [hz, hg]

omit [DecidableEq C] in
theorem degree_terminal (hr : ∑ c, r c = n) (ht : (active r).card ≤ 1) :
    degree n r = 0 := by
  unfold degree
  rw [terminal_sum hr ht (fun k => (k : ℝ) * ((n : ℝ) - k)) (by simp)]
  simp

omit [DecidableEq C] in
theorem logCount_terminal (hr : ∑ c, r c = n) (ht : (active r).card ≤ 1) :
    logCount n r = 0 := by
  rw [logCount_expansion, terminal_sum hr ht (fun k => Real.log k.factorial) (by simp)]
  exact sub_self _

end
end Multislice
