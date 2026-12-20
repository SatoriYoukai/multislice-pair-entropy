import Multislice.GreedyAssumptions
import Multislice.Weights
import Multislice.WordOps

/-!
Successively merge a pair minimizing the weight per pair of sites.
The auxiliary bound keeps track of the previously selected ratio `x`.
-/

open Finset
namespace Multislice
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {r : C → ℕ}
  {f : (Fin n → C) → ℝ} {w : C → C → ℝ} {x T : ℝ}

namespace Greedy

/-- Each position of any word has a colour of positive multiplicity. -/
private theorem value_mem_active {u : Fin n → C} (hu : u ∈ words n r) (i : Fin n) :
    u i ∈ active r := by
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← mem_words.mp hu (u i)]
  exact card_pos.mpr ⟨i, mem_sites.mpr rfl⟩

theorem entropy_terminal (f : (Fin n → C) → ℝ) (ht : (active r).card ≤ 1) :
    entropy (words n r) f = 0 := by
  rcases (words n r).eq_empty_or_nonempty with he | ⟨u, hu⟩
  · simp [entropy, avg, he, phi]
  have he : words n r = {u} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨hu, ?_⟩
    intro v hv
    funext i
    exact card_le_one.mp ht _ (value_mem_active hv i) _ (value_mem_active hu i)
  simp [he, entropy, avg]

theorem active_card_merge_lt {a b : C} (hab : a ≠ b) (ha : 0 < r a) (hb : 0 < r b) :
    (active (push r (merge a b))).card < (active r).card := by
  have drop : b ∉ active (push r (merge a b)) := by
    simp [active, push_merge_right r hab]
  have incl : active (push r (merge a b)) ⊆ active r := by
    intro c hc
    by_cases hca : c = a
    · simp [active, hca, ha]
    have hcb : c ≠ b := fun h => drop (h ▸ hc)
    simpa only [active, mem_filter, push_merge_other r hca hcb] using hc
  exact card_lt_card ((ssubset_iff_of_subset incl).mpr
    ⟨b, by simp [active, hb], drop⟩)

/-- Minimize on active pairs, keeping the bound also for pairs of zero mass. -/
private theorem choose_pair (ht : 1 < (active r).card)
    (hw : ∀ i j, i ≠ j → 0 ≤ w i j)
    (hxw : ∀ i j, i ≠ j → x * ((r i : ℝ) * r j) ≤ w i j) :
    ∃ (a b : C) (y : ℝ), a ≠ b ∧ 0 < r a ∧ 0 < r b ∧ x ≤ y ∧
      y * ((r a : ℝ) * r b) = w a b ∧
      ∀ i j, i ≠ j → y * ((r i : ℝ) * r j) ≤ w i j := by
  let pairs := univ.filter (fun z : C × C => z.1 ≠ z.2 ∧ 0 < r z.1 ∧ 0 < r z.2)
  have hp : pairs.Nonempty := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp ht
    refine ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hij, ?_, ?_⟩⟩
    · simpa [active] using hi
    · simpa [active] using hj
  obtain ⟨⟨a, b⟩, hab', hmin⟩ := exists_min_image pairs
    (fun z => w z.1 z.2 / ((r z.1 : ℝ) * r z.2)) hp
  have hv : a ≠ b ∧ 0 < r a ∧ 0 < r b := (mem_filter.mp hab').2
  obtain ⟨hab, ha, hb⟩ := hv
  have hd : 0 < (r a : ℝ) * r b := by positivity
  refine ⟨a, b, w a b / ((r a : ℝ) * r b), hab, ha, hb,
    (le_div_iff₀ hd).mpr (hxw a b hab), div_mul_cancel₀ _ hd.ne', ?_⟩
  intro i j hij
  by_cases hi : 0 < r i
  · by_cases hj : 0 < r j
    · have hd' : 0 < (r i : ℝ) * r j := by positivity
      exact (le_div_iff₀ hd').mp
        (hmin (i, j) (mem_filter.mpr ⟨mem_univ _, hij, hi, hj⟩))
    · simpa [Nat.eq_zero_of_not_pos hj] using hw i j hij
  · simpa [Nat.eq_zero_of_not_pos hi] using hw i j hij

/-- The single merge and the induction hypothesis combine at slope `y`.
The bound for the current coarsening then permits lowering that slope to `x`. -/
private theorem combine {d z A B E l y q L D : ℝ} (hd : 0 < d) (hl : 0 ≤ l)
    (hxy : x ≤ y) (hE : E ≤ y * d) (hstep : d * z * (A - B) ≤ l * E)
    (hL : L + l ≤ T * (D + d))
    (hIH : z * B ≤ y * L + T * (q - y * d - y * D)) :
    z * A ≤ x * (L + l) + T * (q - x * (D + d)) := by
  have hdrop : z * (A - B) ≤ l * y := by
    apply (mul_le_mul_iff_right₀ hd).mp
    calc
      d * (z * (A - B)) = d * z * (A - B) := (mul_assoc _ _ _).symm
      _ ≤ l * E := hstep
      _ ≤ l * (y * d) := mul_le_mul_of_nonneg_left hE hl
      _ = d * (l * y) := by ring
  calc
    z * A = z * (A - B) + z * B := by ring
    _ ≤ l * y + (y * L + T * (q - y * d - y * D)) := add_le_add hdrop hIH
    _ = x * (L + l) + T * (q - x * (D + d)) +
        (y - x) * ((L + l) - T * (D + d)) := by ring
    _ ≤ _ := add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) (sub_nonpos.mpr hL))

private theorem dominates_project (H : GreedyAssumptions C n)
    (hr : (∑ i, r i) = n) (hf : ∀ u ∈ words n r, 0 ≤ f u)
    (hw : ∀ i j, edge n r f i j ≤ w i j) (p : C → C) :
    ∀ a b, edge n (push r p) (project n r p f) a b ≤ pushW w p a b := by
  intro a b
  by_cases hab : a = b
  · subst b
    rw [H.edge_self, pushW_diag]
  rw [pushW, if_neg hab]
  exact (H.edge_project_le hr p hf a b).trans
    (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hw i j)))

/-- The induction allows any symmetric dominating weights and any lower
bound `x` on their ratios. Its recursive call uses the chosen minimal ratio. -/
private theorem bound_aux (H : GreedyAssumptions C n) (hT : 0 ≤ T) (k : ℕ) :
    ∀ (r : C → ℕ) (f : (Fin n → C) → ℝ) (w : C → C → ℝ) (x : ℝ),
      (active r).card = k → (∑ i, r i) = n →
      (∀ p : C → C, logCount n (push r p) ≤ T * degree n (push r p)) →
      (∀ u ∈ words n r, 0 ≤ f u) →
      (∀ i j, w i j = w j i) → (∀ i, w i i = 0) →
      (∀ i j, edge n r f i j ≤ w i j) →
      (∀ i j, i ≠ j → x * ((r i : ℝ) * r j) ≤ w i j) →
      Real.log 2 * entropy (words n r) f ≤
        x * logCount n r + T * (total w - x * degree n r) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r f w x hk hr hL hf hsym hdiag hw hxw
    have hnn (i j : C) : 0 ≤ w i j := (H.edge_nonneg hf i j).trans (hw i j)
    by_cases ht : (active r).card ≤ 1
    · have hq : 0 ≤ total w := by
        unfold total
        exact div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => hnn i j) (by norm_num)
      rw [entropy_terminal f ht, H.degree_terminal hr ht, H.logCount_terminal hr ht]
      simpa only [mul_zero, zero_add, sub_zero] using mul_nonneg hT hq
    obtain ⟨a, b, y, hab, ha, hb, hxy, hratio, hyw⟩ :=
      choose_pair (lt_of_not_ge ht) (fun i j _ => hnn i j) hxw
    have hlt : (active (push r (merge a b))).card < k :=
      (active_card_merge_lt hab ha hb).trans_eq hk
    have hL' (p : C → C) :
        logCount n (push (push r (merge a b)) p) ≤ T * degree n (push (push r (merge a b)) p) := by
      rw [push_comp]
      exact hL _
    have hr' : (∑ i, push r (merge a b) i) = n := (sum_push r _).trans hr
    have hIH := ih _ hlt (push r (merge a b)) (project n r (merge a b) f)
      (pushW w (merge a b)) y rfl hr' hL' (H.project_nonneg _ hf)
      (pushW_symm _ hsym) (pushW_diag _) (dominates_project H hr hf hw _)
      (pushW_lower _ hyw)
    rw [total_pushW_merge hsym hdiag hab, ← hratio] at hIH
    have hbase := hL id
    rw [push_id] at hbase
    rw [H.logCount_merge r hab, H.degree_merge r hab] at hbase ⊢
    have hd : 0 < (r a : ℝ) * r b := by positivity
    have hl : 0 ≤ Real.log ((r a + r b).choose (r a)) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Nat.choose_pos (Nat.le_add_right _ _)))
    exact combine hd hl hxy ((hw a b).trans hratio.ge)
      (H.step hr hf hab ha hb) hbase hIH

end Greedy

/-- Any common upper bound on the coarsened log-count/degree ratios gives
an entropy bound for the unmerged profile. -/
theorem greedy_bound (H : GreedyAssumptions C n) (hr : (∑ i, r i) = n)
    (hT : 0 ≤ T) (hL : ∀ p : C → C, logCount n (push r p) ≤ T * degree n (push r p))
    (hf : ∀ u ∈ words n r, 0 ≤ f u) :
    Real.log 2 * entropy (words n r) f ≤ T * energy n r f := by
  have h := Greedy.bound_aux H hT (active r).card r f (edge n r f) 0 rfl hr hL hf
    (H.edge_comm r f) (H.edge_self r f) (fun _ _ => le_rfl)
    (fun i j _ => by simpa only [zero_mul] using H.edge_nonneg hf i j)
  simpa only [zero_mul, zero_add, sub_zero, H.total_edge] using h

end
end Multislice
