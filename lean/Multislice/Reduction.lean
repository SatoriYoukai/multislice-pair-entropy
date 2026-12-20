import Multislice.Candidates
import Multislice.Greedy
import Multislice.Projection
import Multislice.Split
import Multislice.Upper

/-! The multicolour reduction, conditional only on the binary theorem. -/

open Finset
namespace Multislice
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {r : C → ℕ}

theorem merger_inputs (hb : BinaryBound) : GreedyAssumptions C n where
  degree_merge := by
    intro r a b hab
    exact degree_merge n r hab
  logCount_merge := by
    intro r a b hab
    exact logCount_merge n r hab
  degree_terminal := degree_terminal
  logCount_terminal := logCount_terminal
  project_nonneg := by
    intro r p f hf v _
    exact project_nonneg p hf v
  edge_comm := edge_comm n
  edge_self := edge_self n
  edge_nonneg := edge_nonneg
  total_edge := total_edge n
  edge_project_le := edge_project_le
  step := split_bound hb

theorem feasible_minimum (hb : BinaryBound) (hr : ∑ i, r i = n)
    {k : ℝ} (hk : IsLeast (candidates n r) k) : feasible n r k := by
  intro f hf
  have hk' := min_ratio_pos hr hk
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := greedy_bound (merger_inputs hb) hr (div_pos hl hk').le (min_ratio_spec hr hk) hf
  rw [div_mul_eq_mul_div, le_div_iff₀ hk'] at h
  apply (mul_le_mul_iff_right₀ hl).mp
  calc
    Real.log 2 * (k * entropy (words n r) f) = Real.log 2 * entropy (words n r) f * k := by ring
    _ ≤ _ := h

theorem feasible_le_ratio (hr : ∑ i, r i = n) {K D : ℝ} (hK : feasible n r K)
    (hD : D ∈ candidates n r) : K ≤ D := by
  obtain ⟨p, hp, rfl⟩ := hD
  exact (le_div_iff₀ (logCount_pos ((sum_push _ _).trans hr) hp)).mpr (upper_bound hr hK p)

/-- The reduction uses the binary theorem as an explicit hypothesis. -/
theorem exact_constant_of_binary (hb : BinaryBound) (hr : ∑ i, r i = n)
    (h : 2 ≤ (active r).card) :
    ∃ k : ℝ, IsGreatest {K | feasible n r K} k ∧ IsLeast (candidates n r) k := by
  obtain ⟨k, hk⟩ := exists_min_ratio n r h
  exact ⟨k, ⟨feasible_minimum hb hr hk, fun _ hK => feasible_le_ratio hr hK hk.1⟩, hk⟩

end
end Multislice
