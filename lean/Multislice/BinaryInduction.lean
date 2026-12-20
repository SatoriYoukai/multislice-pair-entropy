import Multislice.BinaryCount
import Multislice.BinaryEntropy

/-!
# Induction on the site set

Holding a one (respectively a zero) fixed leaves each exchange term in
exactly k-1 (respectively q-k-1) of the conditional spaces. When the count
vanishes, that family contributes zero entropy and has log-cardinality zero.
-/

open Finset
noncomputable section
namespace Multislice.Binary

variable {n : ℕ} {s : Finset (Fin n)} {k : ℕ}

private def Claim (s : Finset (Fin n)) : Prop :=
  ∀ k : ℕ, 0 < k → k < s.card → ∀ f : Finset (Fin n) → ℝ,
    (∀ w ∈ s.powersetCard k, 0 ≤ f w) →
    (k : ℝ) * ↑(s.card - k) * Real.log 2 * U s k f ≤ Real.log (s.card.choose k) * E s k f psi

private theorem hold_one (ih : ∀ t ⊂ s, Claim t) (hk : 0 < k) (hlt : k < s.card)
    (f : Finset (Fin n) → ℝ) (hf : ∀ w ∈ s.powersetCard k, 0 ≤ f w) :
    (↑(s.card - k) : ℝ) * Real.log 2 *
        (∑ x ∈ s, U (s.erase x) (k - 1) (fun t => f (insert x t))) ≤
      Real.log ((s.card - 1).choose (k - 1)) * E s k f psi := by
  by_cases h : k - 1 = 0
  · simp [h, U_empty]
  have hpos : 0 < k - 1 := Nat.pos_of_ne_zero h
  have hpR : (0 : ℝ) < ↑(k - 1) := by exact_mod_cast hpos
  refine le_of_mul_le_mul_left ?_ hpR
  calc
    _ = ∑ x ∈ s, ↑(k - 1) * ↑(s.card - k) * Real.log 2 *
        U (s.erase x) (k - 1) (fun t => f (insert x t)) := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ ∑ x ∈ s, Real.log ((s.card - 1).choose (k - 1)) *
        E (s.erase x) (k - 1) (fun t => f (insert x t)) psi := by
      refine Finset.sum_le_sum fun x hx => ?_
      have he := card_erase_of_mem hx
      have hfx : ∀ t ∈ (s.erase x).powersetCard (k - 1), 0 ≤ f (insert x t) := by
        intro t ht
        obtain ⟨hsub, hc⟩ := mem_powersetCard.mp ht
        obtain ⟨hts, hxt⟩ := subset_erase.mp hsub
        apply hf
        refine mem_powersetCard.mpr ⟨insert_subset hx hts, ?_⟩
        rw [card_insert_of_notMem hxt, hc, Nat.sub_add_cancel hk]
      have hstep := ih (s.erase x) (erase_ssubset hx) (k - 1) hpos (by omega)
        (fun t => f (insert x t)) hfx
      rw [he, show s.card - 1 - (k - 1) = s.card - k by omega] at hstep
      exact hstep
    _ = _ := by
      rw [← Finset.mul_sum, sum_E_one hk hlt f psi]
      ring

private theorem hold_zero (ih : ∀ t ⊂ s, Claim t) (hk : 0 < k) (hlt : k < s.card)
    (f : Finset (Fin n) → ℝ) (hf : ∀ w ∈ s.powersetCard k, 0 ≤ f w) :
    (k : ℝ) * Real.log 2 * (∑ x ∈ s, U (s.erase x) k f) ≤
      Real.log ((s.card - 1).choose k) * E s k f psi := by
  by_cases h : k = s.card - 1
  · have hsum : (∑ x ∈ s, U (s.erase x) k f) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [show k = (s.erase x).card by rw [card_erase_of_mem hx, h], U_full]
    rw [hsum, h]
    simp
  have hpos : 0 < s.card - k - 1 := by omega
  have hpR : (0 : ℝ) < ↑(s.card - k - 1) := by exact_mod_cast hpos
  refine le_of_mul_le_mul_left ?_ hpR
  calc
    _ = ∑ x ∈ s, (k : ℝ) * ↑(s.card - k - 1) * Real.log 2 * U (s.erase x) k f := by
      rw [← Finset.mul_sum]
      ring
    _ ≤ ∑ x ∈ s, Real.log ((s.card - 1).choose k) * E (s.erase x) k f psi := by
      refine Finset.sum_le_sum fun x hx => ?_
      have he := card_erase_of_mem hx
      have hfx : ∀ t ∈ (s.erase x).powersetCard k, 0 ≤ f t :=
        fun t ht => hf t (powersetCard_mono (erase_subset x s) ht)
      have hstep := ih (s.erase x) (erase_ssubset hx) k hk (by omega) f hfx
      rw [he, show s.card - 1 - k = s.card - k - 1 by omega] at hstep
      exact hstep
    _ = _ := by
      rw [← Finset.mul_sum, sum_E_zero hk hlt f psi]
      ring

/-- The conditional-mean estimate supplied by the coupling. -/
def MixBound : Prop :=
  ∀ {n : ℕ} {s : Finset (Fin n)} {k : ℕ}, 0 < k → k < s.card →
    ∀ f : Finset (Fin n) → ℝ, (∀ w ∈ s.powersetCard k, 0 ≤ f w) →
    ∀ {p : ℝ}, 0 < p → p < 1 →
    (s.card.choose k : ℝ) * k * ↑(s.card - k) * Real.log 2 *
        (∑ x ∈ s, psiP p (M1 s k f x) (M0 s k f x)) ≤
      ↑s.card * binH p * E s k f psi

private theorem combine {q a b N L L1 L0 h X X1 X0 Y D : ℝ}
    (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (chain : q * X = X1 + X0 + N * Y)
    (logs : a * L1 + b * L0 + q * h = q * L)
    (one : b * Real.log 2 * X1 ≤ L1 * D)
    (zero : a * Real.log 2 * X0 ≤ L0 * D)
    (mix : N * a * b * Real.log 2 * Y ≤ q * h * D) :
    a * b * Real.log 2 * X ≤ L * D := by
  refine le_of_mul_le_mul_left ?_ hq
  calc
    _ = a * b * Real.log 2 * (q * X) := by ring
    _ = a * (b * Real.log 2 * X1) + b * (a * Real.log 2 * X0) +
        N * a * b * Real.log 2 * Y := by rw [chain]; ring
    _ ≤ a * (L1 * D) + b * (L0 * D) + q * h * D :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left one ha)
        (mul_le_mul_of_nonneg_left zero hb)) mix
    _ = (a * L1 + b * L0 + q * h) * D := by ring
    _ = _ := by rw [logs, mul_assoc]

private theorem induction_step (hmix : MixBound) (ih : ∀ t ⊂ s, Claim t) : Claim s := by
  intro k hk hlt f hf
  let p : ℝ := (k : ℝ) / s.card
  have hq : (0 : ℝ) < s.card := by exact_mod_cast hk.trans hlt
  have hp : 0 < p := div_pos (by exact_mod_cast hk) hq
  have hp' : p < 1 := (div_lt_one hq).mpr (by exact_mod_cast hlt)
  have hkp : (s.card : ℝ) * p = k := mul_div_cancel₀ _ hq.ne'
  refine combine hq (Nat.cast_nonneg k) (Nat.cast_nonneg (s.card - k)) ?_
    (log_chain hk hlt hp hp' hkp) (hold_one ih hk hlt f hf) (hold_zero ih hk hlt f hf)
    (hmix hk hlt f hf hp hp')
  have hsum : (∑ _x ∈ s, U s k f) =
      ∑ x ∈ s, (U (s.erase x) (k - 1) (fun t => f (insert x t)) + U (s.erase x) k f +
        (s.card.choose k : ℝ) * psiP p (M1 s k f x) (M0 s k f x)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    exact U_split hk hlt hkp f hx (fun g => sum_split hk hlt g hx)
  simpa only [sum_const, nsmul_eq_mul, sum_add_distrib, ← Finset.mul_sum] using hsum

theorem binary_bound_of_mix (hmix : MixBound) : BinaryBound := by
  intro n s k hk hlt f hf
  have h : Claim s := Finset.strongInductionOn s fun _ ih => induction_step hmix ih
  have hN : (0 : ℝ) < s.card.choose k := by exact_mod_cast Nat.choose_pos hlt.le
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_left_comm (s.card.choose k : ℝ) _ (entropy _ _),
    mul_left_comm (s.card.choose k : ℝ) _ (binQ _ _ _), binQ, avg,
    card_powersetCard, mul_div_cancel₀ _ hN.ne']
  exact h k hk hlt f hf

end Multislice.Binary
