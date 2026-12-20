import Multislice.BinaryBase

/-! Entropy accounting for one exposed coordinate, multiplied by the sample size. -/

open Finset
noncomputable section

namespace Multislice.Binary

variable {n : ℕ} {s : Finset (Fin n)} {k : ℕ}

def U (s : Finset (Fin n)) (k : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  (s.card.choose k : ℝ) * entropy (s.powersetCard k) f

theorem U_empty (s : Finset (Fin n)) (f : Finset (Fin n) → ℝ) : U s 0 f = 0 := by
  simp [U, entropy, avg, powersetCard_zero]

theorem U_full (s : Finset (Fin n)) (f : Finset (Fin n) → ℝ) : U s s.card f = 0 := by
  simp [U, entropy, avg, powersetCard_self]

private theorem card_avg (h : k ≤ s.card) (f : Finset (Fin n) → ℝ) :
    (s.card.choose k : ℝ) * avg (s.powersetCard k) f = ∑ w ∈ s.powersetCard k, f w := by
  have hN : (0 : ℝ) < s.card.choose k := by exact_mod_cast Nat.choose_pos h
  rw [avg, card_powersetCard, mul_div_cancel₀ _ hN.ne']

private theorem U_unfold (h : k ≤ s.card) (f : Finset (Fin n) → ℝ) :
    U s k f = (∑ w ∈ s.powersetCard k, phi (f w)) -
      (s.card.choose k : ℝ) * phi (avg (s.powersetCard k) f) := by
  rw [U, entropy, mul_sub, card_avg h]

private theorem weights (hk : 0 < k) (hlt : k < s.card)
    {p : ℝ} (hkp : (s.card : ℝ) * p = k) :
    (↑((s.card - 1).choose (k - 1)) : ℝ) = ↑(s.card.choose k) * p ∧
    (↑((s.card - 1).choose k) : ℝ) = ↑(s.card.choose k) * (1 - p) := by
  have hq : (0 : ℝ) < s.card := by exact_mod_cast hk.trans hlt
  constructor
  · apply mul_left_cancel₀ hq.ne'
    rw [choose_one hk hlt, mul_left_comm (s.card : ℝ) _ p, hkp]
  · apply mul_left_cancel₀ hq.ne'
    rw [choose_zero hk hlt, mul_left_comm (s.card : ℝ) _ (1 - p), mul_sub, hkp,
      mul_one, Nat.cast_sub hlt.le]

/-- The logarithms in the two induction hypotheses and the binary mixing term
combine to give exactly the desired logarithm. -/
theorem log_chain (hk : 0 < k) (hlt : k < s.card)
    {p : ℝ} (hp : 0 < p) (hp' : p < 1) (hkp : (s.card : ℝ) * p = k) :
    (k : ℝ) * Real.log ((s.card - 1).choose (k - 1)) +
      ↑(s.card - k) * Real.log ((s.card - 1).choose k) +
      ↑s.card * binH p = ↑s.card * Real.log (s.card.choose k) := by
  obtain ⟨h1, h0⟩ := weights hk hlt hkp
  have hN : (0 : ℝ) < s.card.choose k := by exact_mod_cast Nat.choose_pos hlt.le
  rw [h1, h0, Real.log_mul hN.ne' hp.ne', Real.log_mul hN.ne' (sub_pos.mpr hp').ne',
    Nat.cast_sub hlt.le, ← hkp]
  unfold binH phi
  ring

/-- Conditional entropy decomposition at a prescribed site. -/
theorem U_split (hk : 0 < k) (hlt : k < s.card)
    {p : ℝ} (hkp : (s.card : ℝ) * p = k) (f : Finset (Fin n) → ℝ)
    {x : Fin n} (hx : x ∈ s)
    (hsplit : ∀ g : Finset (Fin n) → ℝ, (∑ w ∈ s.powersetCard k, g w) =
      (∑ t ∈ (s.erase x).powersetCard (k - 1), g (insert x t)) +
      ∑ t ∈ (s.erase x).powersetCard k, g t) :
    U s k f = U (s.erase x) (k - 1) (fun t => f (insert x t)) + U (s.erase x) k f +
      (s.card.choose k : ℝ) * psiP p (M1 s k f x) (M0 s k f x) := by
  obtain ⟨h1, h0⟩ := weights hk hlt hkp
  have he := card_erase_of_mem hx
  have hle1 : k - 1 ≤ (s.erase x).card := by omega
  have hle0 : k ≤ (s.erase x).card := by omega
  have hN : (0 : ℝ) < s.card.choose k := by exact_mod_cast Nat.choose_pos hlt.le
  have hmean : avg (s.powersetCard k) f =
      p * M1 s k f x + (1 - p) * M0 s k f x := by
    apply mul_left_cancel₀ hN.ne'
    rw [card_avg hlt.le, hsplit f, ← card_avg hle1 (fun t => f (insert x t)),
      ← card_avg hle0 f, he, h1, h0, mul_add]
    simp only [M1, M0, mul_assoc]
  rw [U_unfold hlt.le, U_unfold hle1, U_unfold hle0, hmean, hsplit (fun w => phi (f w)),
    he, h1, h0]
  unfold psiP M1 M0
  ring

end Multislice.Binary
