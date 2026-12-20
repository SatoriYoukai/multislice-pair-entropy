import Multislice.BinaryInduction
import Multislice.BinaryCouple
import Multislice.Jensen
import Multislice.Sym

/-! Sharp Bernoulli–Laplace entropy inequality for arbitrary finite site sets. -/

namespace Multislice

/-- The two-colour bound with one summand per unordered unequal pair. -/
theorem binary_bound : BinaryBound := by
  apply Binary.binary_bound_of_mix
  intro n s k hk hlt f hf p hp hp'
  refine Binary.couple hk hlt f hf (p := p) ?_ ?_
  · intro α t a b ha hb
    exact psiP_avg_le_avg t a b hp.le hp'.le ha hb
  · intro a b ha hb
    exact psiP_sym_le hp hp' ha hb

end Multislice
