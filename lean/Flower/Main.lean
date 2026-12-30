import Flower.LowerBound
import Flower.UpperBound

/-!
# Main theorem

For every `n ≥ 5` the flower snark `J n` has cop number exactly `3`.
(Isaacs' flower snarks are the `J n` with `n` odd; the statement holds for every `n ≥ 5`.)

* lower bound: `Flower.J_lower`, the Aigner–Fromme robber strategy (`LowerBound.lean`);
* upper bound: `Flower.J_upper`, the rolling-wall cop strategy (`UpperBound.lean`).

Both proofs are for general `n`. There is no computer search and no `native_decide`.
-/

namespace Flower
open CopsRobber

theorem copNumber_J (n : ℕ) (hn : 5 ≤ n) : copNumber (J n) = 3 := by
  haveI : NeZero n := ⟨by omega⟩
  exact copNumber_eq J_upper (J_lower hn)

end Flower
