import Flower.GPSafe

/-!
# Two cops lose on `GP(3k,k)` (`k ≥ 5`) and `GP(4k,k)` (`k ≥ 4`)

The family-specific sets (`research/gp_robber_proof.md` §1):
* `GP(3k,k)`: `A_i = {u_{i-k}, u_{i+k}}`;
* `GP(4k,k)`: `A_i = {v_{i+2k}, u_{i+2k}}`.

For each family we prove `A_i ∩ B_i = ∅` and the Y-lemma (`YLemma`), then apply
`robberWins_family`.
-/

set_option linter.unusedSimpArgs false

namespace GPet
open GV CopsRobber

variable {n k : ℕ}

/-- `A_i` for `GP(3k,k)`: `{u_{i-k}, u_{i+k}}`. -/
def A3 (k : ℕ) (i : Fin n) : GV n → Prop
  | u j => j.val = i.val + k ∨ j.val + n = i.val + k ∨ j.val + k = i.val ∨ j.val + k = i.val + n
  | v _ => False

/-- `A_i` for `GP(4k,k)`: `{v_{i+2k}, u_{i+2k}}`. -/
def A4 (k : ℕ) (i : Fin n) : GV n → Prop
  | u j => j.val = i.val + 2 * k ∨ j.val + n = i.val + 2 * k
  | v j => j.val = i.val + 2 * k ∨ j.val + n = i.val + 2 * k

theorem A3_B (hn : n = 3 * k) (hk : 3 ≤ k) (i : Fin n) (x : GV n) (h : A3 k i x) :
    ¬ Bset i x := by
  have hi := i.isLt
  rcases x with ⟨⟨a, ha⟩⟩ | ⟨⟨a, ha⟩⟩ <;>
  simp only [A3, Bset, Fin.val_mk, not_or] at * <;> omega

theorem A4_B (hn : n = 4 * k) (hk : 2 ≤ k) (i : Fin n) (x : GV n) (h : A4 k i x) :
    ¬ Bset i x := by
  have hi := i.isLt
  rcases x with ⟨⟨a, ha⟩⟩ | ⟨⟨a, ha⟩⟩ <;>
  simp only [A4, Bset, Fin.val_mk, not_or] at * <;> omega

set_option maxHeartbeats 4000000 in
/-- The Y-lemma for `GP(3k,k)`, `k ≥ 5` (Claims 6.1, 6.2 and (F9), (F10)). -/
theorem ylemma3 (hn : n = 3 * k) (hk : 5 ≤ k) : YLemma k (A3 (n := n) k) := by
  intro i Y Y' hY hA hd
  have hi := i.isLt
  simp only [addk, subk]
  rcases Y with ⟨⟨a, ha⟩⟩ | ⟨⟨a, ha⟩⟩ <;> rcases Y' with ⟨⟨b, hb⟩⟩ | ⟨⟨b, hb⟩⟩ <;>
  split_ifs <;>
  simp only [Dom, Bset, A3, GP_adj, E, ne_eq, GV.u.injEq, GV.v.injEq, reduceCtorEq,
    Fin.ext_iff, Fin.val_mk, not_false_eq_true, true_and, false_or, or_false, and_false,
    false_and, and_true, true_or, or_true, not_or, not_and] at * <;>
  omega

set_option maxHeartbeats 4000000 in
/-- The Y-lemma for `GP(4k,k)`, `k ≥ 3` (Claims 7.1, 7.2). -/
theorem ylemma4 (hn : n = 4 * k) (hk : 3 ≤ k) : YLemma k (A4 (n := n) k) := by
  intro i Y Y' hY hA hd
  have hi := i.isLt
  simp only [addk, subk]
  rcases Y with ⟨⟨a, ha⟩⟩ | ⟨⟨a, ha⟩⟩ <;> rcases Y' with ⟨⟨b, hb⟩⟩ | ⟨⟨b, hb⟩⟩ <;>
  split_ifs <;>
  simp only [Dom, Bset, A4, GP_adj, E, ne_eq, GV.u.injEq, GV.v.injEq, reduceCtorEq,
    Fin.ext_iff, Fin.val_mk, not_false_eq_true, true_and, false_or, or_false, and_false,
    false_and, and_true, true_or, or_true, not_or, not_and] at * <;>
  omega

/-- **Two cops lose on `GP(3k,k)` for `k ≥ 5`.** -/
theorem GP3k_robberWins (hk : 5 ≤ k) : RobberWins (GP (3 * k) k) 2 :=
  robberWins_family (A3 k) (by omega) (Or.inl rfl) (A3_B rfl (by omega)) (ylemma3 rfl hk)

/-- **Two cops lose on `GP(4k,k)` for `k ≥ 4`.** -/
theorem GP4k_robberWins (hk : 4 ≤ k) : RobberWins (GP (4 * k) k) 2 :=
  robberWins_family (A4 k) hk (Or.inr rfl) (A4_B rfl (by omega)) (ylemma4 rfl (by omega))

end GPet
