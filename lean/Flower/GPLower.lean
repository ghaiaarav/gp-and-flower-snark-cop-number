import Flower.GPGraph
import Flower.LowerBound

/-!
# Two cops lose on `GP n k` when the girth is at least 5

For `2 ≤ k`, `2k < n`, `n ≠ 3k`, `n ≠ 4k` the graph `GP n k` has no triangles and no 4-cycles
(triangles/4-cycles of inner edges need `3k ≡ 0` or `4k ≡ 0 (mod n)`; mixed ones need `k ≡ ±1`).
So the abstract Aigner–Fromme strategy `CopsRobber.robberWins_two` applies.
-/

namespace GPet
open GV CopsRobber

variable {n k : ℕ}

/-! ### Neighbours, written without `mod` -/

def unext (i : Fin n) : GV n :=
  if h : i.val + 1 < n then u ⟨i.val + 1, h⟩ else u ⟨0, by have := i.isLt; omega⟩
def uprev (i : Fin n) : GV n :=
  if h : 0 < i.val then u ⟨i.val - 1, by have := i.isLt; omega⟩
  else u ⟨n - 1, by have := i.isLt; omega⟩
def vnext (k : ℕ) (i : Fin n) (hk : k < n) : GV n :=
  if h : i.val + k < n then v ⟨i.val + k, h⟩ else v ⟨i.val + k - n, by have := i.isLt; omega⟩
def vprev (k : ℕ) (i : Fin n) (hk : k < n) : GV n :=
  if h : k ≤ i.val then v ⟨i.val - k, by have := i.isLt; omega⟩
  else v ⟨i.val + n - k, by have := i.isLt; omega⟩

theorem GP_deg (hk : 1 ≤ k) (h2k : 2 * k < n) (r : GV n) :
    ∃ x y z, (GP n k).Adj r x ∧ (GP n k).Adj r y ∧ (GP n k).Adj r z ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hkn : k < n := by omega
  cases r with
  | u i =>
      have hi := i.isLt
      refine ⟨v i, unext i, uprev i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try simp only [unext, uprev]) <;> (try split_ifs) <;>
        (try simp [GP_adj, E, Fin.ext_iff]) <;> omega
  | v i =>
      have hi := i.isLt
      refine ⟨u i, vnext k i hkn, vprev k i hkn, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try simp only [vnext, vprev]) <;> (try split_ifs) <;>
        (try simp [GP_adj, E, Fin.ext_iff]) <;> omega

/-- Girth ≥ 5: if `c ≠ r` then `N[c]` contains at most one neighbour of `r`. -/
theorem GP_hQ (hk : 2 ≤ k) (h2k : 2 * k < n) (h3 : n ≠ 3 * k) (h4 : n ≠ 4 * k)
    (r c x y : GV n) (hcr : c ≠ r) (hx : (GP n k).Adj r x) (hy : (GP n k).Adj r y)
    (hcx : x = c ∨ (GP n k).Adj c x) (hcy : y = c ∨ (GP n k).Adj c y) : x = y := by
  cases r <;> cases c <;> cases x <;> cases y <;>
    simp only [GP_adj, E, ne_eq, GV.u.injEq, GV.v.injEq, reduceCtorEq, Fin.ext_iff,
      not_false_eq_true, true_and, false_or, or_false] at * <;>
    omega

/-- For `n ≥ 9`, a closed neighbourhood contains at most one of `u 0, u 3, u 6`. -/
theorem GP_one_u036 (hn : 9 ≤ n) (c : GV n) (i j : Fin n)
    (hi' : i.val = 0 ∨ i.val = 3 ∨ i.val = 6) (hj' : j.val = 0 ∨ j.val = 3 ∨ j.val = 6)
    (hi : u i = c ∨ (GP n k).Adj c (u i)) (hj : u j = c ∨ (GP n k).Adj c (u j)) : i = j := by
  cases c <;>
    simp only [GP_adj, E, ne_eq, GV.u.injEq, reduceCtorEq, Fin.ext_iff, not_false_eq_true,
      true_and, false_or, or_false] at * <;>
    omega

theorem GP_start_large (hn : 9 ≤ n) (c₁ c₂ : GV n) :
    ∃ r, r ≠ c₁ ∧ ¬ (GP n k).Adj c₁ r ∧ r ≠ c₂ ∧ ¬ (GP n k).Adj c₂ r := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let i6 : Fin n := ⟨6, by omega⟩
  by_contra hcon
  have cov : ∀ x, (x = c₁ ∨ (GP n k).Adj c₁ x) ∨ (x = c₂ ∨ (GP n k).Adj c₂ x) := by
    intro x
    by_contra hx
    apply hcon
    refine ⟨x, ?_, ?_, ?_, ?_⟩ <;> tauto
  have m0 : i0.val = 0 ∨ i0.val = 3 ∨ i0.val = 6 := Or.inl rfl
  have m3 : i3.val = 0 ∨ i3.val = 3 ∨ i3.val = 6 := Or.inr (Or.inl rfl)
  have m6 : i6.val = 0 ∨ i6.val = 3 ∨ i6.val = 6 := Or.inr (Or.inr rfl)
  have h03 : i0 ≠ i3 := by simp [i0, i3, Fin.ext_iff]
  have h06 : i0 ≠ i6 := by simp [i0, i6, Fin.ext_iff]
  have h36 : i3 ≠ i6 := by simp [i3, i6, Fin.ext_iff]
  rcases cov (u i0) with h0 | h0 <;> rcases cov (u i3) with h1 | h1 <;>
    rcases cov (u i6) with h2 | h2 <;>
    first
      | exact h03 (GP_one_u036 hn _ _ _ m0 m3 h0 h1)
      | exact h06 (GP_one_u036 hn _ _ _ m0 m6 h0 h2)
      | exact h36 (GP_one_u036 hn _ _ _ m3 m6 h1 h2)

theorem GP_start (hk : 2 ≤ k) (h2k : 2 * k < n) (h3 : n ≠ 3 * k) (h4 : n ≠ 4 * k)
    (c₁ c₂ : GV n) :
    ∃ r, r ≠ c₁ ∧ ¬ (GP n k).Adj c₁ r ∧ r ≠ c₂ ∧ ¬ (GP n k).Adj c₂ r := by
  by_cases hn : 9 ≤ n
  · exact GP_start_large hn c₁ c₂
  · have hk4 : k ≤ 3 := by omega
    interval_cases n <;> interval_cases k <;> (try omega) <;> revert c₁ c₂ <;> decide

theorem GP_robberWins_two (hk : 2 ≤ k) (h2k : 2 * k < n) (h3 : n ≠ 3 * k) (h4 : n ≠ 4 * k) :
    RobberWins (GP n k) 2 :=
  robberWins_two (GP_deg (by omega) h2k) (GP_hQ hk h2k h3 h4) (GP_start hk h2k h3 h4)

end GPet
