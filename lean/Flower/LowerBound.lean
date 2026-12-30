import Flower.Graph

/-!
# Lower bound: two cops cannot catch the robber on `J n` for `n ≥ 5`

This is the Aigner–Fromme argument, specialised to two cops.

**Robber's invariant.** At the cops' turn, no cop is on or next to the robber.

**Why the robber can keep it.**
1. The cops move, and each cop `c'` is now somewhere other than the robber's vertex `r`.
2. The key local fact `hQ` says that the closed neighbourhood of `c'` contains at most one
   neighbour of `r`. (For `J n` this is where girth ≥ 5 is used: two such neighbours would give a
   triangle or a 4-cycle.)
3. So the two cops block at most two of the (at least three) neighbours of `r`.
4. The robber moves to an unblocked neighbour.
-/

namespace CopsRobber

variable {V : Type*} {G : SimpleGraph V}

/-- Abstract two-cop robber strategy (Aigner–Fromme for `δ ≥ 3` and girth `≥ 5`, stated through the
three local facts it really uses). -/
theorem robberWins_two
    (hdeg : ∀ r, ∃ x y z, G.Adj r x ∧ G.Adj r y ∧ G.Adj r z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (hQ : ∀ r c x y, c ≠ r → G.Adj r x → G.Adj r y →
      (x = c ∨ G.Adj c x) → (y = c ∨ G.Adj c y) → x = y)
    (hstart : ∀ c₁ c₂ : V, ∃ r, r ≠ c₁ ∧ ¬ G.Adj c₁ r ∧ r ≠ c₂ ∧ ¬ G.Adj c₂ r) :
    RobberWins G 2 := by
  have two : ∀ i : Fin 2, i = 0 ∨ i = 1 := by intro i; fin_cases i <;> simp
  refine ⟨fun C r => ∀ i, C i ≠ r ∧ ¬ G.Adj (C i) r, ?_, ?_⟩
  · intro C
    obtain ⟨r, h1, h2, h3, h4⟩ := hstart (C 0) (C 1)
    refine ⟨r, fun i => ?_⟩
    rcases two i with rfl | rfl
    · exact ⟨fun h => h1 h.symm, h2⟩
    · exact ⟨fun h => h3 h.symm, h4⟩
  · intro C r hS
    refine ⟨fun ⟨i, hi⟩ => (hS i).1 hi, fun C' hstep => ?_⟩
    have hne : ∀ i, C' i ≠ r := by
      intro i h
      rcases hstep i with h' | h'
      · exact (hS i).1 (h'.symm.trans h)
      · exact (hS i).2 (h ▸ h')
    refine ⟨fun ⟨i, hi⟩ => hne i hi, ?_⟩
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := hdeg r
    have key : ∀ i (u v : V), G.Adj r u → G.Adj r v →
        (u = C' i ∨ G.Adj (C' i) u) → (v = C' i ∨ G.Adj (C' i) v) → u = v :=
      fun i u v hu hv h1 h2 => hQ r (C' i) u v (hne i) hu hv h1 h2
    have bad : ∀ v, ¬ (∀ i, C' i ≠ v ∧ ¬ G.Adj (C' i) v) →
        ∃ i, v = C' i ∨ G.Adj (C' i) v := by
      intro v hv
      by_contra hcon
      apply hv
      intro i
      exact ⟨fun h => hcon ⟨i, Or.inl h.symm⟩, fun h => hcon ⟨i, Or.inr h⟩⟩
    by_cases gx : ∀ i, C' i ≠ x ∧ ¬ G.Adj (C' i) x
    · exact ⟨x, Or.inr hx, fun ⟨i, hi⟩ => (gx i).1 hi, gx⟩
    by_cases gy : ∀ i, C' i ≠ y ∧ ¬ G.Adj (C' i) y
    · exact ⟨y, Or.inr hy, fun ⟨i, hi⟩ => (gy i).1 hi, gy⟩
    by_cases gz : ∀ i, C' i ≠ z ∧ ¬ G.Adj (C' i) z
    · exact ⟨z, Or.inr hz, fun ⟨i, hi⟩ => (gz i).1 hi, gz⟩
    obtain ⟨i, hi⟩ := bad x gx
    obtain ⟨j, hj⟩ := bad y gy
    obtain ⟨l, hl⟩ := bad z gz
    exfalso
    rcases two i with rfl | rfl <;> rcases two j with rfl | rfl <;>
      rcases two l with rfl | rfl <;>
      first
        | exact hxy (key _ x y hx hy hi hj)
        | exact hxz (key _ x z hx hz hi hl)
        | exact hyz (key _ y z hy hz hj hl)

end CopsRobber

namespace Flower
open FV CopsRobber

variable {n : ℕ}

/-! ### The three local facts for `J n` -/

/-- Successor / predecessor on the inner cycle, written without `mod` so that `omega` applies. -/
def bnext (i : Fin n) : FV n :=
  if h : i.val + 1 < n then b ⟨i.val + 1, h⟩ else b ⟨0, by have := i.isLt; omega⟩
def bprev (i : Fin n) : FV n :=
  if h : 0 < i.val then b ⟨i.val - 1, by have := i.isLt; omega⟩
  else b ⟨n - 1, by have := i.isLt; omega⟩
/-- Successor / predecessor on the outer `2n`-cycle `c 0 … c (n-1) d 0 … d (n-1)`. -/
def cnext (i : Fin n) : FV n :=
  if h : i.val + 1 < n then c ⟨i.val + 1, h⟩ else d ⟨0, by have := i.isLt; omega⟩
def cprev (i : Fin n) : FV n :=
  if h : 0 < i.val then c ⟨i.val - 1, by have := i.isLt; omega⟩
  else d ⟨n - 1, by have := i.isLt; omega⟩
def dnext (i : Fin n) : FV n :=
  if h : i.val + 1 < n then d ⟨i.val + 1, h⟩ else c ⟨0, by have := i.isLt; omega⟩
def dprev (i : Fin n) : FV n :=
  if h : 0 < i.val then d ⟨i.val - 1, by have := i.isLt; omega⟩
  else c ⟨n - 1, by have := i.isLt; omega⟩

/-- Every vertex has three distinct neighbours (for `n ≥ 3`). -/
theorem J_deg (hn : 3 ≤ n) (r : FV n) :
    ∃ x y z, (J n).Adj r x ∧ (J n).Adj r y ∧ (J n).Adj r z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hi := fun (i : Fin n) => i.isLt
  cases r with
  | a i =>
      refine ⟨b i, c i, d i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [J_adj, E]
  | b i =>
      refine ⟨a i, bnext i, bprev i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try simp only [bnext, bprev]) <;> (try split_ifs) <;>
        (try simp [J_adj, E, Fin.ext_iff]) <;> omega
  | c i =>
      refine ⟨a i, cnext i, cprev i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try simp only [cnext, cprev]) <;> (try split_ifs) <;>
        (try simp [J_adj, E, Fin.ext_iff]) <;> omega
  | d i =>
      refine ⟨a i, dnext i, dprev i, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try simp only [dnext, dprev]) <;> (try split_ifs) <;>
        (try simp [J_adj, E, Fin.ext_iff]) <;> omega

/-- The girth-type fact: if `c ≠ r` then `N[c]` contains at most one neighbour of `r`.
(Equivalently `J n` has no triangles and no 4-cycles; this needs `n ≥ 5`.) -/
theorem J_hQ (hn : 5 ≤ n) (r c x y : FV n) (hcr : c ≠ r) (hx : (J n).Adj r x)
    (hy : (J n).Adj r y) (hcx : x = c ∨ (J n).Adj c x) (hcy : y = c ∨ (J n).Adj c y) :
    x = y := by
  cases r <;> cases c <;> cases x <;> cases y <;>
    simp only [J_adj, E, ne_eq, FV.a.injEq, FV.b.injEq, FV.c.injEq, FV.d.injEq,
      reduceCtorEq, Fin.ext_iff, not_false_eq_true, true_and, false_or, or_false,
      and_false, false_and, not_true_eq_false] at * <;>
    omega

/-- Two cops can never cover all of `a 0, a 1, a 2`: each closed neighbourhood contains at most
one `a`-vertex. So the robber always has a safe starting vertex. -/
theorem J_one_a (c : FV n) (i j : Fin n) (hi : a i = c ∨ (J n).Adj c (a i))
    (hj : a j = c ∨ (J n).Adj c (a j)) : i = j := by
  cases c <;>
    simp only [J_adj, E, ne_eq, FV.a.injEq, reduceCtorEq, Fin.ext_iff, not_false_eq_true,
      true_and, false_or, or_false, and_false, false_and] at * <;>
    omega

theorem J_start (hn : 3 ≤ n) (c₁ c₂ : FV n) :
    ∃ r, r ≠ c₁ ∧ ¬ (J n).Adj c₁ r ∧ r ≠ c₂ ∧ ¬ (J n).Adj c₂ r := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  by_contra hcon
  have cov : ∀ v, (v = c₁ ∨ (J n).Adj c₁ v) ∨ (v = c₂ ∨ (J n).Adj c₂ v) := by
    intro v
    by_contra hv
    apply hcon
    refine ⟨v, ?_, ?_, ?_, ?_⟩ <;> tauto
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  rcases cov (a i0) with h0 | h0 <;> rcases cov (a i1) with h1 | h1 <;>
    rcases cov (a i2) with h2 | h2 <;>
    first
      | exact h01 (J_one_a _ _ _ h0 h1)
      | exact h02 (J_one_a _ _ _ h0 h2)
      | exact h12 (J_one_a _ _ _ h1 h2)

theorem J_robberWins_two (hn : 5 ≤ n) : RobberWins (J n) 2 :=
  robberWins_two (J_deg (by omega)) (J_hQ hn) (J_start (by omega))

/-- **Lower bound.** For `n ≥ 5`, any winning team of cops on `J n` has at least three cops. -/
theorem J_lower (hn : 5 ≤ n) : ∀ k, CopsWin (J n) k → 3 ≤ k := by
  haveI : Nonempty (FV n) := ⟨a ⟨0, by omega⟩⟩
  exact le_of_robberWins (J_robberWins_two hn)

end Flower
