import Flower.Graph

/-!
# Upper bound: three cops catch the robber on `J n`

**Abstract setting (`CyclicDecomp`).** The vertices are split into columns `0, …, n-1`
(`π v` is the column of `v`), and:
* every edge joins two columns that are equal or cyclically consecutive (`col`);
* every column `i` has a vertex `a i` that is equal or adjacent to every vertex of the column
  (`dom`).

**The "rolling wall" strategy for three cops.**
* Cop 0 sits on `a 0` forever. Cop 1 sits on `a f` (the front wall).
* While the walls stand, the robber is confined to the columns `f+1, …, n-1`. Entering column
  `0` or column `f` puts it next to a wall cop, which then captures it.
* Cop 2 (the walker) walks along any path to `a (f+1)`. When it arrives, a robber in column `f+1`
  is captured; otherwise the robber is in columns `f+2, …`.
* The walker becomes the new front wall, the old front-wall cop becomes the walker, and `f`
  increases.
* When `f = n-1` there are no columns left, so the robber has already been caught.

For `J n` the columns are `{a i, b i, c i, d i}` and `a i` dominates column `i`, because it is
adjacent to `b i, c i, d i`.
-/

namespace CopsRobber

variable {V : Type*} {G : SimpleGraph V}

theorem step_comp {k : ℕ} {C C' : Fin k → V} (h : Step G C C') (σ : Fin k → Fin k) :
    Step G (C ∘ σ) (C' ∘ σ) := fun i => h (σ i)

/-- Renaming the cops does not change who wins. -/
theorem CopWin.perm {k : ℕ} (σ : Equiv.Perm (Fin k)) {C : Fin k → V} {r : V}
    (h : CopWin G C r) : CopWin G (C ∘ σ) r := by
  induction h with
  | caught hc =>
      obtain ⟨i, hi⟩ := hc
      exact CopWin.caught ⟨σ.symm i, by simp [hi]⟩
  | capture C' hs hc =>
      obtain ⟨i, hi⟩ := hc
      exact CopWin.capture (C' ∘ σ) (step_comp hs σ) ⟨σ.symm i, by simp [hi]⟩
  | move C' hs _ ih =>
      exact CopWin.move (C' ∘ σ) (step_comp hs σ) ih

/-- If the robber is on or next to some cop, the cops win immediately. -/
theorem copWin_of_near {k : ℕ} {C : Fin k → V} {r : V} (i : Fin k)
    (h : r = C i ∨ G.Adj (C i) r) : CopWin G C r := by
  classical
  rcases h with h | h
  · exact CopWin.caught ⟨i, h.symm⟩
  · refine CopWin.capture (Function.update C i r) ?_ ⟨i, by simp⟩
    intro j
    by_cases hj : j = i
    · subst hj; right; simpa using h
    · left; simp [Function.update_apply, hj]

/-- A cyclic decomposition of `G` into `n` dominated columns. -/
structure CyclicDecomp (G : SimpleGraph V) (n : ℕ) where
  π : V → ℕ
  π_lt : ∀ v, π v < n
  a : ℕ → V
  dom : ∀ v, v = a (π v) ∨ G.Adj (a (π v)) v
  col : ∀ u v, G.Adj u v →
    (π v ≤ π u + 1 ∧ π u ≤ π v + 1) ∨ (π u + 1 = n ∧ π v = 0) ∨ (π v + 1 = n ∧ π u = 0)

namespace CyclicDecomp

variable {n : ℕ} (D : CyclicDecomp G n)

theorem near {r : V} {i : ℕ} (h : D.π r = i) : r = D.a i ∨ G.Adj (D.a i) r := by
  have := D.dom r; rwa [h] at this

/-- A robber in columns `f+1, …, n-1` that moves one step ends up in columns `f+1, …, n-1`, in
column `f`, or in column `0`. -/
theorem robber_step {f : ℕ} {r r' : V} (hr : f + 1 ≤ D.π r) (hr' : r' = r ∨ G.Adj r r') :
    f + 1 ≤ D.π r' ∨ D.π r' = f ∨ D.π r' = 0 := by
  rcases hr' with rfl | hadj
  · exact Or.inl hr
  · have h1 := D.col r r' hadj
    have h2 := D.π_lt r
    have h3 := D.π_lt r'
    omega

/-- The rolling-wall lemma. With walls at `a 0` and `a f` and the walker anywhere, a robber in columns
`f+1, …, n-1` loses (cops to move). Induction on the number `m` of columns left, and inside that,
induction on a walk taking the walker to `a (f+1)`. -/
theorem rollingWall (hconn : G.Preconnected) :
    ∀ m f, f + m + 1 = n → ∀ w r, f + 1 ≤ D.π r → CopWin G ![D.a 0, D.a f, w] r := by
  intro m
  induction m with
  | zero =>
      intro f hf w r hr
      have := D.π_lt r
      omega
  | succ m ih =>
      intro f hf w r hr
      obtain ⟨p⟩ := hconn w (D.a (f + 1))
      generalize hv : D.a (f + 1) = v at p
      induction p generalizing r with
      | nil =>
          -- the walker has reached `a (f+1)`
          rename_i u
          by_cases hcol : D.π r = f + 1
          · refine copWin_of_near 2 ?_
            have := D.near hcol
            simpa [hv] using this
          · have h := ih (f + 1) (by omega) (D.a f) r (by omega)
            have h' := CopWin.perm (Equiv.swap (1 : Fin 3) 2) h
            convert h' using 1
            funext i
            fin_cases i <;> simp [Equiv.swap_apply_def, hv]
      | cons hadj p' ihp =>
          rename_i u₀ u₁ u₂
          refine CopWin.move ![D.a 0, D.a f, u₁] ?_ ?_
          · intro i
            fin_cases i <;> simp [hadj]
          · intro r' hr'
            rcases D.robber_step hr hr' with h | h | h
            · exact ihp r' h hv
            · exact copWin_of_near 1 (by simpa using D.near h)
            · exact copWin_of_near 0 (by simpa using D.near h)

/-- **Three cops suffice** on any connected graph with a cyclic dominated decomposition. -/
theorem copsWin_three (D : CyclicDecomp G n) (hconn : G.Preconnected) : CopsWin G 3 := by
  refine ⟨![D.a 0, D.a 0, D.a 0], fun r => ?_⟩
  by_cases h : D.π r = 0
  · exact copWin_of_near 0 (by simpa using D.near h)
  · have := D.π_lt r
    exact D.rollingWall hconn (n - 1) 0 (by omega) (D.a 0) r (by omega)

end CyclicDecomp

end CopsRobber

namespace Flower
open FV CopsRobber

variable {n : ℕ}

/-- The column of a vertex of `J n`. -/
def col : FV n → ℕ
  | a i => i.val
  | b i => i.val
  | c i => i.val
  | d i => i.val

/-- The dominating vertex of column `i`. -/
def aOf [NeZero n] (i : ℕ) : FV n :=
  if h : i < n then a ⟨i, h⟩ else a ⟨0, Nat.pos_of_neZero n⟩

theorem aOf_val [NeZero n] (i : Fin n) : (aOf i.val : FV n) = a i := by
  simp [aOf, i.isLt]

/-- The columns of `J n` form a cyclic dominated decomposition. -/
def decomp [NeZero n] : CyclicDecomp (J n) n where
  π := col
  π_lt v := by cases v <;> simp [col]
  a := aOf
  dom v := by
    cases v with
    | a i => left; simp [col, aOf_val]
    | b i => right; simp [col, aOf_val, J_adj, E]
    | c i => right; simp [col, aOf_val, J_adj, E]
    | d i => right; simp [col, aOf_val, J_adj, E]
  col u v h := by
    cases u <;> cases v <;> simp only [col] <;>
      simp only [J_adj, E, ne_eq, FV.a.injEq, FV.b.injEq, FV.c.injEq, FV.d.injEq,
        reduceCtorEq, Fin.ext_iff, not_false_eq_true, true_and, false_or, or_false,
        and_false, false_and, not_true_eq_false] at h <;> omega

/-- `J n` is connected: `a i – b i – b (i+1) – a (i+1)`, and every vertex is next to some `a i`. -/
theorem J_preconnected [NeZero n] : (J n).Preconnected := by
  have h0 : 0 < n := Nat.pos_of_neZero n
  let a0 : FV n := a ⟨0, h0⟩
  have reach_a : ∀ i (hi : i < n), (J n).Reachable a0 (a ⟨i, hi⟩) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
        intro hi
        have h1 : (J n).Adj (a ⟨i, by omega⟩) (b ⟨i, by omega⟩) := by simp [J_adj, E]
        have h2 : (J n).Adj (b ⟨i, by omega⟩) (b ⟨i + 1, hi⟩) := by
          simp [J_adj, E, Fin.ext_iff]
        have h3 : (J n).Adj (b ⟨i + 1, hi⟩) (a ⟨i + 1, hi⟩) := by simp [J_adj, E]
        exact (ih (by omega)).trans (h1.reachable.trans (h2.reachable.trans h3.reachable))
  have reach : ∀ v, (J n).Reachable a0 v := by
    intro v
    cases v with
    | a i => exact reach_a i.val i.isLt
    | b i =>
        have hadj : (J n).Adj (a i) (b i) := by simp [J_adj, E]
        exact (reach_a i.val i.isLt).trans hadj.reachable
    | c i =>
        have hadj : (J n).Adj (a i) (c i) := by simp [J_adj, E]
        exact (reach_a i.val i.isLt).trans hadj.reachable
    | d i =>
        have hadj : (J n).Adj (a i) (d i) := by simp [J_adj, E]
        exact (reach_a i.val i.isLt).trans hadj.reachable
  intro u v
  exact (reach u).symm.trans (reach v)

/-- **Upper bound.** Three cops win on `J n` for every `n ≥ 1`. -/
theorem J_upper [NeZero n] : CopsWin (J n) 3 :=
  decomp.copsWin_three J_preconnected

end Flower
