import Mathlib

/-!
# The game of Cops and Robbers

We formalise the game exactly as in Section 2.1 of the paper.

* `k` cops are placed on vertices (several cops may share a vertex).
* The robber then chooses a vertex, knowing where the cops are.
* Then the players alternate, cops first. On their turn every cop either stays or moves
  along an edge; on the robber's turn the robber does the same.
* The cops win if at some moment a cop and the robber are on the same vertex.

`CopWin G C r` means: the cops are at `C`, the robber is at `r`, it is the cops' turn, and the
cops can force a capture in finitely many moves. It is defined inductively (the least set of
positions closed under "the cops can move into it"), which is the standard way to define the
winning region of a reachability game.

`RobberWins G k` means: there is a set `S` of positions that the robber can stay inside forever.
This is a *safety* invariant: it certifies that `k` cops cannot win.

We prove that the two notions are exclusive (`not_copsWin_of_robberWins`). So a robber
invariant really does show that `k` cops are not enough.
-/

namespace CopsRobber

variable {V : Type*} (G : SimpleGraph V)

/-- One round of cop movement: every cop stays where it is or moves to a neighbour. -/
def Step {k : ℕ} (C C' : Fin k → V) : Prop :=
  ∀ i, C' i = C i ∨ G.Adj (C i) (C' i)

/-- The robber at `r` shares a vertex with some cop. -/
def Caught {k : ℕ} (C : Fin k → V) (r : V) : Prop :=
  ∃ i, C i = r

instance {k : ℕ} [DecidableEq V] (C : Fin k → V) (r : V) : Decidable (Caught C r) := by
  unfold Caught; infer_instance

/-- `CopWin G C r`: it is the cops' turn, cops at `C`, robber at `r`, and the cops can force a
capture.
* `caught`: the robber is already on a cop's vertex.
* `capture`: some cop moves onto the robber.
* `move`: the cops move to `C'`, and wherever the robber then goes (staying put or moving along
  an edge), the cops can still force a capture from the new position. -/
inductive CopWin {k : ℕ} : (Fin k → V) → V → Prop
  | caught {C : Fin k → V} {r : V} : Caught C r → CopWin C r
  | capture {C : Fin k → V} {r : V} (C' : Fin k → V) :
      Step G C C' → Caught C' r → CopWin C r
  | move {C : Fin k → V} {r : V} (C' : Fin k → V) :
      Step G C C' → (∀ r', (r' = r ∨ G.Adj r r') → CopWin C' r') → CopWin C r

/-- `k` cops have a winning strategy: some placement wins against every robber placement. -/
def CopsWin (k : ℕ) : Prop :=
  ∃ C : Fin k → V, ∀ r, CopWin G C r

/-- The closure condition for a robber invariant `S`. From any position in `S` (cops to move),
the robber is not caught. Whatever the cops do, they don't land on the robber, and the robber has
a reply (stay or move along an edge) that avoids the cops and stays inside `S`. -/
def RobberSafe {k : ℕ} (S : (Fin k → V) → V → Prop) : Prop :=
  ∀ C r, S C r → ¬ Caught C r ∧
    ∀ C', Step G C C' → ¬ Caught C' r ∧
      ∃ r', (r' = r ∨ G.Adj r r') ∧ ¬ Caught C' r' ∧ S C' r'

/-- The robber can evade `k` cops forever. Whatever the placement, the robber can start inside a
safe invariant set. -/
def RobberWins (k : ℕ) : Prop :=
  ∃ S : (Fin k → V) → V → Prop, (∀ C, ∃ r, S C r) ∧ RobberSafe G S

variable {G}

theorem not_copWin_of_safe {k : ℕ} {S : (Fin k → V) → V → Prop} (hS : RobberSafe G S)
    {C : Fin k → V} {r : V} (h : CopWin G C r) : ¬ S C r := by
  induction h with
  | caught hc => exact fun hs => (hS _ _ hs).1 hc
  | capture C' hstep hc =>
      exact fun hs => ((hS _ _ hs).2 C' hstep).1 hc
  | move C' hstep _ ih =>
      intro hs
      obtain ⟨-, r', hr', -, hs'⟩ := (hS _ _ hs).2 C' hstep
      exact ih r' hr' hs'

/-- A robber invariant really refutes every cop strategy. -/
theorem not_copsWin_of_robberWins {k : ℕ} (h : RobberWins G k) : ¬ CopsWin G k := by
  rintro ⟨C, hC⟩
  obtain ⟨S, hstart, hS⟩ := h
  obtain ⟨r, hr⟩ := hstart C
  exact not_copWin_of_safe hS (hC r) hr

/-- With no cops the robber trivially wins (on a nonempty graph). -/
theorem robberWins_zero [Nonempty V] : RobberWins G 0 := by
  refine ⟨fun _ _ => True, fun _ => ⟨Classical.arbitrary V, trivial⟩, ?_⟩
  intro C r _
  refine ⟨fun ⟨i, _⟩ => i.elim0, fun C' _ => ⟨fun ⟨i, _⟩ => i.elim0, r, Or.inl rfl,
    fun ⟨i, _⟩ => i.elim0, trivial⟩⟩

/-- Duplicate the first cop. A robber who can escape `k+2` cops can escape `k+1` cops: pretend
there is an extra cop shadowing cop `0`. -/
def dup {k : ℕ} (C : Fin (k + 1) → V) : Fin (k + 2) → V := Fin.cons (C 0) C

theorem step_dup {k : ℕ} {C C' : Fin (k + 1) → V} (h : Step G C C') :
    Step G (dup C) (dup C') := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [dup] using h 0
  · simpa [dup] using h j

theorem caught_dup_iff {k : ℕ} {C : Fin (k + 1) → V} {r : V} :
    Caught (dup C) r ↔ Caught C r := by
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.cases (fun h => ⟨0, by simpa [dup] using h⟩)
      (fun j h => ⟨j, by simpa [dup] using h⟩) i hi
  · rintro ⟨i, hi⟩
    exact ⟨i.succ, by simpa [dup] using hi⟩

theorem robberWins_of_succ {k : ℕ} (h : RobberWins G (k + 2)) : RobberWins G (k + 1) := by
  obtain ⟨S, hstart, hS⟩ := h
  refine ⟨fun C r => S (dup C) r, fun C => hstart (dup C), ?_⟩
  intro C r hs
  obtain ⟨hnc, hmove⟩ := hS _ _ hs
  refine ⟨fun hc => hnc (caught_dup_iff.2 hc), fun C' hstep => ?_⟩
  obtain ⟨hnc', r', hr', hnc'', hs'⟩ := hmove (dup C') (step_dup hstep)
  exact ⟨fun hc => hnc' (caught_dup_iff.2 hc), r', hr',
    fun hc => hnc'' (caught_dup_iff.2 hc), hs'⟩

/-- If the robber beats `m` cops then it beats every smaller number of cops. -/
theorem robberWins_mono [Nonempty V] {m : ℕ} (h : RobberWins G m) :
    ∀ k ≤ m, RobberWins G k := by
  induction m with
  | zero => intro k hk; rw [Nat.le_zero.1 hk]; exact robberWins_zero
  | succ m ih =>
      intro k hk
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · cases m with
        | zero => rw [Nat.lt_one_iff.1 hk]; exact robberWins_zero
        | succ m => exact ih (robberWins_of_succ h) k (Nat.lt_succ_iff.1 hk)
      · exact h

/-- The cop number: the least `k` such that `k` cops win. (`sInf ∅ = 0` in `ℕ`, but every finite
graph is cop-win for `|V|` cops; see `copsWin_of_surj`.) -/
noncomputable def copNumber (G : SimpleGraph V) : ℕ := sInf {k | CopsWin G k}

theorem copNumber_eq {k : ℕ} (hw : CopsWin G k) (hl : ∀ j, CopsWin G j → k ≤ j) :
    copNumber G = k :=
  le_antisymm (Nat.sInf_le hw) (le_csInf ⟨k, hw⟩ hl)

/-- A lower bound from a robber strategy: if the robber beats `m` cops then the cop number is
at least `m+1`. -/
theorem le_of_robberWins [Nonempty V] {m : ℕ} (h : RobberWins G m) :
    ∀ k, CopsWin G k → m + 1 ≤ k := by
  intro k hk
  by_contra hlt
  exact not_copsWin_of_robberWins (robberWins_mono h k (by omega)) hk

/-- If there are enough cops to occupy every vertex then the cops win. -/
theorem copsWin_of_surj {k : ℕ} (C : Fin k → V) (hC : Function.Surjective C) :
    CopsWin G k :=
  ⟨C, fun r => CopWin.caught (hC r)⟩

end CopsRobber
