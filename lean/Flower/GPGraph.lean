import Flower.Game

/-!
# Generalized Petersen graphs `GP n k`

Vertices `u i` (outer) and `v i` (inner), `i ∈ {0, …, n-1}`. Edges, indices mod `n`:

* `u i u (i+1)` (outer `n`-cycle),
* `u i v i` (spokes),
* `v i v (i+k)` (inner edges).

As in `Graph.lean`, every condition is stated on natural-number indices without `mod`, so that
`omega` does the index arithmetic. "`j ≡ i + k (mod n)`" is written `j = i + k ∨ j + n = i + k`,
which is correct whenever `i, j < n` and `k < n`. We only use `GP n k` with `1 ≤ k` and `2k < n`.
-/

namespace GPet

inductive GV (n : ℕ) where
  | u (i : Fin n)
  | v (i : Fin n)
  deriving DecidableEq

namespace GV
variable {n : ℕ}

/-- One orientation of each edge. -/
def E (k : ℕ) : GV n → GV n → Prop
  | u i, u j => j.val = i.val + 1 ∨ (i.val + 1 = n ∧ j.val = 0)
  | u i, v j => i.val = j.val
  | v _, u _ => False
  | v i, v j => j.val = i.val + k ∨ j.val + n = i.val + k

instance (k : ℕ) : DecidableRel (E (n := n) k) := fun x y => by
  cases x <;> cases y <;> unfold E <;> infer_instance

/-- `GV n ≃ Fin n ⊕ Fin n`, used for the `Fintype` instance and finite computations. -/
def toSum : GV n → Fin n ⊕ Fin n
  | u i => Sum.inl i
  | v i => Sum.inr i

def ofSum : Fin n ⊕ Fin n → GV n
  | Sum.inl i => u i
  | Sum.inr i => v i

def equivSum : GV n ≃ Fin n ⊕ Fin n where
  toFun := toSum
  invFun := ofSum
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance : Fintype (GV n) := Fintype.ofEquiv _ equivSum.symm

end GV

open GV

/-- The generalized Petersen graph `GP n k`. -/
def GP (n k : ℕ) : SimpleGraph (GV n) where
  Adj x y := x ≠ y ∧ (E k x y ∨ E k y x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (n k : ℕ) : DecidableRel (GP n k).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (E k x y ∨ E k y x)))

theorem GP_adj {n k : ℕ} {x y : GV n} : (GP n k).Adj x y ↔ x ≠ y ∧ (E k x y ∨ E k y x) :=
  Iff.rfl

end GPet
