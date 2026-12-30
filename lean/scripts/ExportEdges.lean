import Flower
open Flower FV
/-- Print the edge list of `J n` using the vertex encoding `enc`. -/
def edges (n : ℕ) [NeZero n] : List (ℕ × ℕ) :=
  ((List.range (4 * n)).flatMap fun i => (List.range (4 * n)).map fun j => (i, j)).filter
    fun p => p.1 < p.2 && decide ((J n).Adj (dec p.1) (dec p.2))
#eval (edges 5)
#eval (edges 7)
#eval (edges 9)
