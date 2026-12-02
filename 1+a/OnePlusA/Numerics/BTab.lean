/-!
# Balanced Binary Lookup Table `BTab`

`O(log n)` structural binary tree indexed by `ℕ` bits for fast kernel `by decide`
evaluation (avoiding `Array.getD` linear/quadratic kernel reduction traps).
-/

namespace OnePlusA.Numerics

/-- Structural binary lookup tree indexed by `Nat`. -/
inductive BTab (α : Type) where
  | empty : BTab α
  | node (val : α) (left right : BTab α) : BTab α
  deriving Repr, DecidableEq

namespace BTab

/-- `O(log n)` bit-indexed lookup returning `default` out of bounds. -/
def getD {α : Type} : BTab α → Nat → α → α
  | .empty, _, d => d
  | .node v _ _, 0, _ => v
  | .node _ l r, n + 1, d =>
      let m := n / 2
      if n % 2 = 0 then l.getD m d else r.getD m d

/-- Construct a balanced `BTab` from a function on `Nat` indices (`step = 1`, `offset = 0`, `fuel ≥ log₂ size + 1`). -/
def ofNatFnAux {α : Type} (f : Nat → α) : Nat → Nat → Nat → Nat → BTab α
  | _, 0, _, _ => .empty
  | fuel + 1, size, offset, step =>
      let v := f offset
      let rem := size - 1
      let halfL := (rem + 1) / 2
      let halfR := rem / 2
      .node v
        (if halfL = 0 then .empty else ofNatFnAux f fuel halfL (offset + step) (step * 2))
        (if halfR = 0 then .empty else ofNatFnAux f fuel halfR (offset + 2 * step) (step * 2))
  | 0, _, _, _ => .empty

def ofNatFn {α : Type} (f : Nat → α) (fuel size offset : Nat) : BTab α :=
  ofNatFnAux f fuel size offset 1

end BTab

end OnePlusA.Numerics
