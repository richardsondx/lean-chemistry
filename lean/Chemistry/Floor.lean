import Init

/-!
# Chemistry, floor

This file states the first definitions for this field.
A claim in this field can be stated in Lean only after these definitions exist.
This file uses Lean core only. Every proof in this file is complete.
-/

namespace Chemistry.Floor

inductive BondType where
  | single | double | triple | aromatic
  deriving DecidableEq, Repr

/-- The number of electron pairs a bond type names. Aromatic bonds name zero here, since the floor states no pair count for them. -/
def BondType.pairs : BondType -> Nat
  | .single => 1
  | .double => 2
  | .triple => 3
  | .aromatic => 0

/-- An atom count for one element in one formula. -/
structure AtomCount where
  element : String
  count : Nat
  deriving Repr

theorem single_bond_pairs : BondType.pairs .single = 1 := rfl

theorem triple_bond_pairs : BondType.pairs .triple = 3 := rfl

end Chemistry.Floor
