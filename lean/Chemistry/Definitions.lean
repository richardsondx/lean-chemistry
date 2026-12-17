import Chemistry.Floor
import Chemistry.Core

/-!
# Chemistry, definitions

The field's core objects as real Lean types: element, molecule,
reaction, amount of substance, and concentration. Validity conditions
(the symbol is not empty, masses and atomic numbers are positive, atom
counts and stoichiometric coefficients are positive, a reaction is
balanced) are fields of the structures themselves, so no value of
these types can break them. Amounts are in whole moles, volumes in
whole litres, and a concentration is the exact pair (amount, volume):
its rate in moles per litre is stated by cross-multiplication, never
by a rounded division. This file uses Lean core only. Every proof in
this file is complete.
-/

namespace Chemistry.Definitions

open Chemistry.Floor Chemistry.Core

/-- A chemical element: its symbol, its atomic number (the number of
protons), and its atomic mass in the whole-number scale that
`Chemistry.Core.molarMass` uses. The symbol is not empty and both
numbers are positive, by construction. -/
structure Element where
  symbol : String
  atomicNumber : Nat
  mass : Nat
  symbol_ne : symbol ≠ ""
  atomicNumber_pos : 0 < atomicNumber
  mass_pos : 0 < mass

/-- Hydrogen, H: atomic number 1, atomic mass 1. -/
def hydrogen : Element where
  symbol := "H"
  atomicNumber := 1
  mass := 1
  symbol_ne := by decide
  atomicNumber_pos := Nat.one_pos
  mass_pos := Nat.one_pos

/-- Oxygen, O: atomic number 8, atomic mass 16. -/
def oxygen : Element where
  symbol := "O"
  atomicNumber := 8
  mass := 16
  symbol_ne := by decide
  atomicNumber_pos := by decide
  mass_pos := by decide

/-- Carbon, C: atomic number 6, atomic mass 12. -/
def carbon : Element where
  symbol := "C"
  atomicNumber := 6
  mass := 12
  symbol_ne := by decide
  atomicNumber_pos := by decide
  mass_pos := by decide

/-- The total mass of a list of `(element, count)` rows: each row
contributes `count * element.mass`. -/
def listMass : List (Element × Nat) → Nat
  | [] => 0
  | (e, count) :: rest => count * e.mass + listMass rest

/-- The `(count, mass)` pairs of a list of `(element, count)` rows, in
the order `Chemistry.Core.molarMass` consumes. -/
def massInputs : List (Element × Nat) → List (Nat × Nat)
  | [] => []
  | (e, count) :: rest => (count, e.mass) :: massInputs rest

/-- `listMass` is `Core.molarMass` of the same rows: the definition
layer and the bench layer compute the same molar mass. -/
theorem listMass_eq (xs : List (Element × Nat)) :
    listMass xs = Chemistry.Core.molarMass (massInputs xs) := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨e, count⟩ := p
    simp [listMass, massInputs, Chemistry.Core.molarMass, ih]

/-- A positive mass for every row of a nonempty list makes the total
mass positive. -/
theorem listMass_pos (xs : List (Element × Nat)) (hne : xs ≠ [])
    (hpos : ∀ p ∈ xs, 0 < p.2 ∧ 0 < p.1.mass) : 0 < listMass xs := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons p rest =>
    obtain ⟨e, count⟩ := p
    have h := hpos (e, count) (by simp)
    simp [listMass]
    have hmul : 0 < count * e.mass := Nat.mul_pos h.1 h.2
    omega

/-- A molecule: its composition as `(element, count)` rows. The list
is nonempty and every count is positive, by construction. This states
composition only; it does not state geometry or bonds. -/
structure Molecule where
  atoms : List (Element × Nat)
  nonempty : atoms ≠ []
  counts_pos : ∀ p ∈ atoms, 0 < p.2

/-- The molar mass of a molecule, in the `Core.molarMass` scale. -/
def Molecule.molarMass (m : Molecule) : Nat := listMass m.atoms

/-- Every molecule has positive molar mass: a nonempty composition of
positive counts of positive-mass elements cannot weigh nothing. -/
theorem Molecule.molarMass_pos (m : Molecule) : 0 < m.molarMass := by
  apply listMass_pos m.atoms m.nonempty
  intro p hp
  exact ⟨m.counts_pos p hp, p.1.mass_pos⟩

/-- A molecule's molar mass is the bench layer's `Core.molarMass` of
its `(count, mass)` pairs. -/
theorem Molecule.molarMass_eq_core (m : Molecule) :
    m.molarMass = Chemistry.Core.molarMass (massInputs m.atoms) :=
  listMass_eq m.atoms

/-- The count of one element symbol in a list of `(element, count)`
rows: rows naming the symbol add their counts, other rows add zero. -/
def countOfList : List (Element × Nat) → String → Nat
  | [], _ => 0
  | (e, count) :: rest, s => (if e.symbol = s then count else 0) + countOfList rest s

/-- The count of one element symbol in a molecule. -/
def Molecule.countOf (m : Molecule) (s : String) : Nat :=
  countOfList m.atoms s

/-- Counts add when compositions are joined. -/
theorem countOfList_append (xs ys : List (Element × Nat)) (s : String) :
    countOfList (xs ++ ys) s = countOfList xs s + countOfList ys s := by
  induction xs with
  | nil => simp [countOfList]
  | cons p rest ih =>
    obtain ⟨e, count⟩ := p
    simp [countOfList, ih, Nat.add_assoc]

/-- The molecule's composition as floor atom counts: one
`Floor.AtomCount` per row, naming the element symbol and its count. -/
def Molecule.atomCounts (m : Molecule) : List AtomCount :=
  m.atoms.map (fun p => { element := p.1.symbol, count := p.2 })

/-- Every projected atom count is positive, because every row count
of the molecule is positive. -/
theorem Molecule.atomCounts_pos (m : Molecule) (a : AtomCount)
    (ha : a ∈ m.atomCounts) : 0 < a.count := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact m.counts_pos p hp

/-- Water, H₂O: two hydrogen rows' worth of atoms, stated as one row
of two hydrogens and one row of one oxygen. -/
def water : Molecule where
  atoms := [(hydrogen, 2), (oxygen, 1)]
  nonempty := by decide
  counts_pos := by
    intro p hp
    simp at hp
    rcases hp with rfl | rfl | rfl <;> decide

/-- Water's molar mass is 18, through the general `listMass`, not a
standalone bench proof. -/
theorem water_molarMass : water.molarMass = 18 := rfl

/-- An amount of substance, in whole moles. Zero is a valid amount;
nonnegativity comes from `Nat` itself. -/
structure Amount where
  mol : Nat

/-- The number of particles in an amount: the bench layer's
`Core.particleCount` of its moles, so the Avogadro conversion lives in
one place. -/
def Amount.particles (a : Amount) : Nat := particleCount a.mol

/-- Amounts add by adding moles. -/
def Amount.add (a b : Amount) : Amount := ⟨a.mol + b.mol⟩

/-- Particles add over amounts, for all amounts: the particles in
`a + b` moles are the particles in `a` plus the particles in `b`.
This is `Core.particleCount_add` stated at the definition layer. -/
theorem Amount.particles_add (a b : Amount) :
    (a.add b).particles = a.particles + b.particles :=
  particleCount_add a.mol b.mol

/-- The total atoms of one element symbol on one side of a reaction:
each `(molecule, coefficient)` row contributes
`coefficient * (count of the symbol in the molecule)`. -/
def sideTotal : List (Molecule × Nat) → String → Nat
  | [], _ => 0
  | (m, coeff) :: rest, s => coeff * m.countOf s + sideTotal rest s

/-- Side totals add when sides are joined. -/
theorem sideTotal_append (xs ys : List (Molecule × Nat)) (s : String) :
    sideTotal (xs ++ ys) s = sideTotal xs s + sideTotal ys s := by
  induction xs with
  | nil => simp [sideTotal]
  | cons p rest ih =>
    obtain ⟨m, coeff⟩ := p
    simp [sideTotal, ih]
    omega

/-- A chemical reaction: reactant and product sides as
`(molecule, coefficient)` rows, where a coefficient is a
stoichiometric multiplicity. Both sides are nonempty, every
coefficient is positive, and the reaction is balanced: for every
element symbol, the total atoms on the two sides are equal. All of
that is bundled, so this type holds balanced equations only. -/
structure Reaction where
  reactants : List (Molecule × Nat)
  products : List (Molecule × Nat)
  reactants_nonempty : reactants ≠ []
  products_nonempty : products ≠ []
  reactants_coeff_pos : ∀ p ∈ reactants, 0 < p.2
  products_coeff_pos : ∀ p ∈ products, 0 < p.2
  balanced : ∀ s : String, sideTotal reactants s = sideTotal products s

/-- Joining two balanced reactions side by side gives a balanced
reaction: nonemptiness and coefficient positivity survive the join,
and balance follows from `sideTotal_append` and the two balances. -/
def Reaction.append (r₁ r₂ : Reaction) : Reaction where
  reactants := r₁.reactants ++ r₂.reactants
  products := r₁.products ++ r₂.products
  reactants_nonempty := by
    intro h
    exact r₁.reactants_nonempty (List.eq_nil_of_append_eq_nil h).1
  products_nonempty := by
    intro h
    exact r₁.products_nonempty (List.eq_nil_of_append_eq_nil h).1
  reactants_coeff_pos := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact r₁.reactants_coeff_pos p h
    · exact r₂.reactants_coeff_pos p h
  products_coeff_pos := by
    intro p hp
    rcases List.mem_append.mp hp with h | h
    · exact r₁.products_coeff_pos p h
    · exact r₂.products_coeff_pos p h
  balanced := by
    intro s
    rw [sideTotal_append, sideTotal_append, r₁.balanced s, r₂.balanced s]

/-- A concentration: an amount in a volume of whole litres, the
volume positive by construction. The pair is exact and unreduced:
one mole in two litres is a different pair from two moles in four
litres, and the rate theorem below states when two such statements
about one concentration agree. -/
structure Concentration where
  amount : Amount
  litres : Nat
  volume_pos : 0 < litres

/-- `HasRate c n d` states that concentration `c` is `n / d` moles
per litre, by cross-multiplication: `amount * d = n * litres`, with
`d` positive. No rounded division is involved. -/
def Concentration.HasRate (c : Concentration) (n d : Nat) : Prop :=
  0 < d ∧ c.amount.mol * d = n * c.litres

/-- The rate of a concentration is unique as a rate: if `c` is both
`n / d` and `n' / d'` moles per litre, then `n * d' = n' * d`, for
all numerators and denominators. -/
theorem Concentration.hasRate_unique (c : Concentration) (n d n' d' : Nat)
    (h : c.HasRate n d) (h' : c.HasRate n' d') : n * d' = n' * d := by
  obtain ⟨hd, hEq⟩ := h
  obtain ⟨hd', hEq'⟩ := h'
  have key : (n * d') * c.litres = (n' * d) * c.litres := by
    calc (n * d') * c.litres = (n * c.litres) * d' := by ac_rfl
      _ = (c.amount.mol * d) * d' := by rw [← hEq]
      _ = (c.amount.mol * d') * d := by ac_rfl
      _ = (n' * c.litres) * d := by rw [← hEq']
      _ = (n' * d) * c.litres := by ac_rfl
  exact Nat.mul_right_cancel c.volume_pos key

/-- The concentration with twice the amount in twice the volume. -/
def Concentration.double (c : Concentration) : Concentration where
  amount := ⟨2 * c.amount.mol⟩
  litres := 2 * c.litres
  volume_pos := Nat.mul_pos (by decide) c.volume_pos

/-- Doubling both the amount and the volume keeps every rate: if `c`
is `n / d` moles per litre, the doubled concentration is too. -/
theorem Concentration.hasRate_double (c : Concentration) (n d : Nat)
    (h : c.HasRate n d) : c.double.HasRate n d := by
  obtain ⟨hd, hEq⟩ := h
  refine ⟨hd, ?_⟩
  show 2 * c.amount.mol * d = n * (2 * c.litres)
  calc 2 * c.amount.mol * d = 2 * (c.amount.mol * d) := by ac_rfl
    _ = 2 * (n * c.litres) := by rw [hEq]
    _ = n * (2 * c.litres) := by ac_rfl

end Chemistry.Definitions
