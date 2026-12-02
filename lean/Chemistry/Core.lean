import Init

/-!
# Chemistry, core

This file proves the first core results for this field: the mole and
Avogadro count, the molar mass of a compound, and the empirical formula
from shares. This file uses Lean core only. Every proof in this file
is complete.
-/

namespace Chemistry.Core

/-! ## Problem 1: Mole and Avogadro count

One mole of a substance contains exactly Avogadro's number of particles,
6.02214076 × 10^23. The particle count for `n` moles is `n` times that
number: `particles = moles × Avogadro number`.
-/

/-- Avogadro's number: the exact number of particles in one mole,
6.02214076 × 10^23, as fixed by the SI definition. -/
def avogadroNumber : Nat := 602214076000000000000000

/-- The number of particles in `moles` moles of a substance. -/
def particleCount (moles : Nat) : Nat :=
  moles * avogadroNumber

theorem particleCount_zero : particleCount 0 = 0 :=
  Nat.zero_mul _

theorem particleCount_one : particleCount 1 = avogadroNumber :=
  Nat.one_mul _

theorem particleCount_two : particleCount 2 = 2 * avogadroNumber :=
  rfl

/-- Particle counts add over amounts: the particles in `a + b` moles are
the particles in `a` moles plus the particles in `b` moles. -/
theorem particleCount_add (a b : Nat) :
    particleCount (a + b) = particleCount a + particleCount b :=
  Nat.add_mul a b avogadroNumber

/-- Dividing a particle count by Avogadro's number recovers the moles. -/
theorem particleCount_div_avogadro (n : Nat) :
    particleCount n / avogadroNumber = n :=
  Nat.mul_div_cancel n (by decide)

/-! ## Problem 2: Molar mass of a compound

The molar mass of a compound, in grams per mole, is the sum over its
elements of the atom count times the element's atomic mass:
`molar mass = Σ count × atomic mass`. A formula here is a list of
`(atom count, atomic mass)` pairs, one pair per element.
-/

/-- The molar mass of a formula given as `(count, atomic mass)` pairs. -/
def molarMass : List (Nat × Nat) → Nat
  | [] => 0
  | (count, mass) :: rest => count * mass + molarMass rest

/-- Water, H₂O: two hydrogen atoms of mass 1 and one oxygen of mass 16. -/
def waterFormula : List (Nat × Nat) := [(2, 1), (1, 16)]

/-- Carbon dioxide, CO₂: one carbon of mass 12 and two oxygens of mass 16. -/
def carbonDioxideFormula : List (Nat × Nat) := [(1, 12), (2, 16)]

/-- Methane, CH₄: one carbon of mass 12 and four hydrogens of mass 1. -/
def methaneFormula : List (Nat × Nat) := [(1, 12), (4, 1)]

theorem molarMass_water : molarMass waterFormula = 18 := rfl

theorem molarMass_carbonDioxide : molarMass carbonDioxideFormula = 44 := rfl

theorem molarMass_methane : molarMass methaneFormula = 16 := rfl

theorem molarMass_singleton (count mass : Nat) :
    molarMass [(count, mass)] = count * mass := by
  simp [molarMass]

/-- The molar mass of a joined formula is the sum of the molar masses:
masses add when formulas are combined. -/
theorem molarMass_append (xs ys : List (Nat × Nat)) :
    molarMass (xs ++ ys) = molarMass xs + molarMass ys := by
  induction xs with
  | nil => simp [molarMass]
  | cons p rest ih =>
    obtain ⟨count, mass⟩ := p
    simp [molarMass, ih, Nat.add_assoc]

/-! ## Problem 3: Empirical formula from shares

The empirical formula is the simplest whole-number ratio of the atom
counts. It is found by dividing every count by the greatest common
divisor of the counts, which leaves the ratio in its lowest terms.
-/

/-- The simplest whole-number ratio of two atom counts: both counts
divided by their greatest common divisor. -/
def empiricalPair (a b : Nat) : Nat × Nat :=
  (a / Nat.gcd a b, b / Nat.gcd a b)

/-- The simplest whole-number ratio of three atom counts: all three
counts divided by the greatest common divisor of all three. -/
def empiricalTriple (a b c : Nat) : Nat × Nat × Nat :=
  let g := Nat.gcd (Nat.gcd a b) c
  (a / g, b / g, c / g)

/-- Equal shares reduce to one to one, as in hydrogen peroxide's
empirical formula HO from H₂O₂ counts 2 and 2. -/
theorem empiricalPair_two_two : empiricalPair 2 2 = (1, 1) := rfl

/-- Counts 4 and 2 reduce to 2 and 1. -/
theorem empiricalPair_four_two : empiricalPair 4 2 = (2, 1) := rfl

/-- Counts 6 and 9 reduce to 2 and 3. -/
theorem empiricalPair_six_nine : empiricalPair 6 9 = (2, 3) := rfl

/-- Glucose has molecular counts C₆H₁₂O₆, and its empirical formula is
CH₂O: the counts 6, 12, 6 reduce to 1, 2, 1. -/
theorem empiricalTriple_glucose : empiricalTriple 6 12 6 = (1, 2, 1) := rfl

/-- The reduced first count times the greatest common divisor gives
back the first count, so no atoms are lost in the reduction. -/
theorem empiricalPair_fst_mul_gcd (a b : Nat) :
    (empiricalPair a b).1 * Nat.gcd a b = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left a b)

/-- The reduced second count times the greatest common divisor gives
back the second count. -/
theorem empiricalPair_snd_mul_gcd (a b : Nat) :
    (empiricalPair a b).2 * Nat.gcd a b = b :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right a b)

end Chemistry.Core
