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

/-! ## Problem 4: Concentration and dilution

Concentration is amount of solute divided by volume of solution:
`concentration = moles / volume`, in moles per litre when the volume
is in litres. Dilution adds solvent, so the amount of solute stays
fixed while the volume grows: the new concentration is the old
concentration times the old volume, divided by the new volume, which
is the dilution law `C₁V₁ = C₂V₂`.
-/

/-- The concentration of `moles` moles of solute in `volume` litres. -/
def concentration (moles volume : Nat) : Nat :=
  moles / volume

/-- The amount of solute in a solution of the given concentration and
volume: `moles = concentration × volume`. -/
def molesFromConcentration (conc volume : Nat) : Nat :=
  conc * volume

/-- The concentration after diluting a solution of concentration `conc`
from volume `v1` to volume `v2`: the solute amount `conc * v1` spread
over the new volume `v2`. -/
def dilutedConcentration (conc v1 v2 : Nat) : Nat :=
  conc * v1 / v2

theorem concentration_example : concentration 10 2 = 5 := rfl

theorem molesFromConcentration_example :
    molesFromConcentration 3 4 = 12 := rfl

/-- Concentration times volume recovers the amount of solute, when the
volume divides the amount evenly. -/
theorem concentration_mul_volume (moles volume : Nat)
    (h : volume ∣ moles) :
    concentration moles volume * volume = moles :=
  Nat.div_mul_cancel h

/-- The dilution law: the diluted concentration times the new volume
equals the original concentration times the original volume, so the
amount of solute is unchanged by dilution. -/
theorem dilutedConcentration_mul_volume (conc v1 v2 : Nat)
    (h : v2 ∣ conc * v1) :
    dilutedConcentration conc v1 v2 * v2 = conc * v1 :=
  Nat.div_mul_cancel h

theorem dilutedConcentration_example :
    dilutedConcentration 6 2 4 = 3 := rfl

/-- Diluting to a larger volume never raises the concentration. -/
theorem dilutedConcentration_le (conc v1 v2 : Nat) (h : v1 ≤ v2) :
    dilutedConcentration conc v1 v2 ≤ conc := by
  apply Nat.div_le_of_le_mul
  have h1 : conc * v1 ≤ conc * v2 := Nat.mul_le_mul_left conc h
  rwa [Nat.mul_comm conc v2] at h1

/-! ## Problem 5: Balanced equation atom counts

A chemical equation is balanced for an element when the total number
of atoms of that element is the same on both sides. The atom total of
one side, for one element, is the sum over its species of the
coefficient times the atoms of that element in one molecule:
`atoms = Σ coefficient × atoms per molecule`. A side here is a list of
`(coefficient, atoms per molecule)` pairs.
-/

/-- The total atoms of one element on one side of an equation. -/
def atomTotal : List (Nat × Nat) → Nat
  | [] => 0
  | (coeff, atoms) :: rest => coeff * atoms + atomTotal rest

/-- An equation is balanced for an element when both sides hold the
same total number of atoms of that element. -/
def IsBalanced (lhs rhs : List (Nat × Nat)) : Prop :=
  atomTotal lhs = atomTotal rhs

/-- Every equation side is balanced against itself. -/
theorem isBalanced_refl (side : List (Nat × Nat)) :
    IsBalanced side side :=
  rfl

/-- The atom total of a joined side is the sum of the atom totals:
atom counts add when species lists are combined. -/
theorem atomTotal_append (xs ys : List (Nat × Nat)) :
    atomTotal (xs ++ ys) = atomTotal xs + atomTotal ys := by
  induction xs with
  | nil => simp [atomTotal]
  | cons p rest ih =>
    obtain ⟨coeff, atoms⟩ := p
    simp [atomTotal, ih, Nat.add_assoc]

/-- Scaling every coefficient of a balanced equation by the same
factor keeps it balanced. -/
theorem isBalanced_scale (lhs rhs : List (Nat × Nat)) (k : Nat)
    (h : IsBalanced lhs rhs) :
    IsBalanced (lhs.map fun p => (k * p.1, p.2))
      (rhs.map fun p => (k * p.1, p.2)) := by
  have scale : ∀ side : List (Nat × Nat),
      atomTotal (side.map fun p => (k * p.1, p.2)) =
        k * atomTotal side := by
    intro side
    induction side with
    | nil => simp [atomTotal]
    | cons p rest ih =>
      obtain ⟨coeff, atoms⟩ := p
      simp [atomTotal, ih, Nat.left_distrib, Nat.mul_assoc,
        Nat.add_comm (k * (coeff * atoms))]
  unfold IsBalanced at h ⊢
  rw [scale, scale, h]

/-- Hydrogen in 2H₂ + O₂ → 2H₂O: the left side holds two molecules of
two hydrogen atoms and one molecule of none, the right side holds two
molecules of two hydrogen atoms, so both sides hold 4 hydrogen atoms. -/
theorem balanced_hydrogen_combustion_hydrogen :
    IsBalanced [(2, 2), (1, 0)] [(2, 2)] := rfl

/-- Oxygen in 2H₂ + O₂ → 2H₂O: the left side holds one molecule of two
oxygen atoms, the right side holds two molecules of one oxygen atom,
so both sides hold 2 oxygen atoms. -/
theorem balanced_hydrogen_combustion_oxygen :
    IsBalanced [(2, 0), (1, 2)] [(2, 1)] := rfl

/-- Carbon in CH₄ + 2O₂ → CO₂ + 2H₂O: both sides hold 1 carbon atom. -/
theorem balanced_methane_combustion_carbon :
    IsBalanced [(1, 1), (2, 0)] [(1, 1), (2, 0)] := rfl

/-- Hydrogen in CH₄ + 2O₂ → CO₂ + 2H₂O: both sides hold 4 hydrogen
atoms. -/
theorem balanced_methane_combustion_hydrogen :
    IsBalanced [(1, 4), (2, 0)] [(1, 0), (2, 2)] := rfl

/-! ## Problem 6: Limiting reagent amount

In a reaction the reagent that runs out first limits how far the
reaction can go. The extent of reaction allowed by one reagent is its
amount divided by its stoichiometric coefficient. The reaction extent
is the smaller of the two extents, and the amount of product formed is
the extent times the product coefficient.
-/

/-- The extent of reaction allowed by two reagents: the smaller of
each amount divided by its stoichiometric coefficient. -/
def reactionExtent (amountA coeffA amountB coeffB : Nat) : Nat :=
  min (amountA / coeffA) (amountB / coeffB)

/-- The amount of product formed: the reaction extent times the
product stoichiometric coefficient. -/
def productAmount (amountA coeffA amountB coeffB coeffProduct : Nat) :
    Nat :=
  reactionExtent amountA coeffA amountB coeffB * coeffProduct

theorem reactionExtent_example :
    reactionExtent 10 2 9 3 = 3 := rfl

theorem productAmount_example :
    productAmount 10 2 9 3 2 = 6 := rfl

/-- The extent never uses more of the first reagent than is present:
extent times the first coefficient is at most the first amount. -/
theorem reactionExtent_mul_le_first (amountA coeffA amountB coeffB : Nat) :
    reactionExtent amountA coeffA amountB coeffB * coeffA ≤ amountA :=
  Nat.le_trans
    (Nat.mul_le_mul_right coeffA (Nat.min_le_left _ _))
    (Nat.div_mul_le_self amountA coeffA)

/-- The extent never uses more of the second reagent than is present:
extent times the second coefficient is at most the second amount. -/
theorem reactionExtent_mul_le_second (amountA coeffA amountB coeffB : Nat) :
    reactionExtent amountA coeffA amountB coeffB * coeffB ≤ amountB :=
  Nat.le_trans
    (Nat.mul_le_mul_right coeffB (Nat.min_le_right _ _))
    (Nat.div_mul_le_self amountB coeffB)

/-- When the first reagent allows the smaller extent, the extent is
exactly the first amount divided by its coefficient, so the first
reagent is the limiting one. -/
theorem reactionExtent_eq_first (amountA coeffA amountB coeffB : Nat)
    (h : amountA / coeffA ≤ amountB / coeffB) :
    reactionExtent amountA coeffA amountB coeffB = amountA / coeffA :=
  Nat.min_eq_left h

/-! ## Problem 7: Percent yield

The percent yield of a reaction is the actual yield divided by the
theoretical yield, times one hundred:
`percent yield = actual × 100 / theoretical`. A perfect reaction has
percent yield 100, and no reaction beats 100 when the actual yield is
at most the theoretical yield.
-/

/-- The percent yield of an actual yield against a theoretical yield. -/
def percentYield (actual theoretical : Nat) : Nat :=
  actual * 100 / theoretical

theorem percentYield_perfect (theoretical : Nat) (h : 0 < theoretical) :
    percentYield theoretical theoretical = 100 := by
  unfold percentYield
  rw [Nat.mul_comm theoretical 100, Nat.mul_div_cancel _ h]

theorem percentYield_example : percentYield 45 50 = 90 := rfl

theorem percentYield_zero (theoretical : Nat) :
    percentYield 0 theoretical = 0 := by
  simp [percentYield]

/-- The percent yield never exceeds 100 when the actual yield is at
most the theoretical yield. -/
theorem percentYield_le_100 (actual theoretical : Nat)
    (h : actual ≤ theoretical) :
    percentYield actual theoretical ≤ 100 := by
  unfold percentYield
  exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right 100 h)

/-- The percent yield times the theoretical yield never exceeds the
actual yield times one hundred, so the reported yield never overstates
what was made. -/
theorem percentYield_mul_le (actual theoretical : Nat) :
    percentYield actual theoretical * theoretical ≤ actual * 100 :=
  Nat.div_mul_le_self _ _

end Chemistry.Core
