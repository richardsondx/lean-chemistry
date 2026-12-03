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

/-! ## Problem 8: Electron shell capacity

The maximum number of electrons in shell `n` (counting from `n = 1`)
is `2n²`: the first shell holds 2, the second 8, the third 18, and
the fourth 32 electrons.
-/

/-- The maximum number of electrons in shell `n`. -/
def shellCapacity (n : Nat) : Nat :=
  2 * n * n

theorem shellCapacity_one : shellCapacity 1 = 2 := rfl

theorem shellCapacity_two : shellCapacity 2 = 8 := rfl

theorem shellCapacity_three : shellCapacity 3 = 18 := rfl

theorem shellCapacity_four : shellCapacity 4 = 32 := rfl

/-- Every shell from the first onward holds at least two electrons. -/
theorem shellCapacity_pos (n : Nat) (h : 0 < n) : 0 < shellCapacity n := by
  unfold shellCapacity
  exact Nat.mul_pos (Nat.mul_pos (by decide) h) h

/-- Shell capacities grow with the shell number: a higher shell holds
at least as many electrons as a lower one. -/
theorem shellCapacity_mono (a b : Nat) (h : a ≤ b) :
    shellCapacity a ≤ shellCapacity b := by
  unfold shellCapacity
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) h

/-! ## Problem 9: Ion charge from protons and electrons

The charge of an ion, in units of the elementary charge, is the
number of protons minus the number of electrons:
`charge = protons - electrons`. Equal counts give a neutral atom, more
protons give a positive cation, and more electrons give a negative
anion.
-/

/-- The charge of an atom or ion with the given proton and electron
counts, in elementary charge units. -/
def ionCharge (protons electrons : Nat) : Int :=
  (protons : Int) - (electrons : Int)

theorem ionCharge_neutral (n : Nat) : ionCharge n n = 0 := by
  unfold ionCharge
  simp

theorem ionCharge_sodium : ionCharge 11 10 = 1 := rfl

theorem ionCharge_chloride : ionCharge 17 18 = -1 := rfl

theorem ionCharge_oxide : ionCharge 8 10 = -2 := rfl

/-- Adding one electron lowers the charge by exactly one. -/
theorem ionCharge_add_electron (protons electrons : Nat) :
    ionCharge protons (electrons + 1) = ionCharge protons electrons - 1 := by
  unfold ionCharge
  push_cast
  omega

/-- An atom with more protons than electrons is positively charged. -/
theorem ionCharge_pos (protons electrons : Nat) (h : electrons < protons) :
    0 < ionCharge protons electrons := by
  unfold ionCharge
  have h2 : (electrons : Int) < (protons : Int) := by exact_mod_cast h
  omega

/-! ## Problem 10: Isotope mass number

The mass number of an isotope is the total number of nucleons:
`mass number = protons + neutrons`. Isotopes of one element share the
proton count and differ in neutrons, so their mass numbers differ by
exactly their neutron difference.
-/

/-- The mass number of a nucleus with the given proton and neutron
counts. -/
def massNumber (protons neutrons : Nat) : Nat :=
  protons + neutrons

theorem massNumber_carbon12 : massNumber 6 6 = 12 := rfl

theorem massNumber_carbon14 : massNumber 6 8 = 14 := rfl

theorem massNumber_oxygen16 : massNumber 8 8 = 16 := rfl

theorem massNumber_uranium238 : massNumber 92 146 = 238 := rfl

theorem massNumber_comm (protons neutrons : Nat) :
    massNumber protons neutrons = massNumber neutrons protons :=
  Nat.add_comm protons neutrons

/-- The neutron count is the mass number minus the proton count. -/
theorem massNumber_sub_protons (protons neutrons : Nat) :
    massNumber protons neutrons - protons = neutrons :=
  Nat.add_sub_cancel_left protons neutrons

/-- Two isotopes with the same protons: the mass number difference is
the neutron difference, when the second has at least as many neutrons. -/
theorem massNumber_isotope_diff (protons n1 n2 : Nat) (h : n1 ≤ n2) :
    massNumber protons n2 - massNumber protons n1 = n2 - n1 := by
  unfold massNumber
  omega

/-! ## Problem 11: Periodic trend, group valence

For the main groups, the number of valence electrons follows the group
number: groups 1 and 2 have 1 and 2, and groups 13 to 18 have 3 to 8.
An atom tends toward a full outer shell of 8, so the electrons still
needed are `8 - valence`, which is 0 for a noble gas in group 18.
-/

/-- The valence electron count for a main group number. Groups outside
1, 2, and 13 to 18 give 0 here, since this floor states no count for
them. -/
def valenceElectrons : Nat → Nat
  | 1 => 1
  | 2 => 2
  | 13 => 3
  | 14 => 4
  | 15 => 5
  | 16 => 6
  | 17 => 7
  | 18 => 8
  | _ => 0

/-- The electrons still needed to reach a full outer shell of 8. -/
def electronsToOctet (group : Nat) : Nat :=
  8 - valenceElectrons group

theorem valence_group1 : valenceElectrons 1 = 1 := rfl

theorem valence_group2 : valenceElectrons 2 = 2 := rfl

theorem valence_group17 : valenceElectrons 17 = 7 := rfl

theorem valence_group18 : valenceElectrons 18 = 8 := rfl

theorem electronsToOctet_group18 : electronsToOctet 18 = 0 := rfl

theorem electronsToOctet_group1 : electronsToOctet 1 = 7 := rfl

theorem electronsToOctet_group17 : electronsToOctet 17 = 1 := rfl

/-- Valence electrons plus the electrons still needed make a full
outer shell of 8, for every main group with a stated count at most 8. -/
theorem valence_add_toOctet (group : Nat)
    (h : valenceElectrons group ≤ 8) :
    valenceElectrons group + electronsToOctet group = 8 := by
  unfold electronsToOctet
  exact Nat.add_sub_cancel' h

/-! ## Problem 12: Atomic orbital shapes

Orbitals are grouped by the angular momentum number `l`: `l = 0` is
the s shape, `l = 1` is p, `l = 2` is d, and `l = 3` is f. A subshell
of angular momentum `l` holds `2l + 1` orbitals, one for each magnetic
number from `-l` to `l`, and each orbital holds two electrons, so the
subshell capacity is `2 × (2l + 1)`: s holds 2, p holds 6, d holds 10,
and f holds 14 electrons.
-/

/-- The number of orbitals in a subshell of angular momentum `l`. -/
def orbitalCount (l : Nat) : Nat :=
  2 * l + 1

/-- The maximum number of electrons in a subshell of angular momentum
`l`: two electrons in each of its orbitals. -/
def subshellCapacity (l : Nat) : Nat :=
  2 * orbitalCount l

theorem orbitalCount_s : orbitalCount 0 = 1 := rfl

theorem orbitalCount_p : orbitalCount 1 = 3 := rfl

theorem orbitalCount_d : orbitalCount 2 = 5 := rfl

theorem orbitalCount_f : orbitalCount 3 = 7 := rfl

theorem subshellCapacity_s : subshellCapacity 0 = 2 := rfl

theorem subshellCapacity_p : subshellCapacity 1 = 6 := rfl

theorem subshellCapacity_d : subshellCapacity 2 = 10 := rfl

theorem subshellCapacity_f : subshellCapacity 3 = 14 := rfl

/-- Every subshell holds at least one orbital. -/
theorem orbitalCount_pos (l : Nat) : 0 < orbitalCount l := by
  unfold orbitalCount
  omega

/-- The subshell capacity in closed form: `2 × (2l + 1) = 4l + 2`. -/
theorem subshellCapacity_eq (l : Nat) :
    subshellCapacity l = 4 * l + 2 := by
  unfold subshellCapacity orbitalCount
  omega

/-! ## Problem 13: Photoelectron spectrum peaks

A photoelectron spectrum has one peak for each occupied subshell.
The area of a peak is proportional to the number of electrons in that
subshell, so the peak areas, read as electron counts, add up to the
total electron count of the atom. A spectrum here is a list of the
electron counts of the occupied subshells, one entry per peak.
-/

/-- The number of peaks in a photoelectron spectrum: one peak for
each occupied subshell in the list. -/
def pesPeakCount : List Nat → Nat
  | [] => 0
  | _ :: rest => 1 + pesPeakCount rest

/-- The total electron count read from a photoelectron spectrum: the
sum of the peak areas, each stated as an electron count. -/
def pesTotalElectrons : List Nat → Nat
  | [] => 0
  | count :: rest => count + pesTotalElectrons rest

/-- Neon has configuration 1s² 2s² 2p⁶: its spectrum has 3 peaks. -/
theorem pesPeakCount_neon : pesPeakCount [2, 2, 6] = 3 := rfl

/-- The peak areas of neon add up to its 10 electrons. -/
theorem pesTotalElectrons_neon : pesTotalElectrons [2, 2, 6] = 10 := rfl

/-- Carbon has configuration 1s² 2s² 2p²: 3 peaks and 6 electrons. -/
theorem pesTotalElectrons_carbon : pesTotalElectrons [2, 2, 2] = 6 := rfl

/-- Sodium has configuration 1s² 2s² 2p⁶ 3s¹: 4 peaks and
11 electrons. -/
theorem pesPeakCount_sodium : pesPeakCount [2, 2, 6, 1] = 4 := rfl

theorem pesTotalElectrons_sodium :
    pesTotalElectrons [2, 2, 6, 1] = 11 := rfl

/-- Joining two spectra adds their peak counts: peaks add when
subshell lists are combined. -/
theorem pesPeakCount_append (xs ys : List Nat) :
    pesPeakCount (xs ++ ys) = pesPeakCount xs + pesPeakCount ys := by
  induction xs with
  | nil => simp [pesPeakCount]
  | cons c rest ih => simp [pesPeakCount, ih, Nat.add_assoc]

/-- Joining two spectra adds their electron totals. -/
theorem pesTotalElectrons_append (xs ys : List Nat) :
    pesTotalElectrons (xs ++ ys) =
      pesTotalElectrons xs + pesTotalElectrons ys := by
  induction xs with
  | nil => simp [pesTotalElectrons]
  | cons c rest ih => simp [pesTotalElectrons, ih, Nat.add_assoc]

/-! ## Problem 14: Ionisation energy steps

Successive ionisation energies remove electrons one at a time. The
removals of the valence electrons take comparatively little energy,
and the removal after the last valence electron, which takes an
electron from an inner shell, shows the large step up in energy. So
for an atom with `v` valence electrons, removals `1` to `v` are
valence removals and every removal from step `v + 1` on is an inner
removal.
-/

/-- The electrons left after `removed` electrons have been taken from
an atom that started with `total` electrons. -/
def electronsRemaining (total removed : Nat) : Nat :=
  total - removed

/-- The valence electrons left after `removed` removals, while the
removals are still within the valence shell. -/
def valenceRemaining (valence removed : Nat) : Nat :=
  valence - removed

/-- Whether removal number `step` (counting from 1) takes an inner
electron: it does exactly when the step passes the valence count. -/
def isInnerRemoval (valence step : Nat) : Bool :=
  valence < step

/-- The step at which the large ionisation energy jump appears: the
first inner removal, right after the valence count. -/
def ionisationJumpStep (valence : Nat) : Nat :=
  valence + 1

/-- Sodium has one valence electron: its first removal is a valence
removal, not an inner removal. -/
theorem isInnerRemoval_sodium_first : isInnerRemoval 1 1 = false := rfl

/-- Sodium's second removal takes an inner electron, which is its
large ionisation energy step. -/
theorem isInnerRemoval_sodium_second : isInnerRemoval 1 2 = true := rfl

/-- Magnesium has two valence electrons: its first two removals are
valence removals and its third is an inner removal. -/
theorem isInnerRemoval_magnesium_third : isInnerRemoval 2 3 = true := rfl

theorem ionisationJumpStep_sodium : ionisationJumpStep 1 = 2 := rfl

theorem ionisationJumpStep_magnesium : ionisationJumpStep 2 = 3 := rfl

/-- The jump step is always an inner removal: the removal at step
`valence + 1` takes an inner electron, for every valence count. -/
theorem isInnerRemoval_jumpStep (valence : Nat) :
    isInnerRemoval valence (ionisationJumpStep valence) = true := by
  unfold isInnerRemoval ionisationJumpStep
  simp

/-- Once every valence electron is removed, no valence electrons
remain. -/
theorem valenceRemaining_all (valence : Nat) :
    valenceRemaining valence valence = 0 :=
  Nat.sub_self valence

/-- Removing all the electrons leaves none. -/
theorem electronsRemaining_all (total : Nat) :
    electronsRemaining total total = 0 :=
  Nat.sub_self total

/-! ## Problem 16: Lewis structure octet count

In a Lewis structure the electrons around an atom are the shared
electrons of its bond pairs plus the electrons of its lone pairs:
each pair, bonding or lone, places two electrons around the atom.
The atom satisfies the octet rule when that count is 8, as for the
oxygen of water with two bond pairs and two lone pairs, the carbon
of methane with four bond pairs, and the nitrogen of ammonia with
three bond pairs and one lone pair. Hydrogen instead follows the
duet rule: one bond pair gives it two electrons.
-/

/-- The electrons around an atom with the given numbers of bond pairs
and lone pairs: two electrons for each pair of either kind. -/
def lewisElectronsAround (bondPairs lonePairs : Nat) : Nat :=
  2 * bondPairs + 2 * lonePairs

/-- An atom satisfies the octet rule when eight electrons sit around
it in its Lewis structure. -/
def HasOctet (bondPairs lonePairs : Nat) : Prop :=
  lewisElectronsAround bondPairs lonePairs = 8

/-- The electrons around a hydrogen atom: two for each of its bond
pairs, with the duet count of 2 reached at one bond pair. -/
def hydrogenElectronsAround (bondPairs : Nat) : Nat :=
  2 * bondPairs

/-- The oxygen of water, with two bond pairs and two lone pairs, has
a full octet. -/
theorem hasOctet_water_oxygen : HasOctet 2 2 := rfl

/-- The carbon of methane, with four bond pairs and no lone pairs,
has a full octet. -/
theorem hasOctet_methane_carbon : HasOctet 4 0 := rfl

/-- The nitrogen of ammonia, with three bond pairs and one lone pair,
has a full octet. -/
theorem hasOctet_ammonia_nitrogen : HasOctet 3 1 := rfl

/-- A hydrogen atom with one bond pair holds its duet of two
electrons. -/
theorem hydrogenElectronsAround_one : hydrogenElectronsAround 1 = 2 := rfl

/-- Bond pairs and lone pairs count the same toward the electrons
around an atom: swapping the two counts leaves the total unchanged. -/
theorem lewisElectronsAround_comm (bondPairs lonePairs : Nat) :
    lewisElectronsAround bondPairs lonePairs =
      lewisElectronsAround lonePairs bondPairs := by
  unfold lewisElectronsAround
  rw [Nat.add_comm]

/-- Any atom whose bond pairs and lone pairs add up to four pairs has
a full octet. -/
theorem hasOctet_of_pairs_four (bondPairs lonePairs : Nat)
    (h : bondPairs + lonePairs = 4) :
    HasOctet bondPairs lonePairs := by
  unfold HasOctet lewisElectronsAround
  omega

/-- The electrons around an atom with no pairs at all is zero, so an
unbonded atom with no lone pairs falls short of the octet. -/
theorem lewisElectronsAround_zero : lewisElectronsAround 0 0 = 0 := rfl

/-! ## Problem 17: VSEPR shape from electron domains

In VSEPR theory the shape of a molecule is set by its electron
domains: the bond pairs and lone pairs around the central atom repel
each other and spread out. Two domains give a linear shape, three
domains with no lone pair give a trigonal planar shape, and four
domains with no lone pair give a tetrahedral shape. A lone pair
squeezes the bonded atoms closer: four domains with one lone pair
give a trigonal pyramidal shape, as in ammonia, and four domains
with two lone pairs give a bent shape, as in water.
-/

/-- The electron domains around a central atom: its bond pairs plus
its lone pairs. -/
def electronDomains (bondPairs lonePairs : Nat) : Nat :=
  bondPairs + lonePairs

/-- The molecular shapes named by VSEPR theory for the common domain
counts, plus a fallback for counts this floor does not name. -/
inductive VseprShape where
  | linear | trigonalPlanar | bent | tetrahedral | trigonalPyramidal
  | trigonalBipyramidal | seesaw | octahedral | otherShape
  deriving DecidableEq, Repr

/-- The VSEPR shape for the given numbers of bond pairs and lone
pairs around the central atom. -/
def vseprShape : Nat → Nat → VseprShape
  | 2, 0 => .linear
  | 3, 0 => .trigonalPlanar
  | 2, 1 => .bent
  | 4, 0 => .tetrahedral
  | 3, 1 => .trigonalPyramidal
  | 2, 2 => .bent
  | 5, 0 => .trigonalBipyramidal
  | 4, 1 => .seesaw
  | 6, 0 => .octahedral
  | _, _ => .otherShape

/-- The ideal bond angle in whole degrees for each named shape: the
textbook values 180 for linear, 120 for trigonal planar, about 109
for tetrahedral, about 107 for trigonal pyramidal, about 104 for
bent, and 90 for octahedral. Shapes with more than one angle, and
the fallback, state 0 here. -/
def idealBondAngle : VseprShape → Nat
  | .linear => 180
  | .trigonalPlanar => 120
  | .bent => 104
  | .tetrahedral => 109
  | .trigonalPyramidal => 107
  | .trigonalBipyramidal => 0
  | .seesaw => 0
  | .octahedral => 90
  | .otherShape => 0

/-- Carbon dioxide has two bond pairs and no lone pairs on carbon:
two domains, a linear shape, and a bond angle of 180 degrees. -/
theorem vseprShape_carbonDioxide : vseprShape 2 0 = .linear := rfl

theorem idealBondAngle_carbonDioxide :
    idealBondAngle (vseprShape 2 0) = 180 := rfl

/-- Boron trifluoride has three bond pairs and no lone pairs on
boron: a trigonal planar shape. -/
theorem vseprShape_boronTrifluoride :
    vseprShape 3 0 = .trigonalPlanar := rfl

/-- Methane has four bond pairs and no lone pairs on carbon: a
tetrahedral shape with ideal angle about 109 degrees. -/
theorem vseprShape_methane : vseprShape 4 0 = .tetrahedral := rfl

theorem idealBondAngle_methane :
    idealBondAngle (vseprShape 4 0) = 109 := rfl

/-- Ammonia has three bond pairs and one lone pair on nitrogen: a
trigonal pyramidal shape. -/
theorem vseprShape_ammonia : vseprShape 3 1 = .trigonalPyramidal := rfl

/-- Water has two bond pairs and two lone pairs on oxygen: a bent
shape. -/
theorem vseprShape_water : vseprShape 2 2 = .bent := rfl

/-- Sulfur hexafluoride has six bond pairs and no lone pairs on
sulfur: an octahedral shape. -/
theorem vseprShape_sulfurHexafluoride : vseprShape 6 0 = .octahedral := rfl

/-- Bond pairs and lone pairs count the same toward the domain
total: swapping the two counts leaves the total unchanged. -/
theorem electronDomains_comm (bondPairs lonePairs : Nat) :
    electronDomains bondPairs lonePairs =
      electronDomains lonePairs bondPairs :=
  Nat.add_comm bondPairs lonePairs

/-- A central atom with no lone pairs has exactly as many domains as
bond pairs. -/
theorem electronDomains_no_lone (bondPairs : Nat) :
    electronDomains bondPairs 0 = bondPairs :=
  Nat.add_zero bondPairs

/-! ## Problem 18: Bond polarity from electronegativity

A bond between two atoms is polar when the atoms pull the shared
electrons unequally. The pull is measured by electronegativity, and
the rule reads the difference of the two values: a difference under
0.5 is a nonpolar covalent bond, a difference from 0.5 up to 1.7 is
a polar covalent bond, and a larger difference is an ionic bond.
Electronegativities here are whole numbers: the Pauling value times
100, so hydrogen is 220, carbon 255, oxygen 344, fluorine 398,
chlorine 316, and sodium 93.
-/

/-- The electronegativity difference of two atoms, from their
electronegativities times 100: the larger value minus the smaller. -/
def electronegativityDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- The three bond kinds the electronegativity difference rule
names. -/
inductive BondPolarity where
  | nonpolarCovalent | polarCovalent | ionic
  deriving DecidableEq, Repr

/-- The bond polarity for two atoms of the given electronegativities
times 100: difference under 50 is nonpolar covalent, under 170 is
polar covalent, and 170 or more is ionic. -/
def bondPolarity (a b : Nat) : BondPolarity :=
  if electronegativityDiff a b < 50 then .nonpolarCovalent
  else if electronegativityDiff a b < 170 then .polarCovalent
  else .ionic

/-- The electronegativity difference does not depend on the order of
the two atoms. -/
theorem electronegativityDiff_comm (a b : Nat) :
    electronegativityDiff a b = electronegativityDiff b a := by
  unfold electronegativityDiff
  by_cases h : a ≤ b <;> by_cases h2 : b ≤ a
  · have hab : a = b := Nat.le_antisymm h h2
    subst hab
    rw [ite_eq_left (Nat.le_refl _)]
  · rw [ite_eq_left h, ite_eq_right h2]
  · rw [ite_eq_right h, ite_eq_left h2]
  · exact absurd (Nat.le_of_not_ge h2) h

/-- An atom against itself has electronegativity difference zero. -/
theorem electronegativityDiff_self (a : Nat) :
    electronegativityDiff a a = 0 := by
  simp [electronegativityDiff]

/-- A bond between two atoms of the same element is nonpolar
covalent, since the difference is zero. -/
theorem bondPolarity_same (a : Nat) :
    bondPolarity a a = .nonpolarCovalent := by
  unfold bondPolarity
  rw [electronegativityDiff_self]
  rfl

/-- The hydrogen molecule bond, hydrogen 220 against hydrogen 220,
is nonpolar covalent. -/
theorem bondPolarity_hydrogen : bondPolarity 220 220 = .nonpolarCovalent :=
  bondPolarity_same 220

/-- A carbon to hydrogen bond, carbon 255 against hydrogen 220, has
difference 35 and is nonpolar covalent. -/
theorem bondPolarity_carbon_hydrogen :
    bondPolarity 255 220 = .nonpolarCovalent := rfl

/-- An oxygen to hydrogen bond, oxygen 344 against hydrogen 220, has
difference 124 and is polar covalent. -/
theorem bondPolarity_oxygen_hydrogen :
    bondPolarity 344 220 = .polarCovalent := rfl

/-- A sodium to chlorine bond, sodium 93 against chlorine 316, has
difference 223 and is ionic. -/
theorem bondPolarity_sodium_chlorine :
    bondPolarity 93 316 = .ionic := rfl

/-- The electronegativity difference never exceeds the sum of the
two electronegativities. -/
theorem electronegativityDiff_le_add (a b : Nat) :
    electronegativityDiff a b ≤ a + b := by
  unfold electronegativityDiff
  by_cases h : a ≤ b
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

/-! ## Problem 19: Resonance forms count

Some molecules cannot be drawn with a single Lewis structure: the
same arrangement of atoms has several equivalent structures, called
resonance forms, which differ only in where a double bond or a lone
pair sits. The count is the number of equivalent placements. The
carbonate ion has three equivalent oxygens for its one double bond,
so it has 3 forms; the nitrate ion likewise has 3; ozone has two
equivalent ends for its double bond, so 2 forms; and benzene has
the 2 alternating double bond patterns of its ring.
-/

/-- The number of resonance forms in a list of forms, one entry per
form, where each entry names the position of the double bond in
that form. -/
def resonanceCount : List Nat → Nat
  | [] => 0
  | _ :: rest => 1 + resonanceCount rest

/-- The resonance forms of the carbonate ion: the double bond can
sit on any of its three oxygens, positions 0, 1, and 2. -/
def carbonateForms : List Nat := [0, 1, 2]

/-- The resonance forms of the nitrate ion: the double bond can sit
on any of its three oxygens. -/
def nitrateForms : List Nat := [0, 1, 2]

/-- The resonance forms of ozone: the double bond can sit at either
end of the molecule. -/
def ozoneForms : List Nat := [0, 1]

/-- The two alternating double bond patterns of benzene. -/
def benzeneForms : List Nat := [0, 1]

theorem resonanceCount_carbonate : resonanceCount carbonateForms = 3 := rfl

theorem resonanceCount_nitrate : resonanceCount nitrateForms = 3 := rfl

theorem resonanceCount_ozone : resonanceCount ozoneForms = 2 := rfl

theorem resonanceCount_benzene : resonanceCount benzeneForms = 2 := rfl

/-- Joining two lists of resonance forms adds their counts: forms
add when lists of placements are combined. -/
theorem resonanceCount_append (xs ys : List Nat) :
    resonanceCount (xs ++ ys) = resonanceCount xs + resonanceCount ys := by
  induction xs with
  | nil => simp [resonanceCount]
  | cons c rest ih => simp [resonanceCount, ih, Nat.add_assoc]

/-- A molecule with at least one listed form has a positive
resonance form count. -/
theorem resonanceCount_pos (x : Nat) (rest : List Nat) :
    0 < resonanceCount (x :: rest) := by
  have h : resonanceCount (x :: rest) = 1 + resonanceCount rest := rfl
  omega

/-! ## Problem 20: Hybrid orbital count

When an atom bonds, its s and p orbitals can mix into hybrid
orbitals, one hybrid for each electron domain of the atom. Two
domains use one s and one p orbital, named sp, giving 2 hybrids;
three domains use one s and two p orbitals, named sp2, giving 3
hybrids; and four domains use one s and three p orbitals, named
sp3, giving 4 hybrids. So the hybrid orbital count always equals
the electron domain count.
-/

/-- The hybridisation names for the common domain counts, plus a
fallback for counts this floor does not name. -/
inductive Hybridisation where
  | sp | sp2 | sp3 | sp3d | sp3d2 | otherHybridisation
  deriving DecidableEq, Repr

/-- The hybridisation for the given electron domain count. -/
def hybridisation : Nat → Hybridisation
  | 2 => .sp
  | 3 => .sp2
  | 4 => .sp3
  | 5 => .sp3d
  | 6 => .sp3d2
  | _ => .otherHybridisation

/-- The p orbitals used by an atom with the given domain count: one
s orbital is always used, and every remaining domain takes one p
orbital, so the p count is the domain count minus one. -/
def pOrbitalsUsed (domains : Nat) : Nat :=
  domains - 1

/-- The hybrid orbitals formed by an atom with the given domain
count: the one s orbital plus the p orbitals it uses. -/
def hybridOrbitalCount (domains : Nat) : Nat :=
  1 + pOrbitalsUsed domains

/-- The carbon of ethyne has two domains: sp hybridisation and 2
hybrid orbitals. -/
theorem hybridisation_ethyne : hybridisation 2 = .sp := rfl

theorem hybridOrbitalCount_ethyne : hybridOrbitalCount 2 = 2 := rfl

/-- The carbon of ethene has three domains: sp2 hybridisation and 3
hybrid orbitals. -/
theorem hybridisation_ethene : hybridisation 3 = .sp2 := rfl

theorem hybridOrbitalCount_ethene : hybridOrbitalCount 3 = 3 := rfl

/-- The carbon of methane has four domains: sp3 hybridisation and 4
hybrid orbitals. -/
theorem hybridisation_methane : hybridisation 4 = .sp3 := rfl

theorem hybridOrbitalCount_methane : hybridOrbitalCount 4 = 4 := rfl

/-- The hybrid orbital count equals the electron domain count, for
every atom with at least one domain: one hybrid orbital is formed
for each domain. -/
theorem hybridOrbitalCount_eq_domains (domains : Nat)
    (h : 1 ≤ domains) :
    hybridOrbitalCount domains = domains := by
  unfold hybridOrbitalCount pOrbitalsUsed
  exact Nat.add_sub_cancel' h

/-- An sp3 atom uses all three of its p orbitals, so none of its p
orbitals is left unhybridised. -/
theorem pOrbitalsUsed_sp3 : pOrbitalsUsed 4 = 3 := rfl

/-- The p orbitals used never exceed the domain count. -/
theorem pOrbitalsUsed_le (domains : Nat) :
    pOrbitalsUsed domains ≤ domains :=
  Nat.sub_le domains 1

/-! ## Problem 21: Born-Haber lattice energy cycle

The Born-Haber cycle builds an ionic compound from its elements in
steps: sublimation of the metal, dissociation of the nonmetal,
ionisation of the metal, and electron attachment to the nonmetal.
Those steps plus the lattice formation energy, the energy released
when the gas ions form the solid, add up to the enthalpy of
formation of the compound. So the lattice formation energy is the
formation enthalpy minus the sum of the other steps:
`lattice = formation - (sublimation + dissociation + ionisation +
electron affinity)`. All energies here are in kilojoules per mole,
and electron affinities are stated with their sign, so an exothermic
attachment is negative.
-/

/-- The lattice formation energy from a Born-Haber cycle: the
formation enthalpy minus the sum of the sublimation, dissociation,
ionisation, and electron affinity steps, all in kilojoules per mole. -/
def latticeFormationEnergy (formation sublimation dissociation
    ionisation electronAffinity : Int) : Int :=
  formation - (sublimation + dissociation + ionisation + electronAffinity)

/-- The sum of the non-lattice steps of a Born-Haber cycle. -/
def bornHaberStepTotal (sublimation dissociation ionisation
    electronAffinity : Int) : Int :=
  sublimation + dissociation + ionisation + electronAffinity

/-- Sodium chloride: formation -411, sublimation 107, dissociation
122 (half the chlorine bond energy), ionisation 496, and electron
affinity -349 give a lattice formation energy of -787 kilojoules
per mole. -/
theorem latticeFormationEnergy_sodiumChloride :
    latticeFormationEnergy (-411) 107 122 496 (-349) = -787 := rfl

/-- Potassium chloride: formation -436, sublimation 89, dissociation
122, ionisation 419, and electron affinity -349 give a lattice
formation energy of -717 kilojoules per mole. -/
theorem latticeFormationEnergy_potassiumChloride :
    latticeFormationEnergy (-436) 89 122 419 (-349) = -717 := rfl

/-- The cycle closes: the lattice formation energy plus the other
steps gives back the formation enthalpy, for any step values. -/
theorem latticeFormation_add_steps (formation sublimation dissociation
    ionisation electronAffinity : Int) :
    latticeFormationEnergy formation sublimation dissociation ionisation
        electronAffinity +
      bornHaberStepTotal sublimation dissociation ionisation
        electronAffinity = formation := by
  unfold latticeFormationEnergy bornHaberStepTotal
  omega

/-- A more exothermic formation enthalpy, with the other steps
fixed, gives a more exothermic lattice formation energy: raising
the formation enthalpy by any amount raises the lattice energy by
the same amount. -/
theorem latticeFormationEnergy_add_formation (formation sublimation
    dissociation ionisation electronAffinity extra : Int) :
    latticeFormationEnergy (formation + extra) sublimation dissociation
        ionisation electronAffinity =
      latticeFormationEnergy formation sublimation dissociation ionisation
        electronAffinity + extra := by
  unfold latticeFormationEnergy
  omega

/-- The lattice formation energy of sodium chloride is negative, so
forming the solid from its gas ions releases energy. -/
theorem latticeFormationEnergy_sodiumChloride_neg :
    latticeFormationEnergy (-411) 107 122 496 (-349) < 0 := by decide

/-! ## Problem 23: Enthalpy of reaction, Hess law

Hess's law says the enthalpy change of a reaction is the same
whatever route is taken, so the enthalpy changes of steps that add
up to a reaction add up to the reaction enthalpy. The reaction
enthalpy is also the formation enthalpies of the products minus
the formation enthalpies of the reactants:
`ΔH = Σ formation (products) - Σ formation (reactants)`. All
enthalpies here are in kilojoules per mole.
-/

/-- The total enthalpy change of a list of reaction steps: the sum
of the step enthalpy changes, in kilojoules per mole. -/
def hessStepTotal : List Int → Int
  | [] => 0
  | step :: rest => step + hessStepTotal rest

/-- The enthalpy of reaction from formation enthalpies: the total
for the products minus the total for the reactants. -/
def reactionEnthalpy (products reactants : Int) : Int :=
  products - reactants

/-- Steps of -300 and 120 and -45 add to a total of -225. -/
theorem hessStepTotal_example :
    hessStepTotal [-300, 120, -45] = -225 := rfl

/-- Methane combustion: the products carbon dioxide at -394 and two
waters at -286 each total -966, and the reactants methane at -75
and oxygen at 0 total -75, so the reaction enthalpy is -891
kilojoules per mole. -/
theorem reactionEnthalpy_methaneCombustion :
    reactionEnthalpy (-966) (-75) = -891 := rfl

/-- A reaction with equal product and reactant formation totals has
reaction enthalpy zero. -/
theorem reactionEnthalpy_self (total : Int) :
    reactionEnthalpy total total = 0 := by
  unfold reactionEnthalpy
  simp

/-- Joining two lists of steps adds their totals: enthalpy changes
add when step lists are combined, which is Hess's law for routes. -/
theorem hessStepTotal_append (xs ys : List Int) :
    hessStepTotal (xs ++ ys) = hessStepTotal xs + hessStepTotal ys := by
  induction xs with
  | nil => simp [hessStepTotal]
  | cons step rest ih => simp [hessStepTotal, ih]; omega

/-- The enthalpy of reaction stated as a Hess route: forming the
products from the elements and then unforming the reactants is a
route whose total is the reaction enthalpy. -/
theorem reactionEnthalpy_eq_hessRoute (products reactants : Int) :
    hessStepTotal [products, -reactants] =
      reactionEnthalpy products reactants := by
  simp only [hessStepTotal, reactionEnthalpy, Int.add_zero, Int.sub_eq_add_neg]

/-- An exothermic reaction has negative reaction enthalpy exactly
when the product formation total is below the reactant total. -/
theorem reactionEnthalpy_neg_of_lt (products reactants : Int)
    (h : products < reactants) :
    reactionEnthalpy products reactants < 0 := by
  unfold reactionEnthalpy
  omega

/-! ## Problem 24: Entropy change sign rules

The entropy change of a reaction is the entropy of the products
minus the entropy of the reactants: `ΔS = S (products) - S
(reactants)`. Its sign follows the disorder change: it is positive
when the products hold more entropy, as when the number of gas
moles grows, negative when they hold less, as when gas moles
shrink, and zero when the two sides match. Entropies here are in
joules per mole per kelvin.
-/

/-- The three signs an entropy change can have. -/
inductive EntropyChangeSign where
  | increase | decrease | noChange
  deriving DecidableEq, Repr

/-- The entropy change of a reaction: product entropy minus
reactant entropy. -/
def entropyChange (products reactants : Int) : Int :=
  products - reactants

/-- The sign of an entropy change, read from the product and
reactant entropies. -/
def entropyChangeSign (products reactants : Int) : EntropyChangeSign :=
  if reactants < products then .increase
  else if products < reactants then .decrease
  else .noChange

/-- The sign predicted by the gas mole counts alone: more gas moles
in the products means an entropy increase, fewer means a decrease,
and the same number means no change by this rule. -/
def gasMoleEntropySign (productGasMoles reactantGasMoles : Nat) :
    EntropyChangeSign :=
  if reactantGasMoles < productGasMoles then .increase
  else if productGasMoles < reactantGasMoles then .decrease
  else .noChange

/-- Products at 400 against reactants at 250 give an entropy change
of 150. -/
theorem entropyChange_example : entropyChange 400 250 = 150 := rfl

theorem entropyChangeSign_increase_example :
    entropyChangeSign 400 250 = .increase := by decide

theorem entropyChangeSign_decrease_example :
    entropyChangeSign 250 400 = .decrease := by decide

theorem entropyChangeSign_noChange_example :
    entropyChangeSign 300 300 = .noChange := by decide

/-- Ammonia synthesis turns four gas moles into two, so the gas
mole rule predicts an entropy decrease. -/
theorem gasMoleEntropySign_ammoniaSynthesis :
    gasMoleEntropySign 2 4 = .decrease := by decide

/-- A decomposition turning one gas mole into two predicts an
entropy increase. -/
theorem gasMoleEntropySign_decomposition :
    gasMoleEntropySign 2 1 = .increase := by decide

/-- When the products hold more entropy, the entropy change is
positive. -/
theorem entropyChange_pos_of_lt (products reactants : Int)
    (h : reactants < products) : 0 < entropyChange products reactants := by
  unfold entropyChange
  omega

/-- When the products hold less entropy, the entropy change is
negative. -/
theorem entropyChange_neg_of_lt (products reactants : Int)
    (h : products < reactants) : entropyChange products reactants < 0 := by
  unfold entropyChange
  omega

/-- Equal entropies on the two sides give an entropy change of
zero and the no change sign. -/
theorem entropyChangeSign_eq (total : Int) :
    entropyChangeSign total total = .noChange := by
  unfold entropyChangeSign
  simp

/-! ## Problem 25: Gibbs energy and spontaneity

The Gibbs energy change of a reaction at a fixed temperature is
`ΔG = ΔH - T ΔS`, from the enthalpy change, the temperature, and
the entropy change. A negative Gibbs energy means the reaction is
spontaneous at that temperature, zero means it sits at equilibrium,
and a positive value means it is not spontaneous. Enthalpy here is
in kilojoules per mole, and the entropy change is stated in units
chosen so that temperature times entropy is also in kilojoules
per mole.
-/

/-- The three spontaneity outcomes the Gibbs energy sign names. -/
inductive Spontaneity where
  | spontaneous | nonspontaneous | equilibrium
  deriving DecidableEq, Repr

/-- The Gibbs energy change: enthalpy change minus temperature
times entropy change. -/
def gibbsEnergy (enthalpy temperature entropy : Int) : Int :=
  enthalpy - temperature * entropy

/-- A reaction is spontaneous when its Gibbs energy change is
negative. -/
def IsSpontaneous (enthalpy temperature entropy : Int) : Prop :=
  gibbsEnergy enthalpy temperature entropy < 0

/-- The spontaneity outcome read from the enthalpy change, the
temperature, and the entropy change. -/
def spontaneity (enthalpy temperature entropy : Int) : Spontaneity :=
  if gibbsEnergy enthalpy temperature entropy < 0 then .spontaneous
  else if gibbsEnergy enthalpy temperature entropy = 0 then .equilibrium
  else .nonspontaneous

/-- An exothermic reaction with an entropy increase, enthalpy -100,
temperature 10, and entropy 2, has Gibbs energy -120. -/
theorem gibbsEnergy_example : gibbsEnergy (-100) 10 2 = -120 := rfl

theorem spontaneity_spontaneous_example :
    spontaneity (-100) 10 2 = .spontaneous := by decide

/-- An endothermic reaction with the same entropy term, enthalpy
100, temperature 10, and entropy 2, has Gibbs energy 80 and is not
spontaneous. -/
theorem gibbsEnergy_nonspontaneous_example :
    gibbsEnergy 100 10 2 = 80 := rfl

theorem spontaneity_nonspontaneous_example :
    spontaneity 100 10 2 = .nonspontaneous := by decide

/-- When the enthalpy change equals temperature times entropy
change, the Gibbs energy is zero and the reaction is at
equilibrium. -/
theorem gibbsEnergy_eq_zero_of_eq (enthalpy temperature entropy : Int)
    (h : enthalpy = temperature * entropy) :
    gibbsEnergy enthalpy temperature entropy = 0 := by
  unfold gibbsEnergy
  omega

theorem spontaneity_equilibrium_example :
    spontaneity 20 10 2 = .equilibrium := by decide

/-- A negative enthalpy change with a positive temperature and a
positive entropy change is always spontaneous: both terms of the
Gibbs energy push it below zero. -/
theorem isSpontaneous_of_neg_pos (enthalpy temperature entropy : Int)
    (hH : enthalpy < 0) (hT : 0 < temperature) (hS : 0 < entropy) :
    IsSpontaneous enthalpy temperature entropy := by
  unfold IsSpontaneous gibbsEnergy
  have hprod : 0 < temperature * entropy := Int.mul_pos hT hS
  omega

/-- Raising the temperature of a reaction with a positive entropy
change never raises its Gibbs energy. -/
theorem gibbsEnergy_le_of_temp_le (enthalpy t1 t2 entropy : Int)
    (hT : t1 ≤ t2) (hS : 0 ≤ entropy) :
    gibbsEnergy enthalpy t2 entropy ≤ gibbsEnergy enthalpy t1 entropy := by
  unfold gibbsEnergy
  have hmul : t1 * entropy ≤ t2 * entropy :=
    Int.mul_le_mul_of_nonneg_right hT hS
  omega

/-! ## Problem 26: Equilibrium constant from Gibbs energy

The standard Gibbs energy change of a reaction and its equilibrium
constant are linked by `ΔG° = -RT ln K`, where `R` is the gas
constant, `T` the temperature, and `ln K` the natural logarithm of
the equilibrium constant. So a negative standard Gibbs energy means
`ln K` is positive and `K` is above 1, so the products are favoured
at equilibrium; a zero standard Gibbs energy means `K = 1`; and a
positive one means `K` is below 1, so the reactants are favoured.
Here `RT` and `ln K` are stated in units chosen so that their
product is in the same energy units as the Gibbs energy.
-/

/-- The three equilibrium outcomes the sign of the standard Gibbs
energy names. -/
inductive EquilibriumFavour where
  | productsFavoured | balanced | reactantsFavoured
  deriving DecidableEq, Repr

/-- The equilibrium relation between the standard Gibbs energy
change, the product `RT` of the gas constant and the temperature,
and `ln K`, the natural logarithm of the equilibrium constant:
`ΔG° = -RT ln K`. -/
def EquilibriumRelation (standardGibbs gasConstantTimesTemp
    lnEquilibriumConstant : Int) : Prop :=
  standardGibbs = - gasConstantTimesTemp * lnEquilibriumConstant

/-- The equilibrium outcome read from the standard Gibbs energy
change: negative favours the products, zero is balanced, and
positive favours the reactants. -/
def equilibriumFavour (standardGibbs : Int) : EquilibriumFavour :=
  if standardGibbs < 0 then .productsFavoured
  else if standardGibbs = 0 then .balanced
  else .reactantsFavoured

/-- A standard Gibbs energy of -20 with `RT` of 10 and `ln K` of 2
satisfies the equilibrium relation: `-10 × 2 = -20`. -/
theorem equilibriumRelation_example :
    EquilibriumRelation (-20) 10 2 := rfl

/-- When `RT` and `ln K` are both positive, the standard Gibbs
energy is negative, so the equilibrium constant is above 1. -/
theorem standardGibbs_neg_of_lnK_pos (standardGibbs
    gasConstantTimesTemp lnEquilibriumConstant : Int)
    (h : EquilibriumRelation standardGibbs gasConstantTimesTemp
      lnEquilibriumConstant)
    (hRT : 0 < gasConstantTimesTemp)
    (hK : 0 < lnEquilibriumConstant) : standardGibbs < 0 := by
  unfold EquilibriumRelation at h
  have hprod : 0 < gasConstantTimesTemp * lnEquilibriumConstant :=
    Int.mul_pos hRT hK
  have hneg : - gasConstantTimesTemp * lnEquilibriumConstant =
      - (gasConstantTimesTemp * lnEquilibriumConstant) :=
    Int.neg_mul _ _
  omega

/-- When `ln K` is zero, so the equilibrium constant is 1, the
standard Gibbs energy is zero whatever `RT` is. -/
theorem equilibriumRelation_zero_of_lnK_zero (gasConstantTimesTemp :
    Int) :
    EquilibriumRelation 0 gasConstantTimesTemp 0 := by
  unfold EquilibriumRelation
  simp

theorem equilibriumFavour_products_example :
    equilibriumFavour (-20) = .productsFavoured := by decide

theorem equilibriumFavour_balanced_example :
    equilibriumFavour 0 = .balanced := by decide

theorem equilibriumFavour_reactants_example :
    equilibriumFavour 15 = .reactantsFavoured := by decide

/-- A negative standard Gibbs energy favours the products at
equilibrium. -/
theorem equilibriumFavour_products_of_neg (standardGibbs : Int)
    (h : standardGibbs < 0) :
    equilibriumFavour standardGibbs = .productsFavoured := by
  unfold equilibriumFavour
  rw [ite_eq_left h]

/-- A positive standard Gibbs energy favours the reactants at
equilibrium. -/
theorem equilibriumFavour_reactants_of_pos (standardGibbs : Int)
    (h : 0 < standardGibbs) :
    equilibriumFavour standardGibbs = .reactantsFavoured := by
  unfold equilibriumFavour
  have h1 : ¬ standardGibbs < 0 := by omega
  have h2 : ¬ standardGibbs = 0 := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

/-! ## Problem 27: Le Chatelier shift

Le Chatelier's principle says a reaction at equilibrium shifts to
partly undo a disturbance. Adding a reactant shifts the reaction
forward, toward the products, and adding a product shifts it in
reverse; removing a reactant shifts it in reverse and removing a
product shifts it forward. Raising the pressure shifts the reaction
toward the side with fewer gas moles, and lowering the pressure
toward the side with more gas moles.
-/

/-- The three directions a reaction at equilibrium can shift. -/
inductive ShiftDirection where
  | forward | reverse | noShift
  deriving DecidableEq, Repr

/-- The four concentration disturbances a reaction at equilibrium
can face. -/
inductive Disturbance where
  | addReactant | addProduct | removeReactant | removeProduct
  deriving DecidableEq, Repr

/-- The shift caused by a concentration disturbance: the reaction
moves to partly undo the change, forward when a reactant is added
or a product removed, and in reverse when a product is added or a
reactant removed. -/
def shiftOnDisturbance : Disturbance → ShiftDirection
  | .addReactant => .forward
  | .addProduct => .reverse
  | .removeReactant => .reverse
  | .removeProduct => .forward

/-- The shift caused by raising the pressure, read from the gas
mole counts of the two sides: forward when the products hold fewer
gas moles, in reverse when they hold more, and no shift when the
counts are equal. -/
def pressureShift (productGasMoles reactantGasMoles : Nat) :
    ShiftDirection :=
  if productGasMoles < reactantGasMoles then .forward
  else if reactantGasMoles < productGasMoles then .reverse
  else .noShift

theorem shiftOnDisturbance_addReactant :
    shiftOnDisturbance .addReactant = .forward := rfl

theorem shiftOnDisturbance_addProduct :
    shiftOnDisturbance .addProduct = .reverse := rfl

theorem shiftOnDisturbance_removeReactant :
    shiftOnDisturbance .removeReactant = .reverse := rfl

theorem shiftOnDisturbance_removeProduct :
    shiftOnDisturbance .removeProduct = .forward := rfl

/-- Ammonia synthesis turns four gas moles into two, so raising the
pressure shifts it forward, toward the ammonia. -/
theorem pressureShift_ammoniaSynthesis :
    pressureShift 2 4 = .forward := rfl

/-- A decomposition turning two gas moles into four shifts in
reverse when the pressure is raised. -/
theorem pressureShift_decomposition :
    pressureShift 4 2 = .reverse := rfl

/-- Equal gas mole counts on the two sides give no pressure shift. -/
theorem pressureShift_equal (gasMoles : Nat) :
    pressureShift gasMoles gasMoles = .noShift := by
  unfold pressureShift
  simp

/-- Whenever the products hold fewer gas moles than the reactants,
raising the pressure shifts the reaction forward. -/
theorem pressureShift_forward_of_lt (productGasMoles
    reactantGasMoles : Nat) (h : productGasMoles < reactantGasMoles) :
    pressureShift productGasMoles reactantGasMoles = .forward := by
  unfold pressureShift
  rw [ite_eq_left h]

/-- Whenever the products hold more gas moles than the reactants,
raising the pressure shifts the reaction in reverse. -/
theorem pressureShift_reverse_of_lt (productGasMoles
    reactantGasMoles : Nat) (h : reactantGasMoles < productGasMoles) :
    pressureShift productGasMoles reactantGasMoles = .reverse := by
  unfold pressureShift
  have h1 : ¬ productGasMoles < reactantGasMoles := by omega
  rw [ite_eq_right h1, ite_eq_left h]

/-! ## Problem 28: pH of a strong acid

The pH of a solution is `-log₁₀ [H⁺]`, the negative base ten
logarithm of its hydrogen ion concentration in moles per litre. A
strong acid dissociates completely, so the hydrogen ion
concentration equals the acid concentration. For a concentration
that is an exact power of ten, `10⁻ⁿ` moles per litre, the pH is
exactly `n`: a tenth molar strong acid has pH 1, a hundredth molar
one has pH 2, and a thousandth molar one has pH 3. A solution is
acidic exactly when its pH is below 7.
-/

/-- The hydrogen ion power of a strong acid solution whose acid
concentration is `10⁻ⁿ` moles per litre: complete dissociation
makes the hydrogen ion concentration equal to the acid
concentration, so the hydrogen ion power is `n` itself. -/
def hydrogenIonPower (acidPower : Nat) : Nat :=
  acidPower

/-- The pH of a strong acid solution whose hydrogen ion
concentration is `10⁻ⁿ` moles per litre: the negative base ten
logarithm of `10⁻ⁿ` is exactly `n`. -/
def strongAcidPH (hydrogenPower : Nat) : Nat :=
  hydrogenPower

/-- A tenth molar strong acid, hydrogen ion concentration `10⁻¹`,
has pH 1. -/
theorem strongAcidPH_tenth : strongAcidPH 1 = 1 := rfl

/-- A hundredth molar strong acid, hydrogen ion concentration
`10⁻²`, like 0.01 molar hydrochloric acid, has pH 2. -/
theorem strongAcidPH_hundredth : strongAcidPH 2 = 2 := rfl

/-- A thousandth molar strong acid, hydrogen ion concentration
`10⁻³`, has pH 3. -/
theorem strongAcidPH_thousandth : strongAcidPH 3 = 3 := rfl

/-- The pH of a strong acid is read straight from its acid
concentration power, because dissociation is complete. -/
theorem strongAcidPH_eq_hydrogenIonPower (acidPower : Nat) :
    strongAcidPH (hydrogenIonPower acidPower) = acidPower := rfl

/-- Diluting a strong acid tenfold `k` times over raises its pH by
exactly `k`: each tenfold dilution adds one power of ten to the
hydrogen ion power. -/
theorem strongAcidPH_dilute (hydrogenPower dilutions : Nat) :
    strongAcidPH (hydrogenPower + dilutions) =
      strongAcidPH hydrogenPower + dilutions := rfl

/-- A stronger strong acid, with the smaller hydrogen ion power,
has the lower pH. -/
theorem strongAcidPH_lt_of_lt (a b : Nat) (h : a < b) :
    strongAcidPH a < strongAcidPH b := h

/-- A strong acid solution with hydrogen ion power below 7 is
acidic: its pH is below 7. -/
theorem strongAcidPH_acidic_of_lt_seven (hydrogenPower : Nat)
    (h : hydrogenPower < 7) : strongAcidPH hydrogenPower < 7 := h

/-! ## Problem 29: Buffer pH, Henderson-Hasselbalch

A buffer holds a weak acid and its conjugate base together, and
its pH follows the Henderson-Hasselbalch equation,
`pH = pKa + log₁₀ ([base] / [acid])`. When the base to acid ratio
is an exact power of ten, `10ᵏ`, the logarithm term is exactly
`k`, so the pH is the pKa plus `k`. Equal amounts of base and acid
give a ratio of 1 and a pH equal to the pKa. Here pH and pKa are
stated in hundredths, so the pKa of acetic acid, 4.76, is 476.
-/

/-- The pH of a buffer, in hundredths, from the pKa of its weak
acid, also in hundredths, and the power of ten `k` of its base to
acid ratio: `pH = pKa + log₁₀ (10ᵏ) = pKa + k`, with the `k` term
scaled to hundredths as `100 × k`. -/
def bufferPHHundredths (pKaHundredths ratioPower : Int) : Int :=
  pKaHundredths + 100 * ratioPower

/-- The pKa of acetic acid in hundredths: 4.76 stated as 476. -/
def aceticAcidPKaHundredths : Int := 476

/-- An acetic acid buffer with equal base and acid, ratio `10⁰`,
has pH equal to its pKa: 4.76, stated as 476 hundredths. -/
theorem bufferPHHundredths_acetic_equal :
    bufferPHHundredths aceticAcidPKaHundredths 0 = 476 := rfl

/-- An acetic acid buffer with ten times as much base as acid,
ratio `10¹`, has pH 5.76, one full unit above its pKa. -/
theorem bufferPHHundredths_acetic_tenfoldBase :
    bufferPHHundredths aceticAcidPKaHundredths 1 = 576 := rfl

/-- An acetic acid buffer with ten times as much acid as base,
ratio `10⁻¹`, has pH 3.76, one full unit below its pKa. -/
theorem bufferPHHundredths_acetic_tenfoldAcid :
    bufferPHHundredths aceticAcidPKaHundredths (-1) = 376 := rfl

/-- Equal amounts of base and acid always give a pH equal to the
pKa, for any weak acid. -/
theorem bufferPHHundredths_eq_pKa_of_equal (pKaHundredths : Int) :
    bufferPHHundredths pKaHundredths 0 = pKaHundredths := by
  unfold bufferPHHundredths
  simp

/-- Raising the base to acid ratio by one power of ten raises the
buffer pH by exactly one unit, 100 hundredths. -/
theorem bufferPHHundredths_add_power (pKaHundredths ratioPower :
    Int) :
    bufferPHHundredths pKaHundredths (ratioPower + 1) =
      bufferPHHundredths pKaHundredths ratioPower + 100 := by
  unfold bufferPHHundredths
  omega

/-- A larger base to acid ratio power never lowers the buffer pH:
the pH grows with the ratio, as the equation states. -/
theorem bufferPHHundredths_mono (pKaHundredths a b : Int)
    (h : a ≤ b) :
    bufferPHHundredths pKaHundredths a ≤
      bufferPHHundredths pKaHundredths b := by
  unfold bufferPHHundredths
  omega

/-- The pH difference of two buffers of the same acid is exactly
the difference of their ratio powers, in hundredths. -/
theorem bufferPHHundredths_sub (pKaHundredths a b : Int) :
    bufferPHHundredths pKaHundredths b -
        bufferPHHundredths pKaHundredths a =
      100 * (b - a) := by
  unfold bufferPHHundredths
  omega

/-! ## Problem 30: Rate law order from data

The rate law of a reaction states the rate as the rate constant
times each concentration raised to its order:
`rate = k [A]^a [B]^b`. The overall order is the sum of the orders.
The orders are found from data, not from the equation: doubling one
concentration while the others stay fixed multiplies the rate by
`2^order` for that reactant, so a doubled rate means first order in
that reactant, a quadrupled rate means second order, and an
unchanged rate means order zero.
-/

/-- The rate of a reaction in one reactant: the rate constant times
the concentration raised to the order in that reactant. -/
def rateLaw (rateConstant concentration order : Nat) : Nat :=
  rateConstant * concentration ^ order

/-- The rate of a reaction in two reactants: the rate constant
times each concentration raised to its own order. -/
def rateLawTwo (rateConstant concA concB orderA orderB : Nat) : Nat :=
  rateConstant * concA ^ orderA * concB ^ orderB

/-- The overall order of a two reactant rate law: the sum of the
two orders. -/
def overallOrder (orderA orderB : Nat) : Nat :=
  orderA + orderB

/-- A first order rate: rate constant 2 and concentration 3 give a
rate of 6. -/
theorem rateLaw_firstOrder_example : rateLaw 2 3 1 = 6 := rfl

/-- A second order rate: rate constant 2 and concentration 3 give a
rate of 18. -/
theorem rateLaw_secondOrder_example : rateLaw 2 3 2 = 18 := rfl

/-- A reaction first order in one reactant and second order in
another is third order overall. -/
theorem overallOrder_example : overallOrder 1 2 = 3 := rfl

/-- Order zero in a reactant means the rate does not depend on its
concentration at all: the rate is just the rate constant. -/
theorem rateLaw_zero_order (rateConstant concentration : Nat) :
    rateLaw rateConstant concentration 0 = rateConstant := by
  simp [rateLaw]

/-- Doubling the concentration multiplies the rate by `2^order`:
this is the data rule that reads the order off an experiment. -/
theorem rateLaw_doubling (rateConstant concentration order : Nat) :
    rateLaw rateConstant (2 * concentration) order =
      2 ^ order * rateLaw rateConstant concentration order := by
  unfold rateLaw
  rw [Nat.mul_pow]
  simp [Nat.mul_assoc, Nat.mul_comm]

/-- The first order case of the doubling rule: doubling the
concentration of a first order reactant doubles the rate. -/
theorem rateLaw_doubling_first (rateConstant concentration : Nat) :
    rateLaw rateConstant (2 * concentration) 1 =
      2 * rateLaw rateConstant concentration 1 := by
  simp [rateLaw, Nat.mul_assoc, Nat.mul_comm]

/-- The factor by which doubling a concentration multiplies the
rate, for a reactant of the given order: `2^order`. -/
def doublingFactor (order : Nat) : Nat :=
  2 ^ order

theorem doublingFactor_zero : doublingFactor 0 = 1 := rfl

theorem doublingFactor_one : doublingFactor 1 = 2 := rfl

theorem doublingFactor_two : doublingFactor 2 = 4 := rfl

/-- The data pattern of an order: an initial rate and the rate
after doubling the concentration match the order exactly when the
doubled rate is `2^order` times the initial rate. -/
def OrderMatchesDoubling (initialRate doubledRate order : Nat) :
    Prop :=
  doubledRate = doublingFactor order * initialRate

/-- Rates 3 then 6 on doubling match first order. -/
theorem orderMatchesDoubling_first : OrderMatchesDoubling 3 6 1 :=
  rfl

/-- Rates 3 then 12 on doubling match second order. -/
theorem orderMatchesDoubling_second : OrderMatchesDoubling 3 12 2 :=
  rfl

/-- Rates 5 then 5 on doubling match order zero. -/
theorem orderMatchesDoubling_zero : OrderMatchesDoubling 5 5 0 :=
  rfl

/-- Data that matches first order has its doubled rate equal to
twice its initial rate. -/
theorem doubledRate_eq_two_mul (initialRate doubledRate : Nat)
    (h : OrderMatchesDoubling initialRate doubledRate 1) :
    doubledRate = 2 * initialRate := h

/-! ## Problem 31: Half-life of a first order reaction

The half-life of a first order reaction is the time for the amount
to fall to half its starting value. It is set by the rate constant
alone: `t½ = ln 2 / k`. It does not depend on the starting amount,
so every half-life period halves whatever amount is present: after
`n` periods the amount is the starting amount divided by `2^n`.
Here `ln 2` is stated in thousandths as 693, in the scaled form
this floor uses.
-/

/-- The natural logarithm of 2 in thousandths: 0.693 stated as
693. -/
def lnTwoThousandths : Nat := 693

/-- The half-life of a first order reaction: `ln 2` divided by the
rate constant, with both stated in scaled units. The starting
amount does not appear: the half-life is the same for every
starting amount. -/
def halfLife (lnTwo rateConstant : Nat) : Nat :=
  lnTwo / rateConstant

/-- A rate constant of 3, in the scaled units, with `ln 2` at 693
thousandths gives a half-life of 231. -/
theorem halfLife_example : halfLife lnTwoThousandths 3 = 231 := rfl

/-- The half-life times the rate constant gives back `ln 2`, when
the rate constant divides it evenly: the defining relation
`t½ × k = ln 2`. -/
theorem halfLife_mul (lnTwo rateConstant : Nat)
    (h : rateConstant ∣ lnTwo) :
    halfLife lnTwo rateConstant * rateConstant = lnTwo :=
  Nat.div_mul_cancel h

/-- The amount left after the given number of half-life periods:
the starting amount divided by `2^periods`, since each period
halves the amount present. -/
def amountAfterHalfLives (initial periods : Nat) : Nat :=
  initial / 2 ^ periods

/-- No periods passed leaves the starting amount unchanged. -/
theorem amountAfterHalfLives_zero (initial : Nat) :
    amountAfterHalfLives initial 0 = initial := by
  simp [amountAfterHalfLives]

/-- One half-life period halves the amount: a starting amount of
100 falls to 50. -/
theorem amountAfterHalfLives_one_example :
    amountAfterHalfLives 100 1 = 50 := rfl

/-- Two half-life periods quarter the amount: a starting amount
of 100 falls to 25. -/
theorem amountAfterHalfLives_two_example :
    amountAfterHalfLives 100 2 = 25 := rfl

/-- After one half-life period, exactly half of any even starting
amount `2 × m` remains, namely `m`: the halving is the same
whatever the starting amount is. -/
theorem amountAfterHalfLives_one_halves (amount : Nat) :
    amountAfterHalfLives (2 * amount) 1 = amount := by
  simp [amountAfterHalfLives]

/-- The amount left after any number of half-life periods never
exceeds the starting amount. -/
theorem amountAfterHalfLives_le (initial periods : Nat) :
    amountAfterHalfLives initial periods ≤ initial :=
  Nat.div_le_self initial (2 ^ periods)

/-! ## Problem 32: Arrhenius temperature effect

The Arrhenius equation states the rate constant as
`k = A exp (-Ea / (R T))`, from the pre-exponential factor `A`, the
activation energy `Ea`, the gas constant `R`, and the temperature
`T`. The exponent `Ea / (R T)` shrinks as the temperature rises,
so the rate constant grows with temperature: a hotter reaction
runs faster. Here the exponent is stated exactly, and the rate
constant is stated in the scaled form where each unit of the
exponent halves the rate constant, the discrete scaled form this
floor uses for the exponential factor.
-/

/-- The Arrhenius exponent `Ea / (R T)`: the activation energy
divided by the gas constant times the temperature, all in scaled
units. -/
def arrheniusExponent (activationEnergy gasConstant temperature :
    Nat) : Nat :=
  activationEnergy / (gasConstant * temperature)

/-- The rate constant in scaled Arrhenius form: the
pre-exponential factor divided by `2` raised to the Arrhenius
exponent, so a larger exponent gives a smaller rate constant. -/
def arrheniusRate (preExponential activationEnergy gasConstant
    temperature : Nat) : Nat :=
  preExponential / 2 ^ arrheniusExponent activationEnergy gasConstant
    temperature

/-- An activation energy of 1200 with gas constant 1 at
temperature 300 gives an exponent of 4. -/
theorem arrheniusExponent_example :
    arrheniusExponent 1200 1 300 = 4 := rfl

/-- Doubling the temperature from 300 to 600 halves that exponent,
from 4 to 2. -/
theorem arrheniusExponent_double_temp :
    arrheniusExponent 1200 1 600 = 2 := rfl

/-- With pre-exponential factor 800, the exponent 4 at temperature
300 gives a rate constant of 50, and the exponent 2 at temperature
600 gives a rate constant of 200: the hotter reaction is faster. -/
theorem arrheniusRate_example : arrheniusRate 800 1200 1 300 = 50 :=
  rfl

theorem arrheniusRate_hotter_example :
    arrheniusRate 800 1200 1 600 = 200 := rfl

/-- Raising the temperature never raises the Arrhenius exponent:
the exponent at the higher temperature is at most the exponent at
the lower one. -/
theorem arrheniusExponent_le_of_temp_le (activationEnergy
    gasConstant t1 t2 : Nat) (hR : 0 < gasConstant) (hT : 0 < t1)
    (h : t1 ≤ t2) :
    arrheniusExponent activationEnergy gasConstant t2 ≤
      arrheniusExponent activationEnergy gasConstant t1 :=
  Nat.div_le_div_left (Nat.mul_le_mul_left gasConstant h)
    (Nat.mul_pos hR hT)

/-- A larger Arrhenius exponent never gives a larger rate
constant: the rate constant falls as the exponent grows. -/
theorem arrheniusRate_le_of_exponent_le (preExponential e1 e2 :
    Nat) (h : e1 ≤ e2) :
    preExponential / 2 ^ e2 ≤ preExponential / 2 ^ e1 := by
  apply Nat.div_le_div_left
  · exact Nat.pow_le_pow_right (by decide) h
  · exact Nat.pow_pos (by decide)

/-- The Arrhenius temperature effect: raising the temperature
never lowers the rate constant, so a hotter reaction runs at
least as fast. -/
theorem arrheniusRate_mono_temp (preExponential activationEnergy
    gasConstant t1 t2 : Nat) (hR : 0 < gasConstant) (hT : 0 < t1)
    (h : t1 ≤ t2) :
    arrheniusRate preExponential activationEnergy gasConstant t1 ≤
      arrheniusRate preExponential activationEnergy gasConstant
        t2 := by
  unfold arrheniusRate
  exact arrheniusRate_le_of_exponent_le preExponential _ _
    (arrheniusExponent_le_of_temp_le activationEnergy gasConstant
      t1 t2 hR hT h)

/-! ## Problem 33: Catalyst and activation barrier

A catalyst speeds a reaction up by lowering its activation
energy: it gives the reaction a route over a lower barrier. The
lowered barrier means a smaller Arrhenius exponent and so a
larger rate constant, at the same temperature. A catalyst changes
no amounts of reactants or products, so it leaves the reaction
enthalpy, and with it the equilibrium, unchanged: it speeds up
the forward and reverse reactions together.
-/

/-- The activation energy of the catalysed route: the original
activation energy minus the lowering the catalyst gives. -/
def catalysedActivationEnergy (activationEnergy lowering : Nat) :
    Nat :=
  activationEnergy - lowering

/-- The Arrhenius exponent of the catalysed route, at the same gas
constant and temperature as the uncatalysed route. -/
def catalysedExponent (activationEnergy lowering gasConstant
    temperature : Nat) : Nat :=
  arrheniusExponent (catalysedActivationEnergy activationEnergy
    lowering) gasConstant temperature

/-- The rate constant of the catalysed route, in the same scaled
Arrhenius form as the uncatalysed route. -/
def catalysedRate (preExponential activationEnergy lowering
    gasConstant temperature : Nat) : Nat :=
  arrheniusRate preExponential
    (catalysedActivationEnergy activationEnergy lowering) gasConstant
    temperature

/-- A catalyst that lowers a barrier of 100 by 30 gives a
catalysed barrier of 70. -/
theorem catalysedActivationEnergy_example :
    catalysedActivationEnergy 100 30 = 70 := rfl

/-- The catalysed barrier never exceeds the original barrier. -/
theorem catalysedActivationEnergy_le (activationEnergy lowering :
    Nat) :
    catalysedActivationEnergy activationEnergy lowering ≤
      activationEnergy :=
  Nat.sub_le activationEnergy lowering

/-- The catalysed barrier plus the lowering gives back the
original barrier, when the lowering is at most the barrier: the
catalyst lowers the same barrier, it does not remove it. -/
theorem catalysedActivationEnergy_add_lowering (activationEnergy
    lowering : Nat) (h : lowering ≤ activationEnergy) :
    catalysedActivationEnergy activationEnergy lowering +
        lowering =
      activationEnergy :=
  Nat.sub_add_cancel h

/-- With activation energy 1200, a lowering of 600, gas constant
1, and temperature 300, the exponent falls from 4 to 2, and the
rate constant with pre-exponential factor 800 rises from 50 to
200: the catalysed reaction is faster at the same temperature. -/
theorem catalysedExponent_example :
    catalysedExponent 1200 600 1 300 = 2 := rfl

theorem catalysedRate_example :
    catalysedRate 800 1200 600 1 300 = 200 := rfl

/-- The catalysed exponent never exceeds the uncatalysed exponent,
at the same gas constant and temperature. -/
theorem catalysedExponent_le (activationEnergy lowering gasConstant
    temperature : Nat) :
    catalysedExponent activationEnergy lowering gasConstant
        temperature ≤
      arrheniusExponent activationEnergy gasConstant temperature :=
  Nat.div_le_div_right
    (catalysedActivationEnergy_le activationEnergy lowering)

/-- The catalysed rate constant is at least the uncatalysed rate
constant, at the same temperature: lowering the barrier speeds
the reaction up. -/
theorem catalysedRate_ge (preExponential activationEnergy lowering
    gasConstant temperature : Nat) :
    arrheniusRate preExponential activationEnergy gasConstant
        temperature ≤
      catalysedRate preExponential activationEnergy lowering
        gasConstant temperature := by
  unfold catalysedRate arrheniusRate
  exact arrheniusRate_le_of_exponent_le preExponential _ _
    (catalysedExponent_le activationEnergy lowering gasConstant
      temperature)

/-- The reaction enthalpy stated with a catalyst present: the
catalyst amount appears in the statement and changes nothing,
since the enthalpy is the product formation total minus the
reactant formation total either way. -/
def enthalpyWithCatalyst (products reactants _catalyst : Int) :
    Int :=
  reactionEnthalpy products reactants

/-- A catalyst leaves the reaction enthalpy unchanged, so it
leaves the equilibrium unchanged as well. -/
theorem enthalpyWithCatalyst_eq (products reactants catalyst :
    Int) :
    enthalpyWithCatalyst products reactants catalyst =
      reactionEnthalpy products reactants :=
  rfl


/-! ## Problem 34: Cell potential from half cells

The cell potential of a galvanic cell is the reduction potential of
the cathode minus the reduction potential of the anode:
`E cell = E cathode - E anode`. A positive cell potential means the
cell reaction is spontaneous and the cell is galvanic, zero means
equilibrium, and a negative value means the reaction needs an input.
Potentials here are in millivolts, so copper is 340 and zinc is
-760, and the zinc copper cell gives 1100 millivolts, 1.10 volts.
-/

/-- The cell potential from the two half cell reduction potentials,
in millivolts: cathode minus anode. -/
def cellPotential (cathode anode : Int) : Int :=
  cathode - anode

/-- The standard reduction potential of copper, in millivolts. -/
def copperPotential : Int := 340

/-- The standard reduction potential of zinc, in millivolts. -/
def zincPotential : Int := -760

/-- A cell is galvanic when its cell potential is positive. -/
def IsGalvanic (cathode anode : Int) : Prop :=
  0 < cellPotential cathode anode

/-- The zinc copper cell: copper cathode at 340 and zinc anode at
-760 give a cell potential of 1100 millivolts. -/
theorem cellPotential_zinc_copper :
    cellPotential copperPotential zincPotential = 1100 := rfl

/-- The zinc copper cell is galvanic: its potential is positive. -/
theorem isGalvanic_zinc_copper :
    IsGalvanic copperPotential zincPotential := by
  unfold IsGalvanic cellPotential copperPotential zincPotential
  decide

/-- A half cell against itself gives cell potential zero. -/
theorem cellPotential_self (potential : Int) :
    cellPotential potential potential = 0 := by
  unfold cellPotential
  simp

/-- Reversing a cell negates its potential: the reversed cell
potential is the negative of the forward one. -/
theorem cellPotential_reverse (cathode anode : Int) :
    cellPotential anode cathode = -cellPotential cathode anode := by
  unfold cellPotential
  omega

/-- A cathode potential above the anode potential gives a positive
cell potential, so the cell is galvanic. -/
theorem cellPotential_pos_of_gt (cathode anode : Int)
    (h : anode < cathode) :
    0 < cellPotential cathode anode := by
  unfold cellPotential
  omega

/-- Raising the cathode potential by any amount raises the cell
potential by the same amount, with the anode fixed. -/
theorem cellPotential_add_cathode (cathode anode extra : Int) :
    cellPotential (cathode + extra) anode =
      cellPotential cathode anode + extra := by
  unfold cellPotential
  omega

/-! ## Problem 35: Electrolysis charge to moles

In electrolysis the charge passed sets the amount deposited:
`Q = n (electrons) × F`, where `F` is the Faraday constant, the
charge of one mole of electrons, 96485 coulombs. So the moles of
electrons are the charge divided by the Faraday constant, and the
moles of a substance needing `z` electrons per formula unit are the
charge divided by `z × F`.
-/

/-- The Faraday constant: the charge in coulombs of one mole of
electrons. -/
def faradayConstant : Nat := 96485

/-- The moles of electrons carried by the given charge in
coulombs: charge divided by the Faraday constant. -/
def electronMoles (charge : Nat) : Nat :=
  charge / faradayConstant

/-- The moles deposited of a substance needing the given number of
electrons per formula unit, from the given charge in coulombs. -/
def depositedMoles (charge electronsPerUnit : Nat) : Nat :=
  charge / (electronsPerUnit * faradayConstant)

/-- A charge of 192970 coulombs carries exactly two moles of
electrons. -/
theorem electronMoles_example : electronMoles 192970 = 2 := rfl

/-- A charge of 192970 coulombs deposits one mole of a substance
needing two electrons per formula unit, as for copper ions. -/
theorem depositedMoles_copper : depositedMoles 192970 2 = 1 := rfl

/-- Twice that charge deposits two moles of the same substance. -/
theorem depositedMoles_double : depositedMoles 385940 2 = 2 := rfl

/-- The electron moles times the Faraday constant give back the
charge, when the constant divides the charge evenly. -/
theorem electronMoles_mul (charge : Nat)
    (h : faradayConstant ∣ charge) :
    electronMoles charge * faradayConstant = charge :=
  Nat.div_mul_cancel h

/-- The deposited moles times the electrons per unit times the
Faraday constant never exceed the charge passed, so electrolysis
never deposits more than the charge allows. -/
theorem depositedMoles_mul_le (charge electronsPerUnit : Nat) :
    depositedMoles charge electronsPerUnit *
        (electronsPerUnit * faradayConstant) ≤ charge :=
  Nat.div_mul_le_self charge _

/-- The moles deposited never exceed the moles of electrons: each
formula unit takes at least the charge of its electrons. -/
theorem depositedMoles_le_electronMoles (charge electronsPerUnit : Nat)
    (h : 1 ≤ electronsPerUnit) :
    depositedMoles charge electronsPerUnit ≤ electronMoles charge := by
  unfold depositedMoles electronMoles
  apply Nat.div_le_div_left
  · exact Nat.mul_le_mul_right faradayConstant h
  · unfold faradayConstant; decide

/-! ## Problem 36: Nernst equation shift

The Nernst equation shifts a cell potential away from its standard
value as the reaction quotient moves from one:
`E = E standard - shift per power × k`, when the quotient is the
power of ten `10^k`. At room temperature the shift per power is
about 59 millivolts for a one electron reaction. A quotient above
one, a positive power, lowers the potential, and a quotient below
one raises it.
-/

/-- The Nernst potential in millivolts: the standard potential
minus the shift per power of ten times the power of the reaction
quotient. -/
def nernstPotential (standardPotential shiftPerPower
    quotientPower : Int) : Int :=
  standardPotential - shiftPerPower * quotientPower

/-- The room temperature Nernst shift per power of ten for a one
electron reaction, in millivolts: about 59. -/
def nernstShiftOneElectron : Int := 59

/-- At quotient one, power zero, the Nernst potential is the
standard potential: 1100 millivolts for the zinc copper cell. -/
theorem nernstPotential_standard :
    nernstPotential 1100 nernstShiftOneElectron 0 = 1100 := rfl

/-- A quotient of ten, power one, lowers the zinc copper potential
by 59 millivolts, to 1041. -/
theorem nernstPotential_tenfold :
    nernstPotential 1100 nernstShiftOneElectron 1 = 1041 := rfl

/-- A quotient of a tenth, power minus one, raises the zinc copper
potential by 59 millivolts, to 1159. -/
theorem nernstPotential_tenth :
    nernstPotential 1100 nernstShiftOneElectron (-1) = 1159 := rfl

/-- Quotient one always gives the standard potential, for any
shift per power. -/
theorem nernstPotential_zero_power (standardPotential
    shiftPerPower : Int) :
    nernstPotential standardPotential shiftPerPower 0 =
      standardPotential := by
  unfold nernstPotential
  simp

/-- Raising the quotient by one power of ten lowers the Nernst
potential by exactly the shift per power. -/
theorem nernstPotential_add_power (standardPotential shiftPerPower
    quotientPower : Int) :
    nernstPotential standardPotential shiftPerPower
        (quotientPower + 1) =
      nernstPotential standardPotential shiftPerPower quotientPower -
        shiftPerPower := by
  unfold nernstPotential
  rw [Int.mul_add, Int.mul_one]
  omega

/-- With a positive shift per power, a larger quotient power never
raises the Nernst potential: the potential falls as the quotient
grows. -/
theorem nernstPotential_le_of_power_le (standardPotential
    shiftPerPower a b : Int) (hshift : 0 ≤ shiftPerPower)
    (h : a ≤ b) :
    nernstPotential standardPotential shiftPerPower b ≤
      nernstPotential standardPotential shiftPerPower a := by
  unfold nernstPotential
  have hmul : shiftPerPower * a ≤ shiftPerPower * b :=
    Int.mul_le_mul_of_nonneg_left h hshift
  omega

/-! ## Problem 37: Molecular orbital bond order

In molecular orbital theory the bond order is half the excess of
bonding electrons over antibonding electrons:
`bond order = (bonding - antibonding) / 2`. Dioxygen has 8 bonding
and 4 antibonding electrons, so order 2, dinitrogen has 8 and 2,
so order 3, dihydrogen has 2 and 0, so order 1, and dihelium has
2 and 2, so order 0 and no bond.
-/

/-- Twice the molecular orbital bond order: bonding electrons
minus antibonding electrons. -/
def moBondOrderDoubled (bonding antibonding : Nat) : Nat :=
  bonding - antibonding

/-- The molecular orbital bond order: half the excess of bonding
over antibonding electrons. -/
def moBondOrder (bonding antibonding : Nat) : Nat :=
  (bonding - antibonding) / 2

/-- Dihydrogen, 2 bonding and 0 antibonding electrons, has bond
order 1. -/
theorem moBondOrder_hydrogen : moBondOrder 2 0 = 1 := rfl

/-- Dioxygen, 8 bonding and 4 antibonding electrons, has bond
order 2. -/
theorem moBondOrder_oxygen : moBondOrder 8 4 = 2 := rfl

/-- Dinitrogen, 8 bonding and 2 antibonding electrons, has bond
order 3. -/
theorem moBondOrder_nitrogen : moBondOrder 8 2 = 3 := rfl

/-- Dihelium, 2 bonding and 2 antibonding electrons, has bond
order 0: it forms no bond. -/
theorem moBondOrder_helium : moBondOrder 2 2 = 0 := rfl

/-- The doubled bond order plus the antibonding count gives back
the bonding count, when antibonding does not exceed bonding. -/
theorem moBondOrderDoubled_add_antibonding (bonding antibonding : Nat)
    (h : antibonding ≤ bonding) :
    moBondOrderDoubled bonding antibonding + antibonding = bonding :=
  Nat.sub_add_cancel h

/-- Twice the bond order is at most the doubled bond order, and
equals it when the excess of bonding electrons is even. -/
theorem moBondOrder_two_mul_le (bonding antibonding : Nat) :
    2 * moBondOrder bonding antibonding ≤
      moBondOrderDoubled bonding antibonding := by
  unfold moBondOrder moBondOrderDoubled
  omega

/-- Adding a bonding electron pair, two bonding electrons, raises
the bond order by exactly one, with antibonding fixed. -/
theorem moBondOrder_add_bonding_pair (bonding antibonding : Nat)
    (h : antibonding ≤ bonding) :
    moBondOrder (bonding + 2) antibonding =
      moBondOrder bonding antibonding + 1 := by
  unfold moBondOrder
  omega

/-- The bond order never exceeds the bonding electron count. -/
theorem moBondOrder_le_bonding (bonding antibonding : Nat) :
    moBondOrder bonding antibonding ≤ bonding := by
  unfold moBondOrder
  omega


/-! ## Problem 39: Spectroscopy selection rules

An electric dipole transition between two atomic states is allowed
only when the orbital angular momentum number changes by exactly
one: `Δl = ±1`. The magnetic number may stay the same or change by
one: `Δm = 0 or ±1`, and it may not change by two or more. So an
`s` to `p` transition (`l` 0 to 1) and a `p` to `d` transition
(`l` 1 to 2) are allowed, while `s` to `d` (`l` 0 to 2) and `p` to
`p` (`l` 1 to 1) are forbidden.
-/

/-- Whether a change of the orbital angular momentum number from
`initial` to `final` obeys the selection rule `Δl = ±1`: the two
values differ by exactly one. -/
def deltaLAllowed (initial final : Nat) : Bool :=
  final == initial + 1 || initial == final + 1

/-- Whether a change of the magnetic number from `initial` to
`final` obeys the selection rule `Δm = 0 or ±1`: the signed change
is -1, 0, or 1. -/
def deltaMAllowed (initial final : Int) : Bool :=
  final - initial == 0 || final - initial == 1 || final - initial == -1

/-- Whether a transition obeys both spectroscopy selection rules:
the orbital change obeys `Δl = ±1` and the magnetic change obeys
`Δm = 0 or ±1`. -/
def transitionAllowed (lInitial lFinal : Nat) (mInitial mFinal : Int) :
    Bool :=
  deltaLAllowed lInitial lFinal && deltaMAllowed mInitial mFinal

/-- An `s` to `p` transition, `l` 0 to 1, obeys the `Δl` rule. -/
theorem deltaLAllowed_s_p : deltaLAllowed 0 1 = true := rfl

/-- A `p` to `d` transition, `l` 1 to 2, obeys the `Δl` rule. -/
theorem deltaLAllowed_p_d : deltaLAllowed 1 2 = true := rfl

/-- A `d` to `p` transition, `l` 2 to 1, obeys the `Δl` rule: the
change is -1, which is also allowed. -/
theorem deltaLAllowed_d_p : deltaLAllowed 2 1 = true := rfl

/-- An `s` to `d` transition, `l` 0 to 2, is forbidden: the change
is two, not one. -/
theorem deltaLAllowed_s_d : deltaLAllowed 0 2 = false := rfl

/-- A `p` to `p` transition, `l` 1 to 1, is forbidden: the change
is zero, not one. -/
theorem deltaLAllowed_p_p : deltaLAllowed 1 1 = false := rfl

/-- An unchanged magnetic number obeys the `Δm` rule. -/
theorem deltaMAllowed_same (m : Int) : deltaMAllowed m m = true := by
  unfold deltaMAllowed
  simp

/-- A magnetic change of one obeys the `Δm` rule, and a change of
two does not. -/
theorem deltaMAllowed_one : deltaMAllowed 0 1 = true := rfl

theorem deltaMAllowed_two : deltaMAllowed 0 2 = false := rfl

/-- A full allowed example: `l` 0 to 1 with magnetic number 0 to 0
obeys both selection rules. -/
theorem transitionAllowed_s_p_example :
    transitionAllowed 0 1 0 0 = true := rfl

/-- A full forbidden example: `l` 0 to 2 fails the `Δl` rule, so
the transition is forbidden whatever the magnetic change is. -/
theorem transitionAllowed_s_d_example :
    transitionAllowed 0 2 0 1 = false := rfl

/-- The `Δl` rule stated as an if and only if: the change is
allowed exactly when the final value is one above the initial
value or one below it. -/
theorem deltaLAllowed_iff (initial final : Nat) :
    deltaLAllowed initial final = true ↔
      final = initial + 1 ∨ initial = final + 1 := by
  unfold deltaLAllowed
  simp [Bool.or_eq_true]

/-- The `Δl` rule does not depend on the direction of the
transition: swapping the initial and final values leaves the
verdict unchanged. -/
theorem deltaLAllowed_comm (initial final : Nat) :
    deltaLAllowed initial final = deltaLAllowed final initial := by
  unfold deltaLAllowed
  exact Bool.or_comm _ _

/-! ## Problem 40: Beer-Lambert absorbance

The Beer-Lambert law says the absorbance of a sample is the molar
absorptivity times the concentration times the path length:
`A = ε c l`. Absorbance has no units. Doubling the concentration
or doubling the path length doubles the absorbance, and a sample
with no absorbing substance, or no path through it, has absorbance
zero. The quantities here are stated in whole scaled units chosen
so the products are exact.
-/

/-- The absorbance of a sample from its molar absorptivity, its
concentration, and the path length through it: `A = ε c l`. -/
def absorbance (molarAbsorptivity concentration pathLength : Nat) :
    Nat :=
  molarAbsorptivity * concentration * pathLength

/-- A sample with absorptivity 100, concentration 2, and path
length 1 has absorbance 200 in these scaled units. -/
theorem absorbance_example : absorbance 100 2 1 = 200 := rfl

/-- A sample with absorptivity 50, concentration 3, and path
length 2 has absorbance 300. -/
theorem absorbance_example_two : absorbance 50 3 2 = 300 := rfl

/-- A sample with no absorbing substance has absorbance zero,
whatever the absorptivity and path length. -/
theorem absorbance_zero_concentration (molarAbsorptivity
    pathLength : Nat) :
    absorbance molarAbsorptivity 0 pathLength = 0 := by
  unfold absorbance
  simp

/-- A sample with zero path length has absorbance zero. -/
theorem absorbance_zero_path (molarAbsorptivity concentration : Nat) :
    absorbance molarAbsorptivity concentration 0 = 0 := by
  unfold absorbance
  simp

/-- Doubling the concentration doubles the absorbance, with the
absorptivity and path length fixed. -/
theorem absorbance_double_concentration (molarAbsorptivity
    concentration pathLength : Nat) :
    absorbance molarAbsorptivity (2 * concentration) pathLength =
      2 * absorbance molarAbsorptivity concentration pathLength := by
  unfold absorbance
  ac_rfl

/-- Doubling the path length doubles the absorbance, with the
absorptivity and concentration fixed. -/
theorem absorbance_double_path (molarAbsorptivity concentration
    pathLength : Nat) :
    absorbance molarAbsorptivity concentration (2 * pathLength) =
      2 * absorbance molarAbsorptivity concentration pathLength := by
  unfold absorbance
  ac_rfl

/-- Absorbance grows with concentration: a concentration at most
another gives an absorbance at most the other absorbance, with the
absorptivity and path length fixed. -/
theorem absorbance_mono_concentration (molarAbsorptivity a b
    pathLength : Nat) (h : a ≤ b) :
    absorbance molarAbsorptivity a pathLength ≤
      absorbance molarAbsorptivity b pathLength := by
  unfold absorbance
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)

/-- Absorbance grows with path length: a path at most another
gives an absorbance at most the other absorbance. -/
theorem absorbance_mono_path (molarAbsorptivity concentration a b :
    Nat) (h : a ≤ b) :
    absorbance molarAbsorptivity concentration a ≤
      absorbance molarAbsorptivity concentration b := by
  unfold absorbance
  exact Nat.mul_le_mul_left _ h

/-- The absorbance factors as absorptivity times concentration
times path, in any grouping: the three factors may be regrouped
freely. -/
theorem absorbance_mul_comm (molarAbsorptivity concentration
    pathLength : Nat) :
    absorbance molarAbsorptivity concentration pathLength =
      concentration * pathLength * molarAbsorptivity := by
  unfold absorbance
  ac_rfl

/-! ## Problem 41: NMR signal splitting

In proton NMR a signal is split by the equivalent neighbouring
protons on the next atom. With `n` such neighbours the signal has
`n + 1` peaks: no neighbours give a single peak, a singlet, one
neighbour gives two peaks, a doublet, two give three, a triplet,
and three give four, a quartet. More neighbours give more peaks,
so the peak count grows with the neighbour count.
-/

/-- The multiplicity names for the common NMR splitting counts,
plus a fallback for larger counts. -/
inductive NmrMultiplicity where
  | singlet | doublet | triplet | quartet | multiplet
  deriving DecidableEq, Repr

/-- The number of peaks in an NMR signal split by the given number
of equivalent neighbouring protons: the `n + 1` rule. -/
def nmrPeakCount (neighbours : Nat) : Nat :=
  neighbours + 1

/-- The multiplicity name for a signal split by the given number
of equivalent neighbouring protons. -/
def nmrMultiplicity : Nat → NmrMultiplicity
  | 0 => .singlet
  | 1 => .doublet
  | 2 => .triplet
  | 3 => .quartet
  | _ => .multiplet

/-- No neighbouring protons: a singlet with one peak. -/
theorem nmrPeakCount_singlet : nmrPeakCount 0 = 1 := rfl

theorem nmrMultiplicity_singlet : nmrMultiplicity 0 = .singlet := rfl

/-- One neighbouring proton: a doublet with two peaks. -/
theorem nmrPeakCount_doublet : nmrPeakCount 1 = 2 := rfl

theorem nmrMultiplicity_doublet : nmrMultiplicity 1 = .doublet := rfl

/-- Two neighbouring protons: a triplet with three peaks, as for
a methyl group next to a methylene group. -/
theorem nmrPeakCount_triplet : nmrPeakCount 2 = 3 := rfl

theorem nmrMultiplicity_triplet : nmrMultiplicity 2 = .triplet := rfl

/-- Three neighbouring protons: a quartet with four peaks. -/
theorem nmrPeakCount_quartet : nmrPeakCount 3 = 4 := rfl

theorem nmrMultiplicity_quartet : nmrMultiplicity 3 = .quartet := rfl

/-- Every NMR signal has at least one peak, however many
neighbours split it. -/
theorem nmrPeakCount_pos (neighbours : Nat) :
    0 < nmrPeakCount neighbours := by
  unfold nmrPeakCount
  omega

/-- The peak count grows with the neighbour count: neighbours at
most another give peaks at most the other peak count. -/
theorem nmrPeakCount_mono (a b : Nat) (h : a ≤ b) :
    nmrPeakCount a ≤ nmrPeakCount b := by
  unfold nmrPeakCount
  omega

/-- One more neighbouring proton adds exactly one more peak. -/
theorem nmrPeakCount_succ (neighbours : Nat) :
    nmrPeakCount (neighbours + 1) = nmrPeakCount neighbours + 1 := by
  unfold nmrPeakCount
  omega

/-- The neighbour count is read back from the peak count by
subtracting one: the peak count minus one is the neighbour count,
which restates the `n + 1` rule as an exact recovery. -/
theorem nmrPeakCount_sub_one (neighbours : Nat) :
    nmrPeakCount neighbours - 1 = neighbours :=
  Nat.add_sub_cancel neighbours 1

/-! ## Problem 42: Mass spectrum isotope pattern

Isotopes give a mass spectrum its pattern of peaks two mass units
apart. Chlorine is about three parts chlorine-35 to one part
chlorine-37, so a molecule with one chlorine has an `M` peak of
relative height 3 and an `M + 2` peak of relative height 1.
Bromine is about one part bromine-79 to one part bromine-81, so a
molecule with one bromine has `M` and `M + 2` peaks of equal
height 1. Carbon-13, about 11 parts in a thousand per carbon, gives
an `M + 1` peak whose height grows with the carbon count.
-/

/-- The relative height of the chlorine isotope peak at the given
offset from the main peak: 3 at offset 0 for chlorine-35, 1 at
offset 2 for chlorine-37, and 0 at every other offset. -/
def chlorinePeakHeight : Nat → Nat
  | 0 => 3
  | 2 => 1
  | _ => 0

/-- The relative height of the bromine isotope peak at the given
offset from the main peak: 1 at offset 0 for bromine-79, 1 at
offset 2 for bromine-81, and 0 at every other offset. -/
def brominePeakHeight : Nat → Nat
  | 0 => 1
  | 2 => 1
  | _ => 0

/-- The mass of the isotope peak at the given offset from a
molecule of the given main mass: the main mass plus the offset. -/
def isotopePeakMass (molecularMass offset : Nat) : Nat :=
  molecularMass + offset

/-- The relative height of the carbon-13 `M + 1` peak, in parts
per thousand, for a molecule with the given number of carbons:
about 11 per carbon. -/
def carbon13PeakPerThousand (carbons : Nat) : Nat :=
  carbons * 11

/-- The chlorine `M` peak has relative height 3. -/
theorem chlorinePeakHeight_main : chlorinePeakHeight 0 = 3 := rfl

/-- The chlorine `M + 2` peak has relative height 1. -/
theorem chlorinePeakHeight_plus_two : chlorinePeakHeight 2 = 1 := rfl

/-- Chlorine gives no peak at offset 1. -/
theorem chlorinePeakHeight_one : chlorinePeakHeight 1 = 0 := rfl

/-- The chlorine `M` peak is exactly three times the `M + 2`
peak: the 3 to 1 isotope ratio. -/
theorem chlorinePeakHeight_ratio :
    chlorinePeakHeight 0 = 3 * chlorinePeakHeight 2 := rfl

/-- The two chlorine peaks together have relative height 4. -/
theorem chlorinePeakHeight_total :
    chlorinePeakHeight 0 + chlorinePeakHeight 2 = 4 := rfl

/-- The bromine `M` and `M + 2` peaks have equal height: the 1 to
1 isotope ratio. -/
theorem brominePeakHeight_equal :
    brominePeakHeight 0 = brominePeakHeight 2 := rfl

theorem brominePeakHeight_main : brominePeakHeight 0 = 1 := rfl

theorem brominePeakHeight_plus_two : brominePeakHeight 2 = 1 := rfl

/-- A molecule of main mass 50 with one chlorine has its `M` peak
at mass 50 and its `M + 2` peak at mass 52. -/
theorem isotopePeakMass_chlorine_main : isotopePeakMass 50 0 = 50 := rfl

theorem isotopePeakMass_chlorine_plus_two :
    isotopePeakMass 50 2 = 52 := rfl

/-- The peak mass grows with the offset: an offset at most another
gives a peak mass at most the other peak mass. -/
theorem isotopePeakMass_mono (molecularMass a b : Nat) (h : a ≤ b) :
    isotopePeakMass molecularMass a ≤ isotopePeakMass molecularMass b := by
  unfold isotopePeakMass
  omega

/-- Six carbons give a carbon-13 `M + 1` peak of 66 parts per
thousand, as for a six carbon molecule. -/
theorem carbon13PeakPerThousand_six : carbon13PeakPerThousand 6 = 66 :=
  rfl

/-- The carbon-13 peak grows with the carbon count: carbons at
most another give a peak at most the other peak. -/
theorem carbon13PeakPerThousand_mono (a b : Nat) (h : a ≤ b) :
    carbon13PeakPerThousand a ≤ carbon13PeakPerThousand b := by
  unfold carbon13PeakPerThousand
  exact Nat.mul_le_mul_right 11 h


/-! ## Problem 43: Chromatography retention order

In chromatography a compound that interacts more strongly with the
stationary phase spends longer in the column and comes out later.
The adjusted retention time is the measured retention time minus
the dead time, the time an unretained compound needs:
`adjusted = tR - tM`. The retention factor spreads that over the
dead time: `k = (tR - tM) / tM`. A compound with a larger retention
time elutes after one with a smaller retention time, so the elution
order is the order of the retention times.
-/

/-- The adjusted retention time: the retention time minus the dead
time. -/
def adjustedRetentionTime (retentionTime deadTime : Nat) : Nat :=
  retentionTime - deadTime

/-- The retention factor: the adjusted retention time divided by
the dead time. -/
def retentionFactor (retentionTime deadTime : Nat) : Nat :=
  adjustedRetentionTime retentionTime deadTime / deadTime

/-- Whether the first compound elutes before the second: it does
exactly when its retention time is the smaller one. -/
def elutesBefore (first second : Nat) : Bool :=
  first < second

/-- A compound retained for 12 units with dead time 2 has adjusted
retention time 10. -/
theorem adjustedRetentionTime_example :
    adjustedRetentionTime 12 2 = 10 := rfl

/-- A compound that leaves at the dead time is unretained: its
adjusted retention time is zero. -/
theorem adjustedRetentionTime_dead (deadTime : Nat) :
    adjustedRetentionTime deadTime deadTime = 0 := by
  unfold adjustedRetentionTime
  exact Nat.sub_self deadTime

/-- A compound retained for 12 units with dead time 3 has
retention factor 3. -/
theorem retentionFactor_example : retentionFactor 12 3 = 3 := rfl

/-- An unretained compound has retention factor zero. -/
theorem retentionFactor_unretained (deadTime : Nat) :
    retentionFactor deadTime deadTime = 0 := by
  unfold retentionFactor
  rw [adjustedRetentionTime_dead]
  exact Nat.zero_div deadTime

/-- The compound retained for 5 units elutes before the one
retained for 9 units, and not after it. -/
theorem elutesBefore_example : elutesBefore 5 9 = true := rfl

theorem elutesBefore_example_not : elutesBefore 9 5 = false := rfl

/-- A longer retention time gives an adjusted retention time at
least as large, with the dead time fixed. -/
theorem adjustedRetentionTime_mono (a b deadTime : Nat) (h : a ≤ b) :
    adjustedRetentionTime a deadTime ≤
      adjustedRetentionTime b deadTime :=
  Nat.sub_le_sub_right h deadTime

/-- The adjusted retention time is zero exactly when the compound
is unretained, that is, its retention time is at most the dead
time. -/
theorem adjustedRetentionTime_eq_zero_iff (retentionTime deadTime : Nat) :
    adjustedRetentionTime retentionTime deadTime = 0 ↔
      retentionTime ≤ deadTime := by
  unfold adjustedRetentionTime
  omega

/-! ## Problem 44: Substitution versus elimination

A substrate reacting with a reagent follows one of two competing
pathways: substitution, where the reagent replaces a leaving
group, or elimination, where a double bond forms instead. The
floor rule used here reads the substrate class and the reagent
class. A bulky strong base always favours elimination, since it
cannot easily reach the carbon to substitute. A weak nucleophile
favours substitution for every substrate class. A strong small
nucleophile favours substitution on a primary or secondary
substrate, and elimination on a tertiary substrate, where
substitution is blocked by crowding.
-/

/-- The three substrate classes, by the crowding at the carbon
that bears the leaving group. -/
inductive SubstrateClass where
  | primary | secondary | tertiary
  deriving DecidableEq, Repr

/-- The three reagent classes this rule reads. -/
inductive ReagentClass where
  | strongNucleophile | bulkyBase | weakNucleophile
  deriving DecidableEq, Repr

/-- The two competing reaction pathways. -/
inductive ReactionPathway where
  | substitution | elimination
  deriving DecidableEq, Repr

/-- The favoured pathway for a substrate class and a reagent
class, by the rule stated above. -/
def favouredPathway : SubstrateClass → ReagentClass → ReactionPathway
  | .primary, .strongNucleophile => .substitution
  | .primary, .bulkyBase => .elimination
  | .primary, .weakNucleophile => .substitution
  | .secondary, .strongNucleophile => .substitution
  | .secondary, .bulkyBase => .elimination
  | .secondary, .weakNucleophile => .substitution
  | .tertiary, .strongNucleophile => .elimination
  | .tertiary, .bulkyBase => .elimination
  | .tertiary, .weakNucleophile => .substitution

/-- A primary substrate with a strong nucleophile favours
substitution. -/
theorem favouredPathway_primary_strongNucleophile :
    favouredPathway .primary .strongNucleophile = .substitution := rfl

/-- A secondary substrate with a strong nucleophile favours
substitution. -/
theorem favouredPathway_secondary_strongNucleophile :
    favouredPathway .secondary .strongNucleophile = .substitution := rfl

/-- A tertiary substrate with a strong nucleophile favours
elimination, since crowding blocks substitution. -/
theorem favouredPathway_tertiary_strongNucleophile :
    favouredPathway .tertiary .strongNucleophile = .elimination := rfl

/-- A tertiary substrate with a weak nucleophile favours
substitution. -/
theorem favouredPathway_tertiary_weakNucleophile :
    favouredPathway .tertiary .weakNucleophile = .substitution := rfl

/-- A bulky base favours elimination for every substrate class. -/
theorem favouredPathway_bulkyBase (substrate : SubstrateClass) :
    favouredPathway substrate .bulkyBase = .elimination := by
  cases substrate <;> rfl

/-- A weak nucleophile favours substitution for every substrate
class. -/
theorem favouredPathway_weakNucleophile (substrate : SubstrateClass) :
    favouredPathway substrate .weakNucleophile = .substitution := by
  cases substrate <;> rfl

/-! ## Problem 45: Coordination complex geometry

The shape of a coordination complex is set by its coordination
number, the number of donor atoms bound to the central metal.
Two donor atoms give a linear shape, three a trigonal planar
shape, five a trigonal bipyramidal shape, and six an octahedral
shape. Four donor atoms give a tetrahedral shape, except in the
square planar case, which this floor reads from a separate flag.
The coordination number itself is the number of ligands times
the denticity, the donor atoms per ligand: six monodentate
ligands, three bidentate ligands, and two tridentate ligands all
give coordination number six.
-/

/-- The shapes named for the common coordination numbers, plus a
fallback for numbers this floor does not name. -/
inductive CoordinationGeometry where
  | linear | trigonalPlanar | tetrahedral | squarePlanar
  | trigonalBipyramidal | octahedral | otherGeometry
  deriving DecidableEq, Repr

/-- The coordination number from a ligand count and a denticity:
the ligands times the donor atoms per ligand. -/
def donorAtomCount (ligands denticity : Nat) : Nat :=
  ligands * denticity

/-- The geometry for a coordination number. The flag marks the
square planar case at coordination number four. -/
def coordinationGeometry : Nat → Bool → CoordinationGeometry
  | 2, _ => .linear
  | 3, _ => .trigonalPlanar
  | 4, true => .squarePlanar
  | 4, false => .tetrahedral
  | 5, _ => .trigonalBipyramidal
  | 6, _ => .octahedral
  | _, _ => .otherGeometry

/-- Six monodentate ligands give coordination number six. -/
theorem donorAtomCount_six_monodentate : donorAtomCount 6 1 = 6 := rfl

/-- Three bidentate ligands give coordination number six. -/
theorem donorAtomCount_three_bidentate : donorAtomCount 3 2 = 6 := rfl

/-- Two tridentate ligands give coordination number six. -/
theorem donorAtomCount_two_tridentate : donorAtomCount 2 3 = 6 := rfl

/-- Bidentate ligands double the ligand count: the donor atom
count at denticity two is twice the ligand count. -/
theorem donorAtomCount_bidentate (ligands : Nat) :
    donorAtomCount ligands 2 = 2 * ligands := by
  unfold donorAtomCount
  exact Nat.mul_comm ligands 2

/-- Coordination number two gives a linear shape, and six gives
an octahedral shape. -/
theorem coordinationGeometry_two :
    coordinationGeometry 2 false = .linear := rfl

theorem coordinationGeometry_six :
    coordinationGeometry 6 false = .octahedral := rfl

/-- Coordination number four gives a tetrahedral shape, and a
square planar shape when the square planar flag is set. -/
theorem coordinationGeometry_four :
    coordinationGeometry 4 false = .tetrahedral := rfl

theorem coordinationGeometry_four_squarePlanar :
    coordinationGeometry 4 true = .squarePlanar := rfl

/-- Three bidentate ligands give an octahedral complex: the donor
atom count is six, and six gives the octahedral shape. -/
theorem coordinationGeometry_three_bidentate :
    coordinationGeometry (donorAtomCount 3 2) false = .octahedral := rfl

/-! ## Problem 46: Ligand field splitting order

Ligands split the d orbitals of a metal by an amount that grows
with the ligand field strength. The spectrochemical series orders
the common ligands from weakest to strongest field: iodide,
bromide, chloride, fluoride, hydroxide, water, ammonia,
ethylenediamine, cyanide, and carbon monoxide. This floor gives
them the strengths 1 to 10 in that order. The splitting energy is
the strength times a unit, so a stronger field ligand always
gives a splitting at least as large. Ligands of strength 8 or
more, ethylenediamine, cyanide, and carbon monoxide here, count
as strong field ligands.
-/

/-- The common ligands of the spectrochemical series, listed from
weakest to strongest field. -/
inductive Ligand where
  | iodide | bromide | chloride | fluoride | hydroxide | aqua
  | ammonia | ethylenediamine | cyanide | carbonMonoxide
  deriving DecidableEq, Repr

/-- The ligand field strength of each ligand: its place in the
spectrochemical series, from 1 for iodide to 10 for carbon
monoxide. -/
def ligandFieldStrength : Ligand → Nat
  | .iodide => 1
  | .bromide => 2
  | .chloride => 3
  | .fluoride => 4
  | .hydroxide => 5
  | .aqua => 6
  | .ammonia => 7
  | .ethylenediamine => 8
  | .cyanide => 9
  | .carbonMonoxide => 10

/-- The d orbital splitting energy for a ligand, in units of the
given unit size: the ligand field strength times the unit. -/
def splittingEnergy (ligand : Ligand) (unit : Nat) : Nat :=
  ligandFieldStrength ligand * unit

/-- Whether a ligand is a strong field ligand: its strength is
8 or more. -/
def isStrongField (ligand : Ligand) : Bool :=
  8 ≤ ligandFieldStrength ligand

/-- Iodide is the weakest field ligand in the series, with
strength 1, and carbon monoxide is the strongest, with
strength 10. -/
theorem ligandFieldStrength_iodide : ligandFieldStrength .iodide = 1 := rfl

theorem ligandFieldStrength_carbonMonoxide :
    ligandFieldStrength .carbonMonoxide = 10 := rfl

/-- The series order at two places: water is a stronger field
ligand than iodide, and cyanide is a stronger field ligand than
water. -/
theorem ligandFieldStrength_iodide_lt_aqua :
    ligandFieldStrength .iodide < ligandFieldStrength .aqua := by decide

theorem ligandFieldStrength_aqua_lt_cyanide :
    ligandFieldStrength .aqua < ligandFieldStrength .cyanide := by decide

/-- Cyanide at unit 100 gives a splitting energy of 900. -/
theorem splittingEnergy_cyanide : splittingEnergy .cyanide 100 = 900 := rfl

/-- Every ligand in the series has a positive field strength. -/
theorem ligandFieldStrength_pos (ligand : Ligand) :
    0 < ligandFieldStrength ligand := by
  cases ligand <;> decide

/-- A ligand with strength at most another gives a splitting
energy at most the other splitting energy, at the same unit. -/
theorem splittingEnergy_mono (a b : Ligand) (unit : Nat)
    (h : ligandFieldStrength a ≤ ligandFieldStrength b) :
    splittingEnergy a unit ≤ splittingEnergy b unit :=
  Nat.mul_le_mul_right unit h

/-- Cyanide and carbon monoxide are strong field ligands, and
water is not. -/
theorem isStrongField_cyanide : isStrongField .cyanide = true := rfl

theorem isStrongField_carbonMonoxide :
    isStrongField .carbonMonoxide = true := rfl

theorem isStrongField_aqua : isStrongField .aqua = false := rfl

/-! ## Problem 49: Titration curve midpoint

When a weak acid is titrated with a strong base, the midpoint of
the titration is the point where the volume of base added is
exactly half the equivalence volume. At that point half the acid
has been neutralised, so the acid remaining and the conjugate
base formed are present in equal amounts. Their ratio is 1, the
logarithm term of the Henderson-Hasselbalch equation is 0, and
the pH at the midpoint equals the pKa of the acid. Here pH and
pKa are stated in hundredths, as in the buffer problem above.
-/

/-- The midpoint volume of a titration: half the equivalence
volume. -/
def titrationMidpointVolume (equivalenceVolume : Nat) : Nat :=
  equivalenceVolume / 2

/-- Whether an added volume is the midpoint of a titration with
the given equivalence volume: it is, exactly when twice the
added volume is the equivalence volume. -/
def IsTitrationMidpoint (addedVolume equivalenceVolume : Nat) : Prop :=
  2 * addedVolume = equivalenceVolume

/-- The pH at the titration midpoint, in hundredths: the buffer
pH at base to acid ratio `10⁰`, since the acid and its conjugate
base are present in equal amounts there. -/
def midpointPHHundredths (pKaHundredths : Int) : Int :=
  bufferPHHundredths pKaHundredths 0

/-- A titration with equivalence volume 24 has midpoint
volume 12. -/
theorem titrationMidpointVolume_example :
    titrationMidpointVolume 24 = 12 := rfl

/-- A titration with equivalence volume 40 has midpoint
volume 20. -/
theorem titrationMidpointVolume_forty :
    titrationMidpointVolume 40 = 20 := rfl

/-- The midpoint of a titration with equivalence volume `2 * n`
is exactly `n`: half of twice a volume is the volume. -/
theorem titrationMidpointVolume_double (n : Nat) :
    titrationMidpointVolume (2 * n) = n := by
  unfold titrationMidpointVolume
  omega

/-- The midpoint volume is never more than the equivalence
volume. -/
theorem titrationMidpointVolume_le (equivalenceVolume : Nat) :
    titrationMidpointVolume equivalenceVolume ≤ equivalenceVolume :=
  Nat.div_le_self equivalenceVolume 2

/-- The midpoint volume of a titration with equivalence volume
`2 * n` really is a midpoint: twice it is the equivalence
volume. -/
theorem isTitrationMidpoint_midpointVolume (n : Nat) :
    IsTitrationMidpoint (titrationMidpointVolume (2 * n)) (2 * n) := by
  unfold IsTitrationMidpoint
  rw [titrationMidpointVolume_double]

/-- A titration has only one midpoint volume: any two midpoint
volumes for the same equivalence volume are equal. -/
theorem titrationMidpoint_unique (a b equivalenceVolume : Nat)
    (ha : IsTitrationMidpoint a equivalenceVolume)
    (hb : IsTitrationMidpoint b equivalenceVolume) : a = b := by
  unfold IsTitrationMidpoint at ha hb
  omega

/-- At the midpoint of an acetic acid titration the pH is 4.76,
the pKa of acetic acid, stated as 476 hundredths. -/
theorem midpointPHHundredths_acetic :
    midpointPHHundredths aceticAcidPKaHundredths = 476 := rfl

/-- At the midpoint of any weak acid titration the pH equals
the pKa of the acid: the equal amounts of acid and conjugate
base make the logarithm term zero. -/
theorem midpointPHHundredths_eq_pKa (pKaHundredths : Int) :
    midpointPHHundredths pKaHundredths = pKaHundredths :=
  bufferPHHundredths_eq_pKa_of_equal pKaHundredths

/-! ## Problem 50: Polymer chain length average

A polymer sample holds chains of many different lengths. The
number average chain length spreads the total monomer units
over the number of chains: `average = total units / chains`.
A distribution here is a list of `(chain count, chain length)`
pairs, one pair per length present. The weight average chain
length weights each length by the units it holds, so longer
chains count for more: it is the sum of `count × length²` over
the total units. For a homopolymer the number average molar
mass is the number average chain length times the monomer mass.
-/

/-- The total number of chains in a distribution of
`(chain count, chain length)` pairs. -/
def totalChains : List (Nat × Nat) → Nat
  | [] => 0
  | (count, _) :: rest => count + totalChains rest

/-- The total monomer units in a distribution: each length
weighted by how many chains have it. -/
def totalMonomerUnits : List (Nat × Nat) → Nat
  | [] => 0
  | (count, length) :: rest => count * length + totalMonomerUnits rest

/-- The sum of `count × length²` over a distribution: the
numerator of the weight average chain length. -/
def totalSquaredUnits : List (Nat × Nat) → Nat
  | [] => 0
  | (count, length) :: rest =>
      count * length * length + totalSquaredUnits rest

/-- The number average chain length: the total monomer units
divided by the number of chains. -/
def numberAverageChainLength (distribution : List (Nat × Nat)) : Nat :=
  totalMonomerUnits distribution / totalChains distribution

/-- The weight average chain length: the squared total divided
by the total monomer units, so longer chains count for more. -/
def weightAverageChainLength (distribution : List (Nat × Nat)) : Nat :=
  totalSquaredUnits distribution / totalMonomerUnits distribution

/-- The number average molar mass of a homopolymer: the number
average chain length times the mass of one monomer unit. -/
def numberAverageMolarMass (distribution : List (Nat × Nat))
    (monomerMass : Nat) : Nat :=
  numberAverageChainLength distribution * monomerMass

/-- An example distribution: two chains of length 10 and two
chains of length 20. -/
def examplePolymerDistribution : List (Nat × Nat) := [(2, 10), (2, 20)]

/-- The example distribution holds 4 chains. -/
theorem totalChains_example :
    totalChains examplePolymerDistribution = 4 := rfl

/-- The example distribution holds 60 monomer units. -/
theorem totalMonomerUnits_example :
    totalMonomerUnits examplePolymerDistribution = 60 := rfl

/-- The number average chain length of the example distribution
is 15: 60 units over 4 chains. -/
theorem numberAverageChainLength_example :
    numberAverageChainLength examplePolymerDistribution = 15 := rfl

/-- The weight average chain length of the example distribution
is 16: 1000 squared units over 60 units, rounded down. -/
theorem weightAverageChainLength_example :
    weightAverageChainLength examplePolymerDistribution = 16 := rfl

/-- With monomer mass 100, the example distribution has number
average molar mass 1500. -/
theorem numberAverageMolarMass_example :
    numberAverageMolarMass examplePolymerDistribution 100 = 1500 := rfl

/-- Chain counts add when distributions are combined. -/
theorem totalChains_append (xs ys : List (Nat × Nat)) :
    totalChains (xs ++ ys) = totalChains xs + totalChains ys := by
  induction xs with
  | nil => simp [totalChains]
  | cons p rest ih =>
    obtain ⟨count, length⟩ := p
    simp [totalChains, ih, Nat.add_assoc]

/-- Monomer unit totals add when distributions are combined. -/
theorem totalMonomerUnits_append (xs ys : List (Nat × Nat)) :
    totalMonomerUnits (xs ++ ys) =
      totalMonomerUnits xs + totalMonomerUnits ys := by
  induction xs with
  | nil => simp [totalMonomerUnits]
  | cons p rest ih =>
    obtain ⟨count, length⟩ := p
    simp [totalMonomerUnits, ih, Nat.add_assoc]

/-- A uniform sample, where every chain has the same length, has
number average chain length exactly that length. -/
theorem numberAverageChainLength_uniform (n length : Nat)
    (hn : 0 < n) :
    numberAverageChainLength [(n, length)] = length := by
  have hu : totalMonomerUnits [(n, length)] = n * length := rfl
  have hc : totalChains [(n, length)] = n := rfl
  unfold numberAverageChainLength
  rw [hu, hc, Nat.mul_comm n length]
  exact Nat.mul_div_cancel length hn

/-- A uniform sample also has weight average chain length
exactly that length: the two averages agree when all chains
match. -/
theorem weightAverageChainLength_uniform (n length : Nat)
    (hn : 0 < n) (hl : 0 < length) :
    weightAverageChainLength [(n, length)] = length := by
  have hs : totalSquaredUnits [(n, length)] = (n * length) * length :=
    rfl
  have hu : totalMonomerUnits [(n, length)] = n * length := rfl
  unfold weightAverageChainLength
  rw [hs, hu, Nat.mul_comm (n * length) length]
  exact Nat.mul_div_cancel length (Nat.mul_pos hn hl)

/-- A uniform homopolymer sample has number average molar mass
exactly the chain length times the monomer mass. -/
theorem numberAverageMolarMass_uniform (n length monomerMass : Nat)
    (hn : 0 < n) :
    numberAverageMolarMass [(n, length)] monomerMass =
      length * monomerMass := by
  unfold numberAverageMolarMass
  rw [numberAverageChainLength_uniform n length hn]

end Chemistry.Core
