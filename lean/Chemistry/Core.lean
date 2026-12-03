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

end Chemistry.Core
