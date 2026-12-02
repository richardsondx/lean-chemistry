# Coverage, Chemistry, to Mathlib Standard
Date: 2 Dec 2026.
Repo proposed: richardsondx/lean-chemistry.
Rule: a claim needs a definition before Lean can check it.
Rule: phases run in order: floor, core, then advanced.

## Boundary owner decisions for this field
- Owns: quantum chemistry, bonding, reactions, organic and inorganic chemistry. Watches: quantum mechanics in Physics in Lean, biochemistry owned with biology.
- Physics in Lean owns quantum mechanics and thermodynamics. Biology owns macromolecule function. Materials owns solid properties.
- PROGRAM.md holds the full map. This file follows that map.

## What exists today, honest note
- Mathlib holds real analysis, algebra, and probability that chemistry needs. Physics in Lean holds quantum and thermodynamics starters, per its audit. Small literature fragments on adsorption and molecular energy exist, per the prior chat note. Each fragment claim stays unverified in this run. No checked broad chemistry library was verified in this run.
- Items marked unverified need a live check before any claim.
- This run did no web check and no Lean build.

## Floor: definitions that must exist first
- Element, isotope, atom, and molecule types.
- Periodic table data as checked definitions.
- Mole, molar mass, and concentration units.
- Balanced reaction as an equality of atom counts.
- Bond types and valence rules.
- Ideal gas and solution state variables.
- Gibbs energy, enthalpy, and entropy links.
- Rate law and equilibrium constant forms.

## Coverage tree, in dependency order
- Part 1: Units, amounts, and chemical formulas.
- Part 2: Atomic structure and the periodic table.
- Part 3: Chemical bonding and molecular shape.
- Part 4: Stoichiometry and reaction equations.
- Part 5: Thermochemistry and chemical thermodynamics.
- Part 6: Chemical kinetics and reaction rates.
- Part 7: Equilibrium, acids, and bases.
- Part 8: Electrochemistry and redox reactions.
- Part 9: Quantum chemistry and molecular orbitals.
- Part 10: Organic chemistry: structure and reactions.
- Part 11: Inorganic and coordination chemistry.
- Part 12: Analytical chemistry and spectroscopy.
- Part 13: Biochemistry interfaces, owned with biology.
- Part 14: Surface chemistry and catalysis.

## Phases
- Floor phase: the floor list above, plus units and basic lemmas.
- Floor phase ends when sample claims state and check in Lean.
- Core phase: parts 1 to 8 of the tree, with textbook level theorems.
- Core phase ends when each part holds definitions and main results.
- Advanced phase: parts 9 to 14, plus research level results.
- Advanced phase ends at no fixed date. Health bounds govern it.
- Each phase needs CI green, sorry 0, and the axiom check green.

## Dependency note
- This library depends on: Mathlib, Physics in Lean quantum mechanics, thermodynamics.
- A floor file may not import a later phase file.
- A shared topic imports from its owning repo only, after that repo exists.
