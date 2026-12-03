# Coverage map data: Chemistry

Date: 2 Dec 2026.
Repo: richardsondx/lean-chemistry.
Bench: 50 problems, 7 subfields, each problem in exactly one subfield and exactly one set.
Counts: Science in Lean covers 44. Other Lean work covers 4. Neither covers (the gap) 2. Total 50.

## Units, amounts and formulas (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 1 | Mole and Avogadro count | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02, avogadroNumber, particleCount, particleCount_one, particleCount_add, particleCount_div_avogadro |
| 2 | Molar mass of a compound | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02, molarMass, molarMass_water, molarMass_carbonDioxide, molarMass_methane, molarMass_append |
| 3 | Empirical formula from shares | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02, empiricalPair, empiricalTriple, empiricalPair_two_two, empiricalTriple_glucose, empiricalPair_fst_mul_gcd |
| 4 | Concentration and dilution | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave2, concentration, molesFromConcentration, dilutedConcentration, concentration_mul_volume, dilutedConcentration_mul_volume, dilutedConcentration_le |
| 5 | Balanced equation atom counts | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave2, atomTotal, IsBalanced, atomTotal_append, isBalanced_scale, balanced_hydrogen_combustion_hydrogen, balanced_hydrogen_combustion_oxygen, balanced_methane_combustion_carbon, balanced_methane_combustion_hydrogen |
| 6 | Limiting reagent amount | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave2, reactionExtent, productAmount, reactionExtent_mul_le_first, reactionExtent_mul_le_second, reactionExtent_eq_first |
| 7 | Percent yield | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave2, percentYield, percentYield_perfect, percentYield_le_100, percentYield_mul_le |

## Atomic structure and the periodic table (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 8 | Electron shell capacity | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave3, shellCapacity, shellCapacity_one, shellCapacity_two, shellCapacity_three, shellCapacity_four, shellCapacity_pos, shellCapacity_mono |
| 9 | Ion charge from protons and electrons | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave3, ionCharge, ionCharge_neutral, ionCharge_sodium, ionCharge_chloride, ionCharge_oxide, ionCharge_add_electron, ionCharge_pos |
| 10 | Isotope mass number | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave3, massNumber, massNumber_carbon12, massNumber_carbon14, massNumber_oxygen16, massNumber_uranium238, massNumber_comm, massNumber_sub_protons, massNumber_isotope_diff |
| 11 | Periodic trend, group valence | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave3, valenceElectrons, electronsToOctet, valence_group1, valence_group2, valence_group17, valence_group18, electronsToOctet_group18, valence_add_toOctet |
| 12 | Atomic orbital shapes | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave4, orbitalCount, subshellCapacity, orbitalCount_s, orbitalCount_p, orbitalCount_d, orbitalCount_f, subshellCapacity_s, subshellCapacity_p, subshellCapacity_d, subshellCapacity_f, orbitalCount_pos, subshellCapacity_eq |
| 13 | Photoelectron spectrum peaks | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave4, pesPeakCount, pesTotalElectrons, pesPeakCount_neon, pesTotalElectrons_neon, pesTotalElectrons_carbon, pesPeakCount_sodium, pesTotalElectrons_sodium, pesPeakCount_append, pesTotalElectrons_append |
| 14 | Ionisation energy steps | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave4, electronsRemaining, valenceRemaining, isInnerRemoval, ionisationJumpStep, isInnerRemoval_sodium_first, isInnerRemoval_sodium_second, isInnerRemoval_magnesium_third, ionisationJumpStep_sodium, ionisationJumpStep_magnesium, isInnerRemoval_jumpStep, valenceRemaining_all, electronsRemaining_all |

## Bonding and molecular shape (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 15 | Bond pair counts, single, double, triple | Science in Lean covers | richardsondx/lean-chemistry, Floor.lean landed file, BondType.pairs with proved values for single and triple bonds |
| 16 | Lewis structure octet count | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave4, lewisElectronsAround, HasOctet, hydrogenElectronsAround, hasOctet_water_oxygen, hasOctet_methane_carbon, hasOctet_ammonia_nitrogen, hydrogenElectronsAround_one, lewisElectronsAround_comm, hasOctet_of_pairs_four, lewisElectronsAround_zero |
| 17 | VSEPR shape from electron domains | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave5, electronDomains, vseprShape, idealBondAngle, vseprShape_carbonDioxide, vseprShape_methane, vseprShape_ammonia, vseprShape_water, vseprShape_sulfurHexafluoride, electronDomains_comm |
| 18 | Bond polarity from electronegativity | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave5, electronegativityDiff, bondPolarity, electronegativityDiff_comm, electronegativityDiff_self, bondPolarity_same, bondPolarity_carbon_hydrogen, bondPolarity_oxygen_hydrogen, bondPolarity_sodium_chlorine, electronegativityDiff_le_add |
| 19 | Resonance forms count | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave5, resonanceCount, carbonateForms, nitrateForms, ozoneForms, benzeneForms, resonanceCount_carbonate, resonanceCount_nitrate, resonanceCount_ozone, resonanceCount_benzene, resonanceCount_append |
| 20 | Hybrid orbital count | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave5, hybridisation, pOrbitalsUsed, hybridOrbitalCount, hybridisation_ethyne, hybridisation_ethene, hybridisation_methane, hybridOrbitalCount_ethyne, hybridOrbitalCount_ethene, hybridOrbitalCount_methane, hybridOrbitalCount_eq_domains |
| 21 | Born-Haber lattice energy cycle | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave6, latticeFormationEnergy, bornHaberStepTotal, latticeFormationEnergy_sodiumChloride, latticeFormationEnergy_potassiumChloride, latticeFormation_add_steps, latticeFormationEnergy_add_formation, latticeFormationEnergy_sodiumChloride_neg |

## Thermodynamics and equilibrium (8)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 22 | Ideal gas law | Other Lean work covers | Physlib, Thermodynamics.IdealGas module, module list checked at physlib.io on 2 Dec 2026 |
| 23 | Enthalpy of reaction, Hess law | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave6, hessStepTotal, reactionEnthalpy, hessStepTotal_example, reactionEnthalpy_methaneCombustion, reactionEnthalpy_self, hessStepTotal_append, reactionEnthalpy_eq_hessRoute, reactionEnthalpy_neg_of_lt |
| 24 | Entropy change sign rules | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave6, EntropyChangeSign, entropyChange, entropyChangeSign, gasMoleEntropySign, entropyChange_example, entropyChangeSign_increase_example, entropyChangeSign_decrease_example, gasMoleEntropySign_ammoniaSynthesis, entropyChange_pos_of_lt, entropyChange_neg_of_lt, entropyChangeSign_eq |
| 25 | Gibbs energy and spontaneity | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave6, Spontaneity, gibbsEnergy, IsSpontaneous, spontaneity, gibbsEnergy_example, spontaneity_spontaneous_example, spontaneity_nonspontaneous_example, spontaneity_equilibrium_example, gibbsEnergy_eq_zero_of_eq, isSpontaneous_of_neg_pos, gibbsEnergy_le_of_temp_le |
| 26 | Equilibrium constant from Gibbs energy | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave7, EquilibriumFavour, EquilibriumRelation, equilibriumFavour, equilibriumRelation_example, standardGibbs_neg_of_lnK_pos, equilibriumRelation_zero_of_lnK_zero, equilibriumFavour_products_example, equilibriumFavour_balanced_example, equilibriumFavour_reactants_example, equilibriumFavour_products_of_neg, equilibriumFavour_reactants_of_pos |
| 27 | Le Chatelier shift | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave7, ShiftDirection, Disturbance, shiftOnDisturbance, pressureShift, shiftOnDisturbance_addReactant, shiftOnDisturbance_addProduct, shiftOnDisturbance_removeReactant, shiftOnDisturbance_removeProduct, pressureShift_ammoniaSynthesis, pressureShift_decomposition, pressureShift_equal, pressureShift_forward_of_lt, pressureShift_reverse_of_lt |
| 28 | pH of a strong acid | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave7, hydrogenIonPower, strongAcidPH, strongAcidPH_tenth, strongAcidPH_hundredth, strongAcidPH_thousandth, strongAcidPH_eq_hydrogenIonPower, strongAcidPH_dilute, strongAcidPH_lt_of_lt, strongAcidPH_acidic_of_lt_seven |
| 29 | Buffer pH, Henderson-Hasselbalch | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave7, bufferPHHundredths, aceticAcidPKaHundredths, bufferPHHundredths_acetic_equal, bufferPHHundredths_acetic_tenfoldBase, bufferPHHundredths_acetic_tenfoldAcid, bufferPHHundredths_eq_pKa_of_equal, bufferPHHundredths_add_power, bufferPHHundredths_mono, bufferPHHundredths_sub |

## Kinetics and electrochemistry (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 30 | Rate law order from data | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave8, rateLaw, rateLawTwo, overallOrder, rateLaw_firstOrder_example, rateLaw_secondOrder_example, overallOrder_example, rateLaw_zero_order, rateLaw_doubling, rateLaw_doubling_first, doublingFactor, doublingFactor_zero, doublingFactor_one, doublingFactor_two, OrderMatchesDoubling, orderMatchesDoubling_first, orderMatchesDoubling_second, orderMatchesDoubling_zero, doubledRate_eq_two_mul |
| 31 | Half-life of a first order reaction | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave8, lnTwoThousandths, halfLife, halfLife_example, halfLife_mul, amountAfterHalfLives, amountAfterHalfLives_zero, amountAfterHalfLives_one_example, amountAfterHalfLives_two_example, amountAfterHalfLives_one_halves, amountAfterHalfLives_le |
| 32 | Arrhenius temperature effect | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave8, arrheniusExponent, arrheniusRate, arrheniusExponent_example, arrheniusExponent_double_temp, arrheniusRate_example, arrheniusRate_hotter_example, arrheniusExponent_le_of_temp_le, arrheniusRate_le_of_exponent_le, arrheniusRate_mono_temp |
| 33 | Catalyst and activation barrier | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave8, catalysedActivationEnergy, catalysedExponent, catalysedRate, catalysedActivationEnergy_example, catalysedActivationEnergy_le, catalysedActivationEnergy_add_lowering, catalysedExponent_example, catalysedRate_example, catalysedExponent_le, catalysedRate_ge, enthalpyWithCatalyst, enthalpyWithCatalyst_eq |
| 34 | Cell potential from half cells | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave9, cellPotential, copperPotential, zincPotential, IsGalvanic, cellPotential_zinc_copper, isGalvanic_zinc_copper, cellPotential_self, cellPotential_reverse, cellPotential_pos_of_gt, cellPotential_add_cathode |
| 35 | Electrolysis charge to moles | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave9, faradayConstant, electronMoles, depositedMoles, electronMoles_example, depositedMoles_copper, depositedMoles_double, electronMoles_mul, depositedMoles_mul_le, depositedMoles_le_electronMoles |
| 36 | Nernst equation shift | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave9, nernstPotential, nernstShiftOneElectron, nernstPotential_standard, nernstPotential_tenfold, nernstPotential_tenth, nernstPotential_zero_power, nernstPotential_add_power, nernstPotential_le_of_power_le |

## Quantum and analytical chemistry (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 37 | Molecular orbital bond order | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-02-wave9, moBondOrderDoubled, moBondOrder, moBondOrder_hydrogen, moBondOrder_oxygen, moBondOrder_nitrogen, moBondOrder_helium, moBondOrderDoubled_add_antibonding, moBondOrder_two_mul_le, moBondOrder_add_bonding_pair, moBondOrder_le_bonding |
| 38 | Lennard-Jones pair energy | Other Lean work covers | LeanLJ package, Lennard-Jones energies in periodic boundaries, arXiv paper 2505.09095, checked 2 Dec 2026 |
| 39 | Spectroscopy selection rules | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-03, deltaLAllowed, deltaMAllowed, transitionAllowed, deltaLAllowed_s_p, deltaLAllowed_p_d, deltaLAllowed_s_d, deltaLAllowed_p_p, deltaMAllowed_same, deltaMAllowed_one, transitionAllowed_s_p_example, transitionAllowed_s_d_example, deltaLAllowed_iff, deltaLAllowed_comm |
| 40 | Beer-Lambert absorbance | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-03, absorbance, absorbance_example, absorbance_example_two, absorbance_zero_concentration, absorbance_zero_path, absorbance_double_concentration, absorbance_double_path, absorbance_mono_concentration, absorbance_mono_path, absorbance_mul_comm |
| 41 | NMR signal splitting | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-03, nmrPeakCount, nmrMultiplicity, nmrPeakCount_singlet, nmrMultiplicity_singlet, nmrPeakCount_doublet, nmrPeakCount_triplet, nmrPeakCount_quartet, nmrMultiplicity_quartet, nmrPeakCount_pos, nmrPeakCount_mono, nmrPeakCount_succ, nmrPeakCount_sub_one |
| 42 | Mass spectrum isotope pattern | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-03, chlorinePeakHeight, brominePeakHeight, isotopePeakMass, carbon13PeakPerThousand, chlorinePeakHeight_main, chlorinePeakHeight_plus_two, chlorinePeakHeight_ratio, chlorinePeakHeight_total, brominePeakHeight_equal, isotopePeakMass_chlorine_main, isotopePeakMass_chlorine_plus_two, isotopePeakMass_mono, carbon13PeakPerThousand_six, carbon13PeakPerThousand_mono |
| 43 | Chromatography retention order | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-03-wave3, adjustedRetentionTime, retentionFactor, elutesBefore, adjustedRetentionTime_example, retentionFactor_example, adjustedRetentionTime_mono, adjustedRetentionTime_eq_zero_iff |

## Organic, inorganic and surface chemistry (7)

| # | Problem | Status | Source or rule |
|---|---|---|---|
| 44 | Substitution versus elimination | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-03-wave3, favouredPathway, favouredPathway_primary_strongNucleophile, favouredPathway_tertiary_strongNucleophile, favouredPathway_bulkyBase, favouredPathway_weakNucleophile |
| 45 | Coordination complex geometry | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-03-wave3, donorAtomCount, coordinationGeometry, donorAtomCount_three_bidentate, donorAtomCount_bidentate, coordinationGeometry_six, coordinationGeometry_four_squarePlanar, coordinationGeometry_three_bidentate |
| 46 | Ligand field splitting order | Science in Lean covers | richardsondx/lean-chemistry, Core.lean file on branch steward/coverage-2026-12-03-wave3, ligandFieldStrength, splittingEnergy, isStrongField, ligandFieldStrength_carbonMonoxide, ligandFieldStrength_aqua_lt_cyanide, splittingEnergy_cyanide, splittingEnergy_mono, isStrongField_cyanide |
| 47 | Langmuir adsorption isotherm | Other Lean work covers | ATOMS Lab LeanChemicalTheories, Langmuir and BET adsorption formalised in Lean, AIChE 2022 record and ulam.ai survey, checked 2 Dec 2026 |
| 48 | BET surface area from an isotherm | Other Lean work covers | LeanBET, verified BET analysis pipeline in Lean 4, Josephson lab paper record, checked 2 Dec 2026 |
| 49 | Titration curve midpoint | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |
| 50 | Polymer chain length average | Neither covers (the gap) | No Lean library start found for this problem in the searches of 2 Dec 2026. |

## Counting rule

Rule: ours means a landed Science in Lean library states the bench task or a recorded schema form of that bench task's class. Other Lean means a named Lean project outside Science in Lean holds a library start for that bench domain. Neither means the rest. Each problem sits in exactly one set. Source: the bench is defined by Science in Lean for this field, from COVERAGE-CHEMISTRY.md and standard textbook structure, 2 Dec 2026. There is no OpenRSI bench for this field, and no external bench is implied.
