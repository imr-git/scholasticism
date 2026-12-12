import Scholasticism.Aquinas.SupplementTheSignOfAnointing

namespace Aquinas.Supplement

/-- ST Suppl. 29.4. Balsam and incorruption (objection 1). -/
theorem balsam_would_be_preferred_if_the_material_sign_had_to_represent_terminal_incorruption
    (E F : Type)
    (chrism oil : E)
    (glory : F)
    (signifies : E → F → Prop)
    (preferred : E → E → Prop)
    (balsam : signifies chrism glory)
    (lacksBalsam : ¬ signifies oil glory)
    (criterion : ∀ x y, signifies x glory → ¬ signifies y glory → preferred x y)
    : preferred chrism oil := criterion chrism oil balsam lacksBalsam

/-- ST Suppl. 29.4. Wine in the Samaritan’s treatment (objection 2). -/
theorem the_samaritans_use_of_wine_yields_a_candidate_sign_if_general_spiritual_medicine_is_the_only_requirement
    (E : Type)
    (wine : E)
    (figuredHealing candidate : E → Prop)
    (parable : figuredHealing wine)
    (criterion : ∀ x, figuredHealing x → candidate x)
    : ∃ x, x = wine ∧ candidate x := ⟨wine, rfl, criterion wine parable⟩

/-- ST Suppl. 29.4. Availability in a place of danger (objection 3). -/
theorem a_missing_local_crop_excludes_the_material_only_if_a_common_remedy_requires_local_growth_everywhere
    (E F : Type)
    (oil : E)
    (region : F)
    (growsIn : E → F → Prop)
    (commonRemedy appropriate : E → Prop)
    (climate : ¬ growsIn oil region)
    (localRequirement : ∀ x, commonRemedy x → ∀ y, growsIn x y)
    (danger : ∀ x, appropriate x → commonRemedy x)
    : ¬ appropriate oil := fun h => climate (localRequirement oil (danger oil h) region)

/-- ST Suppl. 29.4. The ordinary sense of oil (contrary argument 1). -/
theorem the_specific_name_of_the_matter_follows_by_taking_oil_in_its_primary_sense_in_james
    (E : Type)
    (prescribed olive : E)
    (calledOilPrimarily : E → Prop)
    (james : calledOilPrimarily prescribed)
    (primaryUsage : ∀ x, calledOilPrimarily x → x = olive)
    : prescribed = olive := primaryUsage prescribed james

/-- ST Suppl. 29.4. The untreated wound (contrary argument 2). -/
theorem isaiahs_wound_image_supports_material_fitness_under_the_analogy_of_spiritual_healing
    (E : Type)
    (oil : E)
    (signifiesTendingWounds aptForSpiritualHealing : E → Prop)
    (isaiah : signifiesTendingWounds oil)
    (analogy : ∀ x, signifiesTendingWounds x → aptForSpiritualHealing x)
    : ∃ x, signifiesTendingWounds x ∧ aptForSpiritualHealing x := ⟨oil, isaiah, analogy oil isaiah⟩

/-- ST Suppl. 29.4. The remote end and the dying person’s need (reply 1). -/
theorem an_uncontained_final_end_creates_no_necessity_to_include_in_the_matter_a_sign_of_that_end
    (E : Type)
    (glory : E)
    (containedEffect mustBeMarkedByMatter : E → Prop)
    (remoteEnd : ¬ containedEffect glory)
    (limit : ∀ x, mustBeMarkedByMatter x → containedEffect x)
    : ¬ mustBeMarkedByMatter glory := fun h => remoteEnd (limit glory h)

/-- ST Suppl. 29.4. Two ways of healing (reply 2). -/
theorem healing_by_stinging_and_healing_by_soothing_distinguish_two_remedies_with_one_general_effect
    (E : Type)
    (oil wine : E)
    (heals soothes : E → Prop)
    (medicines : heals wine ∧ heals oil)
    (manner : ¬ soothes wine ∧ soothes oil)
    : wine ≠ oil ∧ ∃ x y, heals x ∧ heals y ∧ ¬ soothes x ∧ soothes y := ⟨fun h => manner.1 (h ▸ manner.2), wine, oil, medicines.1, medicines.2, manner⟩

/-- ST Suppl. 29.4. Transport and necessity (reply 3). -/
theorem transport_can_supply_a_region_without_olive_trees_and_absolute_necessity_is_a_separate_claim
    (E F : Type)
    (oil : E)
    (region : F)
    (growsIn canDeliver : E → F → Prop)
    (possibleSalvationWithout : E → Prop)
    (climate : ¬ growsIn oil region)
    (transport : canDeliver oil region)
    (degreeOfNeed : possibleSalvationWithout oil)
    : ¬ (∀ x y, canDeliver x y → growsIn x y) ∧ possibleSalvationWithout oil := ⟨fun h => climate (h oil region transport), degreeOfNeed⟩

/-- ST Suppl. 29.5. One apparent duplication (objection 1). -/
theorem blessing_in_use_excludes_an_additional_blessing_only_under_an_exclusivity_premise
    (E : Type)
    (rite : E)
    (consecratedInUse requiresPriorBlessing : E → Prop)
    (form : consecratedInUse rite)
    (onlyOne : ∀ x, consecratedInUse x → ¬ requiresPriorBlessing x)
    : ¬ requiresPriorBlessing rite := onlyOne rite form

/-- ST Suppl. 29.5. An inference from two sources (objection 2). -/
theorem natural_signification_and_instituted_efficacy_exclude_a_blessing_only_if_they_suffice_for_this_individual_matter
    (E : Type)
    (oil : E)
    (naturalSign hasInstitution requiresBlessing : E → Prop)
    (nature : naturalSign oil)
    (origin : hasInstitution oil)
    (sufficiency : ∀ x, naturalSign x → hasInstitution x → ¬ requiresBlessing x)
    : ¬ requiresBlessing oil := sufficiency oil nature origin

/-- ST Suppl. 29.5. Comparing more and less perfect sacraments (objection 3). -/
theorem baptisms_greater_perfection_would_remove_the_requirement_only_if_material_prerequisites_increase_with_perfection
    (E : Type)
    (baptism anointing : E)
    (greater : E → E → Prop)
    (priorBlessing : E → Prop)
    (degree : greater baptism anointing)
    (baptismalMatter : ¬ priorBlessing baptism)
    (monotone : ∀ x y, greater x y → priorBlessing y → priorBlessing x)
    : ¬ priorBlessing anointing := fun h => baptismalMatter (monotone baptism anointing degree h)

/-- ST Suppl. 29.5. The practice in other anointings (contrary argument 1). -/
theorem the_preconsecration_of_oil_follows_from_a_rule_for_the_class_of_sacramental_anointings
    (E : Type)
    (rite : E)
    (sacramentalAnointing requiresBlessedMatter : E → Prop)
    (kind : sacramentalAnointing rite)
    (analogousPractice : ∀ x, sacramentalAnointing x → requiresBlessedMatter x)
    : requiresBlessedMatter rite := analogousPractice rite kind

/-- ST Suppl. 29.5. Making and applying an instrument (reply 1). -/
theorem distinct_instrumental_stages_allow_blessing_in_preparation_and_blessing_in_operation
    (E : Type)
    (making applying : E)
    (receivesEfficacy : E → Prop)
    (distinctStages : making ≠ applying)
    (fabrication : receivesEfficacy making)
    (use : receivesEfficacy applying)
    : ¬ (∀ x y, receivesEfficacy x → receivesEfficacy y → x = y) := fun h => distinctStages (h making applying fabrication use)

/-- ST Suppl. 29.5. Applying an instituted efficacy (reply 2). -/
theorem divine_institution_can_ground_the_effect_while_blessing_applies_it_to_this_particular_matter
    (E F : Type)
    (rite : E)
    (oil : F)
    (efficacyByInstitution : E → Prop)
    (blessingOf appliesEfficacy : E → F → Prop)
    (origin : efficacyByInstitution rite)
    (blessing : blessingOf rite oil)
    (application : ∀ x y, efficacyByInstitution x → blessingOf x y → appliesEfficacy x y)
    : efficacyByInstitution rite ∧ appliesEfficacy rite oil := ⟨origin, application rite oil origin blessing⟩

/-- ST Suppl. 29.6. The priest’s power over Eucharistic matter (objection 1). -/
theorem a_priests_power_over_the_eucharistic_matter_transfers_only_if_consecrating_powers_follow_dignity_of_matter
    (E : Type)
    (eucharist oil : E)
    (higher : E → E → Prop)
    (priestConsecrates : E → Prop)
    (eucharisticPower : priestConsecrates eucharist)
    (dignity : higher eucharist oil)
    (transfer : ∀ x y, higher x y → priestConsecrates x → priestConsecrates y)
    : priestConsecrates oil := transfer eucharist oil dignity eucharisticPower

/-- ST Suppl. 29.6. Preparing matter for another art (objection 2). -/
theorem the_mechanical_arts_analogy_would_exclude_superior_preparation_for_a_lower_minister_if_it_applied_unchanged
    (E : Type)
    (bishop priest : E)
    (above preparesFor : E → E → Prop)
    (order : above bishop priest)
    (analogy : ∀ x y, above x y → ¬ preparesFor x y)
    : ¬ preparesFor bishop priest := analogy bishop priest order

/-- ST Suppl. 29.6. A common minister for preparing holy oils (contrary argument 1). -/
theorem episcopal_blessing_of_this_oil_follows_by_assimilating_it_to_other_sacramental_anointings
    (E : Type)
    (anointing : E)
    (anointingClass bishopBlessesMatter : E → Prop)
    (instanceOfKind : anointingClass anointing)
    (analogicalRule : ∀ x, anointingClass x → bishopBlessesMatter x)
    : bishopBlessesMatter anointing := analogicalRule anointing instanceOfKind

/-- ST Suppl. 29.6. The elements, the altar and the minister (reply 1). -/
theorem distinct_objects_of_consecration_allow_priestly_eucharistic_consecration_and_episcopal_preparation_to_coexist
    (E : Type)
    (eucharisticElements altar priest : E)
    (consecratedByPriest priorEpiscopalConsecration : E → Prop)
    (eucharist : consecratedByPriest eucharisticElements ∧ ¬ priorEpiscopalConsecration eucharisticElements)
    (prior : priorEpiscopalConsecration altar ∧ priorEpiscopalConsecration priest)
    : (∃ x, consecratedByPriest x ∧ ¬ priorEpiscopalConsecration x) ∧ (∃ x, priorEpiscopalConsecration x) := ⟨⟨eucharisticElements, eucharist⟩, ⟨altar, prior.1⟩⟩

/-- ST Suppl. 29.6. The matter as an instrumental cause (reply 2). -/
theorem a_material_that_acts_instrumentally_falls_under_the_order_of_efficient_causes_in_respect_of_its_power
    (E : Type)
    (oil : E)
    (instrumentOfDivineAction receivesFromHigher purelyPassive : E → Prop)
    (instrument : instrumentOfDivineAction oil)
    (source : ∀ x, instrumentOfDivineAction x → receivesFromHigher x)
    (agentAspect : ∀ x, instrumentOfDivineAction x → ¬ purelyPassive x)
    : receivesFromHigher oil ∧ ¬ purelyPassive oil := ⟨source oil instrument, agentAspect oil instrument⟩

end Aquinas.Supplement
