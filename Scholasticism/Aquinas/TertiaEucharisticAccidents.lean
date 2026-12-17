import Scholasticism.Aquinas.TertiaEucharisticPresence

namespace Aquinas.Tertia

/-- ST III.77.1. Accidents apart from the original substance. -/
theorem preservation_by_a_first_cause_need_not_require_the_ordinary_secondary_subject
    (E : Type)
    (species : E)
    (speciallySustained hasBeing inheresInBread : E → Prop)
    (divineCause : speciallySustained species)
    (efficacy : ∀ x, speciallySustained x → hasBeing x)
    (conversion : ¬ inheresInBread species)
    : hasBeing species ∧ ¬ inheresInBread species := ⟨efficacy species divineCause, conversion⟩

/-- ST III.77.2. Dimensive quantity and the other accidents. -/
theorem dimensive_quantity_supplies_a_created_support_for_other_remaining_qualities
    (E : Type)
    (color quantity : E)
    (inheresIn occupiesDeterminatePosition : E → E → Prop)
    (chromatic : inheresIn color quantity)
    (spatialization : ∀ x y, inheresIn x y → occupiesDeterminatePosition x y)
    : ∃ subject, inheresIn color subject ∧ occupiesDeterminatePosition color subject := ⟨quantity, chromatic, spatialization color quantity chromatic⟩

/-- ST III.77.3. The causal activity of the species. -/
theorem actual_remaining_qualities_can_act_on_an_external_recipient
    (E : Type)
    (quality recipient : E)
    (activeUpon : E → E → Prop)
    (existsActually fittedToAct : E → Prop)
    (reality : existsActually quality)
    (power : fittedToAct quality)
    (activity : ∀ x y, existsActually x → fittedToAct x → activeUpon x y)
    : activeUpon quality recipient := activity quality recipient reality power

/-- ST III.77.4. Corruption of the species. -/
theorem loss_of_the_kind_identifying_appearances_ends_their_sacramental_role
    (E : Type)
    (caseOfCorruption : E)
    (identifiesAsBread remainsConsecratedSpecies : E → Prop)
    (destroyed : ¬ identifiesAsBread caseOfCorruption)
    (limit : ∀ x, remainsConsecratedSpecies x → identifiesAsBread x)
    : ¬ remainsConsecratedSpecies caseOfCorruption := fun h => destroyed (limit caseOfCorruption h)

/-- ST III.77.5. The generation of something else. -/
theorem a_prior_miracle_can_establish_a_capacity_for_later_generation
    (E : Type)
    (quantity : E)
    (sustainedAsSubstitute enablesGeneration requiresFreshMiracle : E → Prop)
    (firstMiracle : sustainedAsSubstitute quantity)
    (capacity : ∀ x, sustainedAsSubstitute x → enablesGeneration x)
    (sufficiency : ∀ x, sustainedAsSubstitute x → ¬ requiresFreshMiracle x)
    : enablesGeneration quantity ∧ ¬ requiresFreshMiracle quantity := ⟨capacity quantity firstMiracle, sufficiency quantity firstMiracle⟩

/-- ST III.77.6. Whether the species nourish. -/
theorem conversion_into_the_substance_of_the_eater_supplies_the_definition_of_nourishment
    (E : Type)
    (species eater : E)
    (assimilatedInto nourishes : E → E → Prop)
    (change : assimilatedInto species eater)
    (nutrition : ∀ x y, assimilatedInto x y → nourishes x y)
    : nourishes species eater := nutrition species eater change

/-- ST III.77.7. What is broken. -/
theorem a_fraction_of_the_dimensive_species_does_not_entail_a_fracture_of_christ
    (E : Type)
    (species body : E)
    (fractured : E → Prop)
    (breaking : fractured species)
    (intact : ¬ fractured body)
    : species ≠ body := fun h => intact (h ▸ breaking)

/-- ST III.77.8. Admixture after consecration. -/
theorem loss_of_wine_species_in_one_portion_need_not_affect_another_portion
    (E : Type)
    (changed untouched : E)
    (wineSpecies remainsPresence : E → Prop)
    (admixture : ¬ wineSpecies changed)
    (localIntegrity : wineSpecies untouched)
    (criterion : ∀ p, remainsPresence p ↔ wineSpecies p)
    : ¬ remainsPresence changed ∧ remainsPresence untouched := ⟨fun h => admixture ((criterion changed).mp h), (criterion untouched).mpr localIntegrity⟩

/-- ST III.78.1. The form as Christ’s words. -/
theorem speaking_in_christs_person_distinguishes_the_ministers_role_from_the_efficient_source
    (E : Type)
    (priest christ : E)
    (speaksInPersonOf institutesForm : E → E → Prop)
    (words : E)
    (ministry : speaksInPersonOf priest christ)
    (institution : institutesForm christ words)
    : ∃ x, speaksInPersonOf priest x ∧ institutesForm x words := ⟨christ, ministry, institution⟩

/-- ST III.78.2. The form over the bread. -/
theorem the_form_can_designate_a_present_substantial_terminus_without_naming_bread_as_its_subject
    (E : Type)
    (words : E)
    (designatesBody namesBreadAsSubject : E → Prop)
    (terminus : designatesBody words)
    (demonstrative : ¬ namesBreadAsSubject words)
    : ¬ (∀ x, designatesBody x → namesBreadAsSubject x) := fun h => demonstrative (h words terminus)

/-- ST III.78.3. The form over the chalice. -/
theorem the_additional_words_describe_the_blood_as_poured_out_for_saving_effects
    (E : Type)
    (formula : E)
    (namesBlood signifiesPassion namesRemission : E → Prop)
    (substance : namesBlood formula)
    (pouring : signifiesPassion formula)
    (effect : namesRemission formula)
    : ∃ x, namesBlood x ∧ signifiesPassion x ∧ namesRemission x := ⟨formula, substance, pouring, effect⟩

/-- ST III.78.4. The efficacy of the consecratory words. -/
theorem words_can_have_instrumental_efficacy_when_the_power_is_received_from_christ
    (E : Type)
    (ministerialWords : E)
    (utteredInChristsPerson receivesPower instrumentallyEffective : E → Prop)
    (minister : utteredInChristsPerson ministerialWords)
    (derivation : ∀ x, utteredInChristsPerson x → receivesPower x)
    (instrument : ∀ x, receivesPower x → instrumentallyEffective x)
    : instrumentallyEffective ministerialWords := instrument ministerialWords (derivation ministerialWords minister)

/-- ST III.78.5. The truth of the utterance. -/
theorem a_demonstrative_can_refer_to_the_contents_under_species_without_predicating_independent_bread
    (E F : Type)
    (before after : E)
    (contents : E → F)
    (bread body : F)
    (prior : contents before = bread)
    (effect : contents after = body)
    (different : bread ≠ body)
    : contents before ≠ contents after := fun h => different (prior.symm.trans (h.trans effect))

/-- ST III.78.6. Successive completion of the forms. -/
theorem the_effect_of_the_first_complete_form_does_not_await_completion_of_the_second
    (E : Type)
    (instant : E)
    (bodyFormComplete bloodFormComplete bodyPresent : E → Prop)
    (first : bodyFormComplete instant)
    (secondPending : ¬ bloodFormComplete instant)
    (efficacy : ∀ t, bodyFormComplete t → bodyPresent t)
    : bodyPresent instant ∧ ¬ bloodFormComplete instant := ⟨efficacy instant first, secondPending⟩

/-- ST III.79.1. The gift of grace. -/
theorem the_proper_effect_of_spiritual_nourishment_presupposes_grace
    (E : Type)
    (recipient : E)
    (spirituallyNourished hasCharity hasGrace : E → Prop)
    (food : spirituallyNourished recipient)
    (union : ∀ x, spirituallyNourished x → hasCharity x)
    (principle : ∀ x, hasCharity x → hasGrace x)
    : hasGrace recipient := principle recipient (union recipient food)

/-- ST III.79.2. The Eucharist and future glory. -/
theorem an_earnest_of_glory_can_be_received_before_its_full_possession
    (E : Type)
    (recipient : E)
    (hasPledge presentlyImmortal orderedToGlory : E → Prop)
    (pledge : hasPledge recipient)
    (hereAndNow : ¬ presentlyImmortal recipient)
    (finality : ∀ x, hasPledge x → orderedToGlory x)
    : orderedToGlory recipient ∧ ¬ presentlyImmortal recipient := ⟨finality recipient pledge, hereAndNow⟩

/-- ST III.79.3. Mortal fault and a recipient’s disposition. -/
theorem a_forgotten_fault_and_an_attachment_to_recognized_fault_are_distinct_cases
    (E : Type)
    (person : E)
    (unawareOfFault freelyAttached approachesDevoutly perfectedContrition : E → Prop)
    (ignorance : unawareOfFault person)
    (devotion : approachesDevoutly person)
    (disposition : ∀ x, unawareOfFault x → approachesDevoutly x → ¬ freelyAttached x ∧ perfectedContrition x)
    : ¬ freelyAttached person ∧ perfectedContrition person := disposition person ignorance devotion

/-- ST III.79.4. The remission of venial faults. -/
theorem food_restoring_charity_can_remedy_a_defect_comparable_to_daily_loss
    (E : Type)
    (person : E)
    (refreshesCharity repairsDailyFailings : E → Prop)
    (nourishment : refreshesCharity person)
    (analogy : ∀ x, refreshesCharity x → repairsDailyFailings x)
    : repairsDailyFailings person := analogy person nourishment

/-- ST III.79.5. Sacrament, sacrifice and satisfaction. -/
theorem an_offering_of_sufficient_worth_need_not_cancel_an_entire_debt_in_each_recipient
    (intrinsicWorth debt appropriated : Nat)
    (sufficiency : debt ≤ intrinsicWorth)
    (limitedDisposition : appropriated < debt)
    : debt ≤ intrinsicWorth ∧ appropriated ≠ debt := ⟨sufficiency, Nat.ne_of_lt limitedDisposition⟩

/-- ST III.79.6. Preservation from future faults. -/
theorem spiritual_strength_can_protect_against_future_sin_without_implying_impeccability
    (E : Type)
    (person : E)
    (fortified receivesPreventiveHelp canStillFall : E → Prop)
    (food : fortified person)
    (protection : ∀ x, fortified x → receivesPreventiveHelp x)
    (freedom : canStillFall person)
    : receivesPreventiveHelp person ∧ canStillFall person := ⟨protection person food, freedom⟩

/-- ST III.79.7. Those who receive and those for whom one offers. -/
theorem the_recipient_of_a_sacrament_and_the_beneficiary_of_an_offering_can_differ
    (E : Type)
    (celebrant beneficiary : E)
    (receives offeredFor : E → Prop)
    (first : receives celebrant)
    (second : offeredFor beneficiary)
    (absence : ¬ receives beneficiary)
    : (∃ x, receives x) ∧ (∃ y, offeredFor y ∧ ¬ receives y) := ⟨⟨celebrant, first⟩, ⟨beneficiary, second, absence⟩⟩

/-- ST III.79.8. Two levels of effect. -/
theorem distraction_can_impede_actual_fervor_without_removing_habitual_charity
    (E : Type)
    (person : E)
    (distracted ferventAct increasesHabitualCharity : E → Prop)
    (disturbance : distracted person)
    (limit : ∀ x, distracted x → ¬ ferventAct x)
    (grace : increasesHabitualCharity person)
    : ¬ ferventAct person ∧ increasesHabitualCharity person := ⟨limit person disturbance, grace⟩

end Aquinas.Tertia
