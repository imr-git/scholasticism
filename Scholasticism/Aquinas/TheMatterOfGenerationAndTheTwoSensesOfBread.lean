import Scholasticism.Lombard.EucharisticSignsAndParticipationArguments
import Scholasticism.Aquinas.ActingUnderANewConditionAndTheLossOfTheSign

namespace Aquinas.TheMatterOfGenerationAndTheTwoSensesOfBread

/-- III.77.5, arg. 1. The objection admits creation from nothing but denies generation without matter. Christ’s incorruptible body cannot be that matter. -/
theorem the_absence_of_corruptible_matter_rules_out_generation_if_no_other_bearer_can_fill_its_role
    {E : Type}
    (body : E)
    (present corruptible source : E → Prop)
    (available : ∀ x, present x → x = body)
    (integrity : ¬ corruptible body)
    (requirement : ∀ x, source x → present x ∧ corruptible x) :
    ¬ (∃ x, source x) := by
  rintro ⟨x,h⟩
  have hs := requirement _ h
  exact integrity ((available _ hs.1) ▸ hs.2)

/-- III.77.5, ad 1. Aquinas grants that the former matter is absent. He treats quantity as a substitute first subject. The earlier consecration, on this account, supplies the requisite power. -/
theorem an_assigned_material_role_can_support_generation_even_where_the_original_matter_is_absent
    {E : Type}
    (quantity : E)
    (substituted generation fresh : E → Prop)
    (consecration : substituted quantity)
    (capacity : ∀ x, substituted x → generation x)
    (once : ∀ x, substituted x → ¬ fresh x) :
    generation quantity ∧ ¬ fresh quantity := Aquinas.Tertia.a_prior_miracle_can_establish_a_capacity_for_later_generation E quantity substituted generation fresh consecration capacity once

/-- III.77.5, arg. 2. The objection appeals to the inability to produce a line from whiteness. It treats sameness of genus as necessary for all production from a prior thing. -/
theorem the_difference_between_the_categories_of_substance_and_accident_excludes_generation_only_under_a_same_genus_rule
    {E G : Type}
    (species product : E)
    (genus : E → G)
    (generatedFrom : E → E → Prop)
    (different : genus species ≠ genus product)
    (rule : ∀ x y, generatedFrom x y → genus x = genus y) :
    ¬ generatedFrom species product := fun h => different (rule _ _ h)

/-- III.77.5, ad 2. Aquinas retains the classification of the species among accidents and attributes the operative force of substance to it. These are distinct criteria of comparison. -/
theorem sharing_an_assigned_power_can_cross_a_categorical_difference_without_identifying_the_categories
    {E K P : Type}
    (quantity matter : E)
    (category : E → K)
    (competence : E → P)
    (distinctKinds : category quantity ≠ category matter)
    (assigned : competence quantity = competence matter) :
    competence quantity = competence matter ∧ ¬ (∀ x y, competence x = competence y → category x = category y) := ⟨assigned,fun h => distinctKinds (h _ _ assigned)⟩

/-- III.77.5, arg. 3. The objection says the generated substance must have accidents. It also assumes the same single source cannot account for both the generated substance and its dimensions. -/
theorem the_two_products_objection_treats_substance_and_dimension_as_rival_outputs_of_a_single_capability
    (generated dimensional generatesBoth : Prop)
    (embodied : generated → dimensional)
    (joint : generated → dimensional → generatesBoth)
    (exclusive : ¬ generatesBoth) :
    ¬ generated := fun h => exclusive (joint h (embodied h))

/-- III.77.5, ad 3. For Aquinas dimensive quantity retains its own quantitative nature and gains a capacity proper to substance. Differently grounded effects do not require two numerically distinct recipients. -/
theorem one_recipient_with_two_distinct_powers_can_account_for_the_substance_and_dimensionality_of_the_result
    {E P : Type}
    (quantity : E)
    (naturalDimension suppliedMatterPower : P)
    (has : E → P → Prop)
    (retained : has quantity naturalDimension)
    (acquired : has quantity suppliedMatterPower)
    (difference : naturalDimension ≠ suppliedMatterPower) :
    ∃ x p q, has x p ∧ has x q ∧ p ≠ q := ⟨quantity,naturalDimension,suppliedMatterPower,retained,acquired,difference⟩

/-- III.77.5, s. c.. Aquinas adduces ash among the examples. Observation of a successor distinguishes this event from a total absence of any sensible result. The testimony alone does not select a theory of the bearer. -/
theorem seeing_ash_after_the_loss_of_the_earlier_appearance_supplies_evidence_for_a_sensible_successor
    {E : Type}
    (ash : E)
    (sensible successor : E → Prop)
    (sensation : sensible ash)
    (sequence : successor ash) :
    ¬ (∀ x, sensible x → ¬ successor x) := fun h => h _ sensation sequence

/-- III.77.5, co.. Aquinas tests the proposed return of the original bread both while the consecrated species last and after they cease. In the former case the body is present and excludes coexistence. In the latter the returning bread would lack its own accidents. He separately considers freshly created matter and prefers the capacity conferred at consecration. -/
theorem there_is_no_stage_for_the_return_of_the_original_bread_if_its_presence_excludes_the_sign_and_its_existence_requires_its_own_appearances
    {T : Type}
    (species body bread : T → Prop)
    (continuance : ∀ t, species t → body t)
    (incompatibility : ∀ t, body t → ¬ bread t)
    (properAccidents : ∀ t, bread t → species t) :
    ¬ (∃ t, bread t) := by
  rintro ⟨t,h⟩
  exact incompatibility _ (continuance _ (properAccidents _ h)) h

/-- III.77.6, arg. 1. The objector applies the words about the bread of eternal life to the sensible species, then invokes bodily assimilation as necessary for nutrition. -/
theorem the_ambrosian_saying_would_exclude_bodily_nourishment_if_the_same_bread_were_meant_throughout
    {E : Type}
    (mystical species : E)
    (entersBody nourishes : E → Prop)
    (reading : ¬ entersBody mystical)
    (identifies : mystical = species)
    (criterion : ∀ x, nourishes x → entersBody x) :
    ¬ nourishes species := fun h => reading (identifies ▸ criterion _ h)

/-- III.77.6, ad 1. In Lombard IV.8 c.6 the appearances retain the names of the things previously there. Aquinas also applies bread to Christ as the giver of life. The loss of the original substance and the nonassimilation of Christ are different negative claims. -/
theorem the_retained_name_of_the_appearance_and_the_title_of_christ_as_living_bread_leave_ambroses_negative_claim_with_its_own_referent
    {E S : Type}
    (loaf cup : E)
    (bread wine christ : S)
    (formerly named : E → S → Prop)
    (remains calledBread assimilated spirituallyFeeds : S → Prop)
    (former : formerly loaf bread ∧ formerly cup wine)
    (retention : ∀ x s, formerly x s → named x s)
    (conversion : ¬ remains bread ∧ ¬ remains wine)
    (livingBread : calledBread christ ∧ spirituallyFeeds christ)
    (ambrose : ¬ assimilated christ) :
    (named loaf bread ∧ ¬ remains bread) ∧ (calledBread christ ∧ spirituallyFeeds christ ∧ ¬ assimilated christ) ∧ ¬ (∀ x s, named x s → remains s) := by
  have names := Lombard.the_names_of_bread_and_wine_can_remain_with_the_appearances_after_the_named_substances_have_ceased_to_remain loaf cup bread wine formerly named remains former retention conversion
  exact ⟨names.1,⟨livingBread.1,livingBread.2,ambrose⟩,names.2.2⟩

/-- III.77.6, arg. 2. The objector generalizes from the things of which the body consists to the things which can become constituents of the body. -/
theorem what_does_not_already_constitute_the_eater_could_not_nourish_if_nutrition_required_prior_identity_of_the_material
    {E : Type}
    (species : E)
    (alreadyConstituent nourishes : E → Prop)
    (accident : ¬ alreadyConstituent species)
    (necessity : ∀ x, nourishes x → alreadyConstituent x) :
    ¬ nourishes species := fun h => accident (necessity _ h)

/-- III.77.6, ad 2. The reply applies the generation result to acquisition of the eater’s substance. Identity at the end of assimilation is compatible with a difference at the beginning. -/
theorem acquiring_the_form_of_the_eater_allows_food_to_become_a_constituent_that_it_was_not_before
    {T E : Type}
    (before after : T)
    (food : E)
    (constituent assimilated : T → E → Prop)
    (initial : ¬ constituent before food)
    (changed : assimilated after food)
    (assimilation : ∀ t x, assimilated t x → constituent t x) :
    constituent after food ∧ ¬ constituent before food ∧ before ≠ after := by
  have finalState := assimilation _ _ changed
  exact ⟨finalState,initial,fun h => initial (h.symm ▸ finalState)⟩

/-- III.77.6, arg. 3. The Aristotelian distinction between nourishing as substance and increasing as quantity grounds the objection if being a substance is essential for every exercise of the nutritive power. -/
theorem a_substance_only_rule_for_nutrition_would_leave_an_accident_with_no_nutritive_power
    {E : Type}
    (sign : E)
    (isSubstance canNourish : E → Prop)
    (category : ¬ isSubstance sign)
    (requirement : ∀ x, canNourish x → isSubstance x) :
    ¬ canNourish sign := fun h => category (requirement _ h)

/-- III.77.6, ad 3. Aquinas invokes the prior distinction between category and assigned power. Under the nutritive-power rule the exception is an instance of nutrition with the original category intact. -/
theorem the_power_assigned_to_the_species_can_explain_nutrition_without_reclassifying_the_species_as_substance
    {E : Type}
    (species : E)
    (powerOfSubstance isSubstance canNourish : E → Prop)
    (power : powerOfSubstance species)
    (category : ¬ isSubstance species)
    (operation : ∀ x, powerOfSubstance x → canNourish x) :
    canNourish species ∧ ¬ (∀ x, canNourish x → isSubstance x) := ⟨operation _ power,fun h => category (h _ (operation _ power))⟩

/-- III.77.6, s. c.. Paul contrasts the hungry and those who have drunk to excess. The gloss adds that the rich recovered their offerings after consecration. That identification is needed to apply the evidence to the sacramental species. -/
theorem the_pauline_argument_about_the_species_depends_on_identifying_the_drink_in_question_as_the_consecrated_offering
    {D : Type}
    (cup : D)
    (consecrated bodilyEffect nutritive : D → Prop)
    (gloss : consecrated cup)
    (testimony : bodilyEffect cup)
    (physiologicalPremise : ∀ x, bodilyEffect x → nutritive x) :
    ∃ x, consecrated x ∧ nutritive x := ⟨cup,gloss,physiologicalPremise _ testimony⟩

/-- III.77.6, co.. The crucial premise extends capacity for generation to this kind of substance. The definition of nutrition then applies to the food converted into the eater. This establishes capacity on the article’s account rather than an assertion about every reception. -/
theorem the_earlier_capacity_for_generation_supports_aquinas_account_of_nutrition_when_it_extends_to_the_substance_of_the_eater
    {E : Type}
    (species eater : E)
    (assimilates nourishes : E → E → Prop)
    (canGenerateFoodTissue : E → Prop)
    (generation : canGenerateFoodTissue species)
    (application : ∀ x, canGenerateFoodTissue x → assimilates x eater)
    (nutrition : ∀ x y, assimilates x y → nourishes x y) :
    nourishes species eater := Aquinas.Tertia.conversion_into_the_substance_of_the_eater_supplies_the_definition_of_nourishment E species eater assimilates nourishes (application _ generation) nutrition

end Aquinas.TheMatterOfGenerationAndTheTwoSensesOfBread
