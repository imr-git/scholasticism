import Scholasticism.Aquinas.TertiaBaptismalReception

namespace Aquinas.Tertia

/-- ST III.72.1. Confirmation as spiritual maturity. -/
theorem growth_and_regeneration_supply_different_sacramental_ends
    (E F : Type)
    (baptism confirmation : E)
    (birth maturity : F)
    (endOf : E → F)
    (first : endOf baptism = birth)
    (second : endOf confirmation = maturity)
    (distinction : birth ≠ maturity)
    : baptism ≠ confirmation := fun h => distinction (first.symm.trans ((congrArg endOf h).trans second))

/-- ST III.72.2. The composite matter of chrism. -/
theorem oil_and_balsam_signify_different_features_of_spiritual_maturity
    (E : Type)
    (oil balsam chrism : E)
    (contributesTo : E → E → Prop)
    (signifiesAbundance signifiesFragrance : E → Prop)
    (oilPart : contributesTo oil chrism)
    (oilSign : signifiesAbundance oil)
    (balsamPart : contributesTo balsam chrism)
    (balsamSign : signifiesFragrance balsam)
    : (∃ x, contributesTo x chrism ∧ signifiesAbundance x) ∧ (∃ y, contributesTo y chrism ∧ signifiesFragrance y) := ⟨⟨oil, oilPart, oilSign⟩, ⟨balsam, balsamPart, balsamSign⟩⟩

/-- ST III.72.3. Blessing the chrism. -/
theorem a_material_whose_sanctification_is_mediated_requires_preparation_before_use
    (E : Type)
    (chrism : E)
    (requiresPriorBlessing readyForUse alreadyBlessed : E → Prop)
    (institution : requiresPriorBlessing chrism)
    (condition : ∀ x, requiresPriorBlessing x → readyForUse x → alreadyBlessed x)
    (unprepared : ¬ alreadyBlessed chrism)
    : ¬ readyForUse chrism := fun h => unprepared (condition chrism institution h)

/-- ST III.72.4. The wording of the historical form. -/
theorem the_form_of_confirmation_designates_the_source_the_recipient_and_the_sign
    (E : Type)
    (form : E)
    (invokesTrinity strengthensRecipient marksWithCross : E → Prop)
    (principal : invokesTrinity form)
    (effect : strengthensRecipient form)
    (sign : marksWithCross form)
    : ∃ x, invokesTrinity x ∧ strengthensRecipient x ∧ marksWithCross x := ⟨form, principal, effect, sign⟩

/-- ST III.72.5. The character of confirmation. -/
theorem a_power_for_public_confession_has_the_required_character_of_a_cultic_office
    (E : Type)
    (faithful : E)
    (publiclyConfesses deputedForCult marked : E → Prop)
    (witness : publiclyConfesses faithful)
    (office : ∀ x, publiclyConfesses x → deputedForCult x)
    (characterRule : ∀ x, deputedForCult x → marked x)
    : marked faithful := characterRule faithful (office faithful witness)

/-- ST III.72.6. Baptismal character as prerequisite. -/
theorem spiritual_maturity_presupposes_prior_spiritual_birth
    (E : Type)
    (person : E)
    (confirmed baptized : E → Prop)
    (order : ∀ x, confirmed x → baptized x)
    (noEntry : ¬ baptized person)
    : ¬ confirmed person := fun h => noEntry (order person h)

/-- ST III.72.7. The conferral of grace. -/
theorem the_sending_of_the_spirit_entails_sanctifying_grace_on_the_stated_account
    (E : Type)
    (recipient : E)
    (receivesSpiritToStrengthen hasSanctifyingGrace : E → Prop)
    (gift : receivesSpiritToStrengthen recipient)
    (mission : ∀ x, receivesSpiritToStrengthen x → hasSanctifyingGrace x)
    : hasSanctifyingGrace recipient := mission recipient gift

/-- ST III.72.8. Recipients at different ages. -/
theorem bodily_childhood_does_not_logically_exclude_spiritual_maturity
    (E : Type)
    (child : E)
    (physicallyMature spirituallyMature : E → Prop)
    (youth : ¬ physicallyMature child)
    (gift : spirituallyMature child)
    : ¬ (∀ x, spirituallyMature x → physicallyMature x) := fun h => youth (h child gift)

/-- ST III.72.9. The place of the sign. -/
theorem a_visible_mark_on_the_forehead_serves_a_public_profession
    (E : Type)
    (sign : E)
    (placedOpenly recallsCross supportsPublicConfession : E → Prop)
    (forehead : placedOpenly sign)
    (meaning : recallsCross sign)
    (use : ∀ x, placedOpenly x → recallsCross x → supportsPublicConfession x)
    : supportsPublicConfession sign := use sign forehead meaning

/-- ST III.72.10. Assistance at confirmation. -/
theorem training_for_an_unfamiliar_public_office_gives_a_reason_for_a_sponsor
    (E : Type)
    (confirmand : E)
    (entersNewContest needsTraining receivesSupport : E → Prop)
    (office : entersNewContest confirmand)
    (pedagogy : ∀ x, entersNewContest x → needsTraining x)
    (assistance : ∀ x, needsTraining x → receivesSupport x)
    : receivesSupport confirmand := assistance confirmand (pedagogy confirmand office)

/-- ST III.72.11. The episcopal minister. -/
theorem completion_of_an_initiatory_work_is_assigned_to_the_higher_office
    (E : Type)
    (confirmation : E)
    (completesInitiation belongsToHigherMinister : E → Prop)
    (completion : completesInitiation confirmation)
    (architecture : ∀ x, completesInitiation x → belongsToHigherMinister x)
    : belongsToHigherMinister confirmation := architecture confirmation completion

/-- ST III.72.12. The theological warrant offered for customary rites. -/
theorem the_rites_appropriateness_is_inferred_from_the_guidance_claim_for_the_church
    (E : Type)
    (rite : E)
    (churchObservance guidedInWorship fitting : E → Prop)
    (practice : churchObservance rite)
    (promise : ∀ x, churchObservance x → guidedInWorship x)
    (wisdom : ∀ x, guidedInWorship x → fitting x)
    : fitting rite := wisdom rite (promise rite practice)

/-- ST III.73.1. The Eucharist as spiritual food. -/
theorem spiritual_generation_and_growth_leave_a_distinct_office_of_nourishment
    (E : Type)
    (person : E)
    (livesSpiritually needsNourishment eucharisticOffice : E → Prop)
    (life : livesSpiritually person)
    (analogy : ∀ x, livesSpiritually x → needsNourishment x)
    (institution : ∀ x, needsNourishment x → eucharisticOffice x)
    : eucharisticOffice person := institution person (analogy person life)

/-- ST III.73.2. One sacrament under two species. -/
theorem food_and_drink_can_form_one_complete_meal_under_a_common_end
    (E F : Type)
    (food drink : E)
    (nourishment : F)
    (endOf : E → F)
    (first : endOf food = nourishment)
    (second : endOf drink = nourishment)
    (diverseMatter : food ≠ drink)
    : food ≠ drink ∧ endOf food = endOf drink := ⟨diverseMatter, first.trans second.symm⟩

/-- ST III.73.3. The Eucharist’s necessity and the desire for it. -/
theorem the_reality_signified_can_be_sought_when_actual_reception_is_unavailable
    (E : Type)
    (person : E)
    (desiresUnion actualCommunion obtainsReality : E → Prop)
    (desire : desiresUnion person)
    (absence : ¬ actualCommunion person)
    (participation : ∀ x, desiresUnion x → obtainsReality x)
    : obtainsReality person ∧ ¬ actualCommunion person := ⟨participation person desire, absence⟩

/-- ST III.73.4. Names drawn from sacrifice, communion and viaticum. -/
theorem different_names_of_one_sacrament_track_different_temporal_relations
    (E : Type)
    (rite : E)
    (recallsPassion expressesUnity anticipatesGlory : E → Prop)
    (past : recallsPassion rite)
    (present : expressesUnity rite)
    (future : anticipatesGlory rite)
    : ∃ x, recallsPassion x ∧ expressesUnity x ∧ anticipatesGlory x := ⟨rite, past, present, future⟩

/-- ST III.73.5. Institution at the last supper. -/
theorem a_final_gift_before_departure_can_strengthen_the_memory_of_its_content
    (E : Type)
    (gift : E)
    (givenAtDeparture recallsPassion fixesMemory : E → Prop)
    (supper : givenAtDeparture gift)
    (content : recallsPassion gift)
    (pedagogy : ∀ x, givenAtDeparture x → recallsPassion x → fixesMemory x)
    : fixesMemory gift := pedagogy gift supper content

/-- ST III.73.6. The Paschal lamb among earlier figures. -/
theorem the_pasch_can_figure_material_passional_and_nourishing_aspects_together
    (E : Type)
    (lamb : E)
    (figuresFood figuresPassion figuresDeliverance : E → Prop)
    (meal : figuresFood lamb)
    (sacrifice : figuresPassion lamb)
    (exit : figuresDeliverance lamb)
    : ∃ x, figuresFood x ∧ figuresPassion x ∧ figuresDeliverance x := ⟨lamb, meal, sacrifice, exit⟩

/-- ST III.74.1. Bread, wine and ecclesial unity. -/
theorem grains_and_grapes_offer_parallel_figures_of_many_formed_into_one
    (E F : Type)
    (grains grapes : E)
    (bread wine : F)
    (formedFrom : F → E → Prop)
    (loaf : formedFrom bread grains)
    (cup : formedFrom wine grapes)
    : (∃ x, formedFrom x grains) ∧ (∃ y, formedFrom y grapes) := ⟨⟨bread, loaf⟩, ⟨wine, cup⟩⟩

/-- ST III.74.2. Quantity and the number of communicants. -/
theorem a_material_quantity_proportioned_to_an_unspecified_number_of_recipients_has_no_fixed_universal_bound_from_that_number
    (E : Type)
    (first second : E)
    (suitableAmount : E → Nat)
    (variation : suitableAmount first ≠ suitableAmount second)
    : ¬ (∃ n, ∀ assembly, suitableAmount assembly = n) := by
  rintro ⟨n, fixed⟩
  exact variation ((fixed first).trans (fixed second).symm)

/-- ST III.74.3. Bread of wheat. -/
theorem a_loaf_of_another_grain_fails_the_specified_species_of_matter
    (E : Type)
    (loaf : E)
    (wheatBread properMatter : E → Prop)
    (otherGrain : ¬ wheatBread loaf)
    (determination : ∀ x, properMatter x → wheatBread x)
    : ¬ properMatter loaf := fun h => otherGrain (determination loaf h)

/-- ST III.74.4. Leavened and unleavened bread. -/
theorem leavening_custom_and_the_kind_of_bread_are_distinct_conditions
    (E : Type)
    (leavened unleavened : E)
    (wheatBread possibleMatter : E → Prop)
    (first : wheatBread leavened)
    (second : wheatBread unleavened)
    (genus : ∀ x, wheatBread x → possibleMatter x)
    : possibleMatter leavened ∧ possibleMatter unleavened := ⟨genus leavened first, genus unleavened second⟩

/-- ST III.74.5. Wine of the vine. -/
theorem the_source_restricts_wine_in_the_proper_sense_to_the_product_of_the_vine
    (E : Type)
    (drink : E)
    (fruitOfVine eucharisticWine : E → Prop)
    (nonvine : ¬ fruitOfVine drink)
    (matter : ∀ x, eucharisticWine x → fruitOfVine x)
    : ¬ eucharisticWine drink := fun h => nonvine (matter drink h)

/-- ST III.74.6. The water mixed with wine. -/
theorem mixed_water_can_signify_communion_with_the_people_and_the_passion
    (E : Type)
    (mixture : E)
    (signifiesPeople signifiesPassion : E → Prop)
    (people : signifiesPeople mixture)
    (side : signifiesPassion mixture)
    : ∃ x, signifiesPeople x ∧ signifiesPassion x := ⟨mixture, people, side⟩

/-- ST III.74.7. The status of admixed water. -/
theorem a_sign_of_participation_in_the_sacrament_need_not_be_constitutive_of_its_substance
    (E : Type)
    (water : E)
    (signifiesParticipants belongsToConstitution : E → Prop)
    (union : signifiesParticipants water)
    (additionalSign : ¬ belongsToConstitution water)
    : ¬ (∀ x, signifiesParticipants x → belongsToConstitution x) := fun h => additionalSign (h water union)

/-- ST III.74.8. The proportion of water. -/
theorem a_mixture_that_no_longer_has_the_species_of_wine_cannot_be_its_proper_matter
    (E : Type)
    (mixture : E)
    (remainsWine suitableMatter : E → Prop)
    (excess : ¬ remainsWine mixture)
    (determination : ∀ m, suitableMatter m → remainsWine m)
    : ¬ suitableMatter mixture := fun h => excess (determination mixture h)

end Aquinas.Tertia
