import Scholasticism.Aquinas.PromisesAdministrationAndTheUseOfOfferingsDisputed

namespace Aquinas.PriorClaimsAndTheMeasuresOfFirstFruitsDisputed

/-- II-II.86.3, arg. 1. The objection distinguishes possession recognized by civil law from the restriction in Deuteronomy 23. The example supplies a case under different criteria of ownership and offering. -/
theorem the_deuteronomic_exclusion_challenges_an_inference_from_civil_possession_to_ritual_eligibility
    {G : Type}
    (civilTitle eligibleUnderPrecept : G → Prop)
    (earnings : G)
    (title : civilTitle earnings)
    (deuteronomy : ¬ eligibleUnderPrecept earnings) :
    ¬ (∀ g, civilTitle g → eligibleUnderPrecept g) := fun h => deuteronomy (h earnings title)

/-- II-II.86.3, arg. 2. The objector points to the just sale of a dog and the separate Deuteronomic rule about its price. Commercial title and liturgical use can differ. -/
theorem a_just_sale_can_confer_title_even_where_a_ritual_rule_restricts_the_use_of_the_price
    {G : Type}
    (fromJustSale lawfulTitle mayOfferUnderOldRule : G → Prop)
    (price : G)
    (sale : fromJustSale price)
    (transfer : ∀ g, fromJustSale g → lawfulTitle g)
    (prohibition : ¬ mayOfferUnderOldRule price) :
    lawfulTitle price ∧ ¬ mayOfferUnderOldRule price := ⟨transfer price sale, prohibition⟩

/-- II-II.86.3, arg. 3. The objection cites Malachi 1 on an animal judged unsuitable for the specified offering. Its significance concerns suitability for the ritual use. -/
theorem malachis_example_distinguishes_possession_of_an_animal_from_its_ritual_fitness
    {G : Type}
    (lawfullyOwned meetsRitualCondition admissibleForRite : G → Prop)
    (animal : G)
    (possession : lawfullyOwned animal)
    (conditionMissing : ¬ meetsRitualCondition animal)
    (rule : ∀ g, admissibleForRite g → meetsRitualCondition g) :
    lawfullyOwned animal ∧ ¬ admissibleForRite animal := ⟨possession, fun h => conditionMissing (rule animal h)⟩

/-- II-II.86.3, s. c.. The contrary uses Proverbs 3 on honoring God from one’s substance. Lawful title supplies the membership premise for this description. -/
theorem proverbs_invites_honor_from_ones_own_possessions_under_the_description_of_substance
    {G : Type}
    (lawfullyPossessed partOfOwnSubstance inScopeOfProverb : G → Prop)
    (good : G)
    (title : lawfullyPossessed good)
    (ownership : ∀ g, lawfullyPossessed g → partOfOwnSubstance g)
    (proverb : ∀ g, partOfOwnSubstance g → inScopeOfProverb g) :
    inScopeOfProverb good := proverb good (ownership good title)

/-- II-II.86.3, ad 1. The reply gives two different reasons for declining a particular offering. In the later Christian account Aquinas emphasizes perceived endorsement, so ending the earlier ritual rule would not settle that question. -/
theorem aquinas_distinguishes_a_former_ritual_ground_from_a_later_concern_about_public_approval_of_wrongdoing
    {G : Type}
    (currentRitualBar wouldSuggestApproval declineOnThatGround : G → Prop)
    (earnings : G)
    (earlierRuleEnded : ¬ currentRitualBar earnings)
    (appearance : wouldSuggestApproval earnings)
    (scandal : ∀ g, wouldSuggestApproval g → declineOnThatGround g) :
    declineOnThatGround earnings ∧ ¬ currentRitualBar earnings := ⟨scandal earnings appearance, earlierRuleEnded⟩

/-- II-II.86.3, ad 2. Aquinas contrasts the special prohibition with the redemption of some other animals under Leviticus. An allowed redemption defeats a uniform inference from the old category. -/
theorem the_special_rule_about_the_price_of_a_dog_does_not_generalize_to_every_animal_classed_as_unclean
    {A : Type}
    (classedUnclean redeemable : A → Prop)
    (otherAnimal : A)
    (classification : classedUnclean otherAnimal)
    (leviticus : redeemable otherAnimal) :
    ¬ (∀ a, classedUnclean a → ¬ redeemable a) := fun h => h otherAnimal classification leviticus

/-- II-II.86.3, ad 3. The reply gives three relevant grounds in Malachi, ritual fitness, contempt and failure to fulfill a prior vow. The promise fixes what must be delivered in the last case. -/
theorem a_prior_vow_can_make_an_otherwise_owned_substitute_inadequate_to_the_actual_obligation
    {G : Type}
    (owned meetsVow maySubstituteForVowedGift : G → Prop)
    (substitute : G)
    (title : owned substitute)
    (lesserGift : ¬ meetsVow substitute)
    (obligation : ∀ g, maySubstituteForVowedGift g → meetsVow g) :
    owned substitute ∧ ¬ maySubstituteForVowedGift substitute := ⟨title, fun h => lesserGift (obligation substitute h)⟩

/-- II-II.86.4, arg. 1. The objector invokes the sign in Exodus 13 and the cessation of ceremonial precepts. The inference requires treating the whole obligation of first fruits as belonging to that class. -/
theorem the_objection_from_the_firstborn_depends_on_classifying_the_first_fruits_duty_as_wholly_ceremonial
    {R : Type}
    (solelyCeremonial bindingInNewLaw : R → Prop)
    (firstFruitsRule : R)
    (classification : solelyCeremonial firstFruitsRule)
    (cessation : ∀ r, solelyCeremonial r → ¬ bindingInNewLaw r) :
    ¬ bindingInNewLaw firstFruitsRule := cessation firstFruitsRule classification

/-- II-II.86.4, arg. 2. The objection reads Deuteronomy 26 in relation to the sworn gift of land. Restricting all first-fruits obligations requires this past grant to be their only ground. -/
theorem the_objection_from_the_gift_of_the_land_restricts_the_profession_to_its_historical_beneficiaries
    {P : Type}
    (receivedPromisedLand owesFirstFruits : P → Prop)
    (otherPeople : P)
    (otherHistory : ¬ receivedPromisedLand otherPeople)
    (soleGround : ∀ p, owesFirstFruits p → receivedPromisedLand p) :
    ¬ owesFirstFruits otherPeople := fun h => otherHistory (soleGround otherPeople h)

/-- II-II.86.4, arg. 3. The objector does not find an exact fraction in either law. This absence rules out an obligation only if a determinate written rate is required for every binding obligation. -/
theorem the_objection_from_an_unspecified_quantity_requires_an_exact_rate_for_any_binding_obligation
    {R : Type}
    (exactRateWritten generalDuty : R → Prop)
    (firstFruits : R)
    (unspecified : ¬ exactRateWritten firstFruits)
    (principle : ∀ r, generalDuty r → exactRateWritten r) :
    ¬ generalDuty firstFruits := fun h => unspecified (principle firstFruits h)

/-- II-II.86.4, s. c.. Aquinas cites a canonical text concerning tithes and first fruits as a due to priests. Applied to first fruits this gives the claim in the historical legal framework cited. -/
theorem the_canonical_authority_cited_in_the_contrary_associates_first_fruits_with_ministerial_support
    {G : Type}
    (listedInCanon assignedToMinisters : G → Prop)
    (firstFruits : G)
    (textual : listedInCanon firstFruits)
    (canonicalRule : ∀ g, listedInCanon g → assignedToMinisters g) :
    assignedToMinisters firstFruits := canonicalRule firstFruits textual

/-- II-II.86.4, ad 1. Aquinas distinguishes the retrospective profession of gratitude from ceremonial signs of future things. The earlier signification theorem identifies the harvest offering as an acknowledgment. -/
theorem gratitude_for_a_benefit_already_received_has_a_different_temporal_object_from_a_sign_of_a_future_event
    {G : Type}
    (chosenFirstFruit offeredInThanks acknowledgesGift : G → Prop)
    (harvest : G)
    (selection : chosenFirstFruit harvest)
    (institution : ∀ g, chosenFirstFruit g → offeredInThanks g)
    (meaning : ∀ g, offeredInThanks g → acknowledgesGift g) :
    acknowledgesGift harvest := Aquinas.OfferingsAndFirstFruits.first_fruits_particularize_the_acknowledgment_of_a_received_good chosenFirstFruit offeredInThanks acknowledgesGift harvest selection institution meaning

/-- II-II.86.4, ad 2. The reply distinguishes the past gift of the promised land from the gift of fruit common to others. A community outside the first relation can still participate in the second. -/
theorem gratitude_for_the_harvest_extends_beyond_the_recipients_of_the_particular_promise_of_land
    {P : Type}
    (receivedPromisedLand receivesProduce hasGroundForThanks : P → Prop)
    (otherCommunity : P)
    (differentHistory : ¬ receivedPromisedLand otherCommunity)
    (fruit : receivesProduce otherCommunity)
    (commonGift : ∀ p, receivesProduce p → hasGroundForThanks p) :
    hasGroundForThanks otherCommunity ∧ ¬ receivedPromisedLand otherCommunity := ⟨commonGift otherCommunity fruit, differentHistory⟩

/-- II-II.86.4, ad 3. Jerome's reported fractions are illustrated on 120 units. -/
theorem the_two_traditional_bounds_give_two_and_three_units_in_a_harvest_of_one_hundred_twenty :
    (120 : Nat) / 60 = 2 ∧ (120 : Nat) / 40 = 3 ∧ (120 : Nat) / 60 < 120 / 40 := by decide

end Aquinas.PriorClaimsAndTheMeasuresOfFirstFruitsDisputed
