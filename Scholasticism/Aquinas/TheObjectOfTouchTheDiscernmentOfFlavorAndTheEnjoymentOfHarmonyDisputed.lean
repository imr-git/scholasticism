import Scholasticism.Aquinas.MoralDelight
import Scholasticism.Aquinas.NaturalInclinationCompleteTemperanceAndThePrimaryPassionsOfModerationDisputed

namespace Aquinas.TheObjectOfTouchTheDiscernmentOfFlavorAndTheEnjoymentOfHarmonyDisputed

/-- II-II.141.4, arg. 1. The objector invokes Augustine and 1 Timothy 6 on attachments including wealth and reputation. An attraction drawing attention away from divine law warrants moderation in the general sense. Making it a principal object of the special virtue requires a further inclusion. -/
theorem augustines_warning_about_varied_attractions_proves_a_broad_need_for_moderation_but_requires_a_further_premise_to_fix_the_special_matter
    {A : Type}
    (drawsFromLaw requiresMeasure belongsToSpecialMatter : A → Prop)
    (wealth : A)
    (attachment : drawsFromLaw wealth)
    (norm : ∀ a, drawsFromLaw a → requiresMeasure a)
    (transfer : ∀ a, requiresMeasure a → belongsToSpecialMatter a) :
    belongsToSpecialMatter wealth := transfer wealth (norm wealth attachment)

/-- II-II.141.4, arg. 2. The objection cites a claim of honor commensurate with modest desert. This is a use of measured in public recognition. It does not establish that the specific passion of touch is present. -/
theorem aristotles_description_of_the_person_seeking_modest_honor_uses_a_sense_of_measured_which_can_leave_tactile_pleasure_out
    {A : Type}
    (measuredExternalClaim tactilePleasure : A → Prop)
    (modestHonor : A)
    (aristotle : measuredExternalClaim modestHonor)
    (object : ¬ tactilePleasure modestHonor) :
    ¬ (∀ a, measuredExternalClaim a → tactilePleasure a) := fun h => object (h modestHonor aristotle)

/-- II-II.141.4, arg. 3. The objector treats every sensory pleasure as a common genus. The earlier distinction between the senses’ priority for knowledge and for preservation shows why the standard of comparison must be specified. -/
theorem belonging_to_one_sensory_genus_gives_equal_priority_only_when_no_relevant_formal_differences_are_allowed
    {F R : Type}
    (preferred : R → F → F → Prop)
    (sight touch : F)
    (knowledge preservation : R)
    (cognition : preferred knowledge sight touch)
    (utility : preferred preservation touch sight)
    (strictOrder : ∀ r x y, preferred r x y → ¬ preferred r y x) :
    knowledge ≠ preservation := Aquinas.MoralDelight.sight_and_touch_under_distinct_aspects preferred sight touch knowledge preservation cognition utility strictOrder

/-- II-II.141.4, arg. 4. The objection cites the promise of knowing good and evil in Genesis 3. Its transfer to the primary matter of this virtue would identify a choice judged disordered in that context with the immediate sensory attraction under comparison. -/
theorem the_example_of_knowledge_in_genesis_can_identify_a_disordered_choice_of_knowledge_without_making_intellectual_delight_the_strongest_sensory_attraction
    {A : Type}
    (chosenOutOfOrder greatestSensoryPull specialMatter : A → Prop)
    (pursuitOfKnowledge : A)
    (narrative : chosenOutOfOrder pursuitOfKnowledge)
    (transfer : ∀ a, chosenOutOfOrder a → greatestSensoryPull a)
    (condition : ∀ a, greatestSensoryPull a → specialMatter a) :
    specialMatter pursuitOfKnowledge := condition pursuitOfKnowledge (transfer pursuitOfKnowledge narrative)

/-- II-II.141.4, arg. 5. The objection points to games. One tactile pastime outside the relevant class shows why a universal converse from touching to principal matter cannot follow. -/
theorem a_tactile_game_outside_the_relevant_use_refutes_an_unrestricted_identification_of_touch_with_temperances_matter
    {A : Type}
    (tactile principalMatter : A → Prop)
    (pastime : A)
    (contact : tactile pastime)
    (differentUse : ¬ principalMatter pastime) :
    ¬ (∀ a, tactile a → principalMatter a) := fun h => differentUse (h pastime contact)

/-- II-II.141.4, s. c.. Aquinas explains the citation from Ethics 3 through the characteristic operations of nourishment and generation. Under his Aristotelian account the enjoyment attached to an operation sustaining the individual illustrates the argument for priority of touch. -/
theorem aristotles_reference_to_touch_is_grounded_in_the_pleasures_attending_individual_and_specific_preservation
    {A : Type}
    (preserves principalBodilyEnjoyment involvesTouch : A → Prop)
    (nourishment : A)
    (life : preserves nourishment)
    (pleasure : ∀ a, preserves a → principalBodilyEnjoyment a)
    (sensoryAccount : ∀ a, principalBodilyEnjoyment a → involvesTouch a) :
    involvesTouch nourishment := Aquinas.TemperanceAndMeasure.pleasures_attending_preservation_identify_temperances_principal_sensory_matter preserves principalBodilyEnjoyment involvesTouch nourishment life pleasure sensoryAccount

/-- II-II.141.4, ad 1. Aquinas offers two readings of Augustine: moderation in general or a secondary reach of the habit from stronger to lesser attractions. The second argument needs the comparison of the person’s powers in these cases. -/
theorem a_person_who_can_restrain_the_strongest_attraction_may_thereby_restrain_a_lesser_one_under_a_capacity_comparison
    {P G : Type}
    (restrains : P → G → Prop)
    (stronger : G → G → Prop)
    (person : P)
    (strong lesser : G)
    (mastery : restrains person strong)
    (comparison : stronger strong lesser)
    (capacity : ∀ p a b, stronger a b → restrains p a → restrains p b) :
    restrains person lesser := capacity person strong lesser comparison mastery

/-- II-II.141.4, ad 2. Aquinas explains Aristotle’s term in relation to what one claims. Agreement between the claim and desert excludes both underclaim and overclaim in that respect without classifying a sensory pleasure. -/
theorem the_measure_of_an_external_claim_according_to_desert_can_hold_independently_of_any_judgment_of_tactile_pleasure
    (claim desert : Nat)
    (measure : claim = desert) :
    ¬ claim < desert ∧ ¬ desert < claim := (Aquinas.MoralVirtueMean.agreement_with_measure claim desert).mp measure

/-- II-II.141.4, ad 3. Aquinas contrasts enjoyment of consonance in itself with a sensory sign enjoyed for its relation to a meal. The two examples show why a single sensory channel is insufficient to fix the order to bodily use. His lion illustrates this proposed Aristotelian animal psychology. -/
theorem enjoying_a_sound_for_its_harmony_and_enjoying_a_sensory_sign_of_food_give_different_relations_to_nourishment
    {A : Type}
    (auditory refersToFood : A → Prop)
    (harmony soundOfFood : A)
    (music : auditory harmony ∧ ¬ refersToFood harmony)
    (feeding : auditory soundOfFood ∧ refersToFood soundOfFood) :
    (∃ a, auditory a ∧ ¬ refersToFood a) ∧ (∃ a, auditory a ∧ refersToFood a) := ⟨⟨harmony,music⟩,⟨soundOfFood,feeding⟩⟩

/-- II-II.141.4, ad 4. The reply grants the higher perfection of spiritual delight but compares immediate sensible impact by a different measure. It also allows an intellectual delight to interfere with a more fitting duty. The chosen reconstruction distinguishes the two comparisons. -/
theorem intellectual_delight_can_rank_higher_in_itself_while_a_sensible_delight_moves_bodily_appetite_more_vehemently
    {F : Type}
    (greaterInItself strongerInSense : F → F → Prop)
    (intellect sensation : F)
    (excellence : greaterInItself intellect sensation)
    (immediate : strongerInSense sensation intellect)
    (asymmetry : ∀ x y, strongerInSense x y → ¬ strongerInSense y x) :
    ¬ (∀ x y, greaterInItself x y → strongerInSense x y) := fun h => asymmetry sensation intellect immediate (h intellect sensation excellence)

/-- II-II.141.4, ad 5. The short reply says that some tactile pleasures are independent of preservation. Combining this with the stated criterion gives a case of contact lacking the special formal object. -/
theorem the_relation_of_touch_to_preservation_prevents_every_instance_of_contact_from_becoming_a_primary_object_of_temperance
    {A : Type}
    (tactile preserving principal : A → Prop)
    (play : A)
    (contact : tactile play)
    (otherPurpose : ¬ preserving play)
    (scope : ∀ a, principal a → preserving a) :
    ∃ a, tactile a ∧ ¬ principal a := ⟨play,contact,fun h => otherPurpose (scope play h)⟩

/-- II-II.141.5, arg. 1. The objection takes the necessity of eating and the role of taste in food. Making taste principal requires that every sense associated with that necessary use have the same role as the use itself. -/
theorem the_necessity_of_food_does_not_identify_the_determination_of_flavor_with_the_whole_use_of_nourishment
    {F : Type}
    (involvedInFood principalForNourishment : F → Prop)
    (taste : F)
    (food : involvedInFood taste)
    (transfer : ∀ f, involvedInFood f → principalForNourishment f) :
    principalForNourishment taste := transfer taste food

/-- II-II.141.5, arg. 2. The appeal to Aristotle’s account of taste as seasoning supposes that the role of pleasure in temperance gives flavor priority. That inference requires the whole pleasure of using food to be reduced to flavor. -/
theorem the_pleasure_of_flavor_does_not_marginalize_the_pleasure_intrinsic_to_foods_use_unless_taste_exhausts_enjoyment
    {A : Type}
    (intrinsicToUse enjoymentOfFlavor : A → Prop)
    (useOfFood : A)
    (use : intrinsicToUse useOfFood)
    (reduction : ∀ a, intrinsicToUse a → enjoymentOfFlavor a) :
    enjoymentOfFlavor useOfFood := reduction useOfFood use

/-- II-II.141.5, arg. 3. The objection connects the paired virtues and faults in Ethics 7 with delicacy. Relating some delicacy to flavor would yield priority of taste only if everything occasioning it were a primary object. -/
theorem linking_delicacy_with_elaborate_flavor_does_not_exclude_the_distinction_between_an_occasion_and_a_primary_object
    {A : Type}
    (occasionsDelicacy primaryObject : A → Prop)
    (flavor : A)
    (exampleUse : occasionsDelicacy flavor)
    (association : ∀ a, occasionsDelicacy a → primaryObject a) :
    primaryObject flavor := association flavor exampleUse

/-- II-II.141.5, s. c.. The contrary places little weight on taste in the strict sense. A flavor which facilitates eating gives an application of the already proved secondary relation of sensory qualities in this question. -/
theorem aristotles_limited_role_for_taste_allows_a_quality_of_food_to_matter_indirectly_while_its_use_remains_primary
    {A : Type}
    (contributes indirectlyRelated principalUse : A → Prop)
    (flavor : A)
    (facilitates : contributes flavor)
    (mediation : ∀ a, contributes a → indirectlyRelated a)
    (difference : ¬ principalUse flavor) :
    ∃ a, indirectlyRelated a ∧ ¬ principalUse a := Aquinas.TemperanceAndMeasure.another_senses_contribution_to_nourishment_connects_it_indirectly_with_temperance contributes indirectlyRelated principalUse flavor facilitates mediation difference

/-- II-II.141.5, ad 1. Aquinas distinguishes consuming food and discerning taste. In the Aristotelian physiology he cites, flavor can serve as a sign of appropriate food. The conditional inference from sign through discernment supplies an indirect role without asserting modern nutritional reliability. -/
theorem discriminating_flavors_can_guide_food_choice_through_a_sign_of_suitable_nourishment
    {A : Type}
    (signalsSuitability canGuideSelection assistsUse : A → Prop)
    (flavor : A)
    (sign : signalsSuitability flavor)
    (discernment : ∀ a, signalsSuitability a → canGuideSelection a)
    (role : ∀ a, canGuideSelection a → assistsUse a) :
    assistsUse flavor := role flavor (discernment flavor sign)

/-- II-II.141.5, ad 2. The reply contrasts a pleasure supervening upon use with the enjoyment consequent upon the use as such. The distinction can be seen in a case where the second persists without a distinctive flavor. -/
theorem an_additional_pleasure_of_flavor_need_not_be_the_same_as_the_enjoyment_attending_the_use_of_food_itself
    {A : Type}
    (enjoysUse enjoysSpecialFlavor : A → Prop)
    (plainMeal : A)
    (satisfaction : enjoysUse plainMeal)
    (noAddition : ¬ enjoysSpecialFlavor plainMeal) :
    ¬ (∀ a, enjoysUse a → enjoysSpecialFlavor a) := fun h => noAddition (h plainMeal satisfaction)

/-- II-II.141.5, ad 3. Aquinas distinguishes two respects of delicacy: the food itself and the refined flavor or preparation as a further contribution. Representing the roles separately permits both in a single case. -/
theorem primary_attention_to_the_food_and_secondary_attention_to_its_preparation_can_characterize_one_case_of_delicacy
    {A G : Type}
    (chiefFocus refinement : A → G → Prop)
    (meal : A)
    (food flavor : G)
    (main : chiefFocus meal food)
    (secondary : refinement meal flavor)
    (different : food ≠ flavor) :
    ∃ a x y, chiefFocus a x ∧ refinement a y ∧ x ≠ y := ⟨meal,food,flavor,main,secondary,different⟩

end Aquinas.TheObjectOfTouchTheDiscernmentOfFlavorAndTheEnjoymentOfHarmonyDisputed
