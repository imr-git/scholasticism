import Scholasticism.Lombard.AvoidabilityAndOriginalVirtueArguments
import Scholasticism.Aquinas.ImageAndInnocence
import Scholasticism.Aquinas.TheUniversalGoodFriendshipAndTheTwoCities
import Scholasticism.Aquinas.TheLightOfTheMindAndTheBeginningOfDeliberation

namespace Aquinas.TheCommonGoodAndPossibilityWithAssistance

/-- I-II.109.3, arg. 1. Romans 5 concerns charity given by the Spirit. The objection assumes that charity is the only possible sense of loving God above all. -/
theorem love_of_god_above_all_would_always_require_infused_charity_if_the_act_were_exclusive_to_charity_in_every_respect
    {P : Type}
    (lovesAbove hasCharity receivesGift : P → Prop)
    (exclusivity : ∀ p, lovesAbove p → hasCharity p)
    (romans : ∀ p, hasCharity p → receivesGift p) :
    ∀ p, lovesAbove p → receivesGift p := fun p h => romans p (exclusivity p h)

/-- I-II.109.3, ad 1. Aquinas distinguishes God as principle and end of natural good from God as beatifying and as the object of spiritual fellowship. Charity adds a ready and joyful manner. -/
theorem the_natural_and_charitable_acts_can_have_the_same_divine_object_under_distinct_reasons_for_loving
    {A P R : Type}
    (naturalLove charity : A)
    (god : P)
    (source beatitude : R)
    (objectOf : A → P)
    (reasonOf : A → R)
    (object : objectOf naturalLove = god ∧ objectOf charity = god)
    (reasons : reasonOf naturalLove = source ∧ reasonOf charity = beatitude)
    (distinction : source ≠ beatitude) :
    objectOf naturalLove = objectOf charity ∧ naturalLove ≠ charity := by
  have r : reasonOf naturalLove ≠ reasonOf charity := fun h => distinction (reasons.1.symm.trans (h.trans reasons.2))
  exact ⟨object.1.trans object.2.symm, fun h => r (congrArg reasonOf h)⟩

/-- I-II.109.3, arg. 2. The objection moves from the superiority of the object loved to the claim that the act exceeds natural capacity. -/
theorem aiming_at_an_object_above_ones_nature_entails_an_act_beyond_ones_power_only_if_the_two_orders_always_agree
    {A O : Type}
    (love : A)
    (god : O)
    (tendsTo : A → O → Prop)
    (higher : O → Prop)
    (exceedsPower : A → Prop)
    (object : tendsTo love god ∧ higher god)
    (transfer : ∀ a o, tendsTo a o → higher o → exceedsPower a) :
    exceedsPower love := transfer love god object.1 object.2

/-- I-II.109.3, ad 2. An intellect may know something of a higher reality while its limited act remains proportionate to its natural power. The reply makes an analogous distinction for love. -/
theorem natural_knowledge_of_some_truth_about_god_distinguishes_the_dignity_of_the_object_from_the_proportion_of_the_act
    {A O : Type}
    (knowledge : A)
    (god : O)
    (ofObject : A → O → Prop)
    (above : O → Prop)
    (exceeds : A → Prop)
    (exampleOfKnowledge : ofObject knowledge god ∧ above god ∧ ¬ exceeds knowledge) :
    ¬ (∀ a o, ofObject a o → above o → exceeds a) := fun all => exampleOfKnowledge.2.2 (all knowledge god exampleOfKnowledge.1 exampleOfKnowledge.2.1)

/-- I-II.109.3, arg. 3. The objector argues that grace would otherwise be added in vain. The premise about superfluity identifies priority of object with the highest mode of operation. -/
theorem the_superfluity_objection_depends_on_identifying_every_sense_of_highest_love_with_the_graced_one
    {P : Type}
    (person : P)
    (naturalPreference giftAddsNothing : P → Prop)
    (purpose : ¬ giftAddsNothing person)
    (identification : ∀ p, naturalPreference p → giftAddsNothing p) :
    ¬ naturalPreference person := fun h => purpose (identification person h)

/-- I-II.109.3, ad 3. The reply names degree, reason for loving, and mode of affection. Preference for God as principle of nature alone does not specify charity’s reason for love. -/
theorem priority_in_the_order_of_objects_can_be_present_even_where_the_beatifying_reason_and_mode_of_charity_are_absent
    {A : Type}
    (naturalAct : A)
    (preferredObject beatifyingReason highestCharitableMode : A → Prop)
    (priority : preferredObject naturalAct)
    (reason : ¬ beatifyingReason naturalAct)
    (mode : ∀ a, highestCharitableMode a → beatifyingReason a) :
    preferredObject naturalAct ∧ ¬ highestCharitableMode naturalAct := ⟨priority,fun h => reason (mode naturalAct h)⟩

/-- I-II.109.3, s. c.. The counterargument attributes the bare-nature view to some. Compare I.95.1, where the subordination constituting original justice is more than nature alone can supply. The former is not a premise about Adam’s actual state affirmed throughout the Summa. -/
theorem the_view_reported_about_adams_initial_gifts_is_distinct_from_the_inference_about_the_order_of_his_love
    {P : Type}
    (adam : P)
    (completeOrder naturallySufficient grace innocent lovesLessOrEqually lovesAbove : P → Prop)
    (integrity : completeOrder adam)
    (exceeds : ¬ naturallySufficient adam)
    (cause : ∀ x, completeOrder x → naturallySufficient x ∨ grace x)
    (standing : innocent adam)
    (opposition : ∀ p, innocent p → ¬ lovesLessOrEqually p)
    (ordering : ∀ p, lovesLessOrEqually p ∨ lovesAbove p) :
    grace adam ∧ lovesAbove adam := by
  have gift := Aquinas.Prima.original_subordination_requires_a_supernatural_gift P adam completeOrder naturallySufficient grace integrity exceeds cause
  exact ⟨gift,(ordering adam).resolve_left (opposition adam standing)⟩

/-- I-II.109.3, co.. The argument imports the actual proof on angelic love from I.60.5, applies it to a human agent, and adds the independently stated obstruction in a wounded will. -/
theorem the_order_of_a_part_to_universal_good_gives_priority_to_the_divine_good_while_the_wounded_preference_for_private_good_needs_healing
    {P G : Type}
    (whole wounded god : P)
    (universal : G)
    (privateGood : P → G)
    (participates : P → G → Prop)
    (belongs : G → P → Prop)
    (prefers : P → G → G → Prop)
    (privateFirst healed lovesAbove : P → Prop)
    (participation : participates whole universal)
    (source : belongs universal god)
    (priority : ∀ p g, participates p g → belongs g god → prefers p g (privateGood p))
    (strict : ∀ p g k, prefers p g k → ¬ prefers p k g)
    (disorder : privateFirst wounded)
    (restoration : ∀ p, privateFirst p → lovesAbove p → healed p)
    (unhealed : ¬ healed wounded) :
    (prefers whole universal (privateGood whole) ∧ ¬ prefers whole (privateGood whole) universal) ∧ ¬ lovesAbove wounded := by
  have order := Aquinas.Prima.participation_in_the_universal_good_makes_the_private_good_an_inferior_term_of_preference_without_making_the_creature_a_part_of_god P G whole god universal privateGood participates belongs prefers participation source priority strict
  have obstacle := Aquinas.MoralNeedForGrace.preference_for_private_good_impedes_natural_love_of_god_above_self privateFirst healed lovesAbove wounded disorder restoration unhealed
  exact ⟨order,obstacle⟩

/-- I-II.109.4, arg. 1. The argument’s added premise makes natural agency and grace mutually exclusive. Paul’s words concern Gentiles without the written Law. -/
theorem pauls_description_of_gentiles_doing_the_law_by_nature_excludes_grace_only_if_the_natural_act_has_no_assistance
    {P : Type}
    (gentile : P)
    (lacksWritten doesNaturally actsUnaided : P → Prop)
    (romans : lacksWritten gentile ∧ doesNaturally gentile)
    (assumption : ∀ p, doesNaturally p → actsUnaided p) :
    lacksWritten gentile ∧ actsUnaided gentile := ⟨romans.1,assumption gentile romans.2⟩

/-- I-II.109.4, ad 1. Augustine Spirit and Letter XXVII reads Romans 2:14 of the restoration of the image in which human beings were created. The interpretive claim concerns the sense of naturally. -/
theorem the_spirit_can_restore_the_natural_image_so_that_an_act_called_natural_is_also_an_act_of_aided_nature
    {P : Type}
    (gentile : P)
    (restored actsByNature assisted : P → Prop)
    (renewal : restored gentile)
    (image : ∀ p, restored p → actsByNature p)
    (spirit : ∀ p, restored p → assisted p) :
    (actsByNature gentile ∧ assisted gentile) ∧ ¬ (∀ p, actsByNature p → ¬ assisted p) := by
  have human := image gentile renewal
  have grace := spirit gentile renewal
  exact ⟨⟨human,grace⟩,fun all => all gentile human grace⟩

/-- I-II.109.4, arg. 2. Pelagius’s profession §21 rejects an impossible command and performance only by the community collectively. The Summa’s objector appends the inference that what is possible is possible unaided. A particular aided fulfillment is a counterexample to that extra premise. -/
theorem a_command_possible_for_each_person_is_still_distinct_from_a_command_possible_for_each_without_assistance
    {P C : Type}
    (agent : P)
    (command : C)
    (canDo canDoUnaided : P → C → Prop)
    (personal : ∀ p c, canDo p c)
    (needsHelp : ¬ canDoUnaided agent command) :
    (∀ p c, canDo p c) ∧ ¬ (∀ p c, canDo p c → canDoUnaided p c) := ⟨personal,fun all => needsHelp (all agent command (personal agent command))⟩

/-- I-II.109.4, ad 2. Aquinas appeals to Aristotle on what can be done through friends. Lombard II.28 supplies the matching distinction between an achievable course and an unaided one. -/
theorem the_possibility_of_an_assisted_observance_and_the_impossibility_of_its_unaided_fulfillment_leave_the_command_possible
    {C : Type}
    (possible observes aided : C → Prop)
    (capable : ∃ c, possible c ∧ observes c)
    (dependence : ∀ c, possible c → observes c → aided c) :
    (∃ c, possible c ∧ observes c ∧ aided c) ∧ ¬ (∃ c, possible c ∧ observes c ∧ ¬ aided c) := Lombard.avoidability_with_aid_does_not_entail_avoidability_without_aid possible observes aided capable dependence

/-- I-II.109.4, arg. 3. Matthew 22 gives primacy to the love of God. The objection requires both the preceding natural reading and a rule extending it to every lower command. -/
theorem unaided_observance_of_the_greatest_command_would_cover_all_the_others_only_with_a_downward_transfer_across_commands
    {C : Type}
    (love : C)
    (lowerOrEqual : C → C → Prop)
    (canUnaided : C → Prop)
    (greatest : ∀ c, lowerOrEqual c love)
    (previous : canUnaided love)
    (transfer : ∀ c d, lowerOrEqual c d → canUnaided d → canUnaided c) :
    ∀ c, canUnaided c := fun c => transfer c love (greatest c) previous

/-- I-II.109.4, ad 3. Aquinas qualifies the article-three conclusion by the mode of fulfillment. The love specified in the greatest command as performed in charity requires a received gift. -/
theorem commanded_love_as_an_act_of_charity_cannot_be_supplied_by_natural_capacity_alone
    {P : Type}
    (person : P)
    (keepsInCharity hasCharity receivedGift : P → Prop)
    (naturalOnly : ¬ receivedGift person)
    (mode : ∀ p, keepsInCharity p → hasCharity p)
    (gift : ∀ p, hasCharity p → receivedGift p) :
    ¬ keepsInCharity person := fun h => naturalOnly (gift person (mode person h))

/-- I-II.109.4, s. c.. The source is Augustine On Heresies 88. The assertion it attributes to the Pelagians differs from admitting that someone has performed a particular just act. -/
theorem augustines_description_in_on_heresies_targets_the_comprehensive_unaided_claim_about_the_commandments
    {P C : Type}
    (agent : P)
    (first other : C)
    (succeedsUnaided : P → C → Prop)
    (oneAct : succeedsUnaided agent first)
    (limit : ¬ succeedsUnaided agent other) :
    (∃ c, succeedsUnaided agent c) ∧ ¬ (∀ c, succeedsUnaided agent c) := ⟨⟨first,oneAct⟩,fun all => limit (all other)⟩

/-- I-II.109.4, co.. Augustine On Rebuke and Grace 2.3 distinguishes knowing from doing with love. The model distinguishes two acts with the same outward type and different modes. Leonine VII p.297 prints monstrante against ministrante in several witnesses. -/
theorem showing_what_ought_to_be_done_and_giving_that_it_be_done_in_love_explain_different_aspects_of_observance
    {A : Type}
    (outwardAct charitableAct : A)
    (conforms knows performedInLove hasCharity givenGrace : A → Prop)
    (first : conforms outwardAct ∧ knows outwardAct ∧ ¬ performedInLove outwardAct)
    (second : conforms charitableAct ∧ performedInLove charitableAct)
    (mode : ∀ a, performedInLove a → hasCharity a)
    (gift : ∀ a, hasCharity a → givenGrace a) :
    (conforms charitableAct ∧ givenGrace charitableAct) ∧ ¬ (∀ a, conforms a → knows a → performedInLove a) ∧ outwardAct ≠ charitableAct := by
  have graced := Aquinas.MoralNeedForGrace.fulfilling_a_command_in_charity_requires_grace conforms performedInLove hasCharity givenGrace charitableAct second.1 second.2 mode gift
  exact ⟨graced,fun all => first.2.2 (all outwardAct first.1 first.2.1),fun h => first.2.2 (h ▸ second.2)⟩

end Aquinas.TheCommonGoodAndPossibilityWithAssistance
