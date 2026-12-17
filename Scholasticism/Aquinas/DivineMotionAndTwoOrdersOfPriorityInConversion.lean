import Scholasticism.Aquinas.MoralJustification
import Scholasticism.Aquinas.ReparationBetweenPersonsAndTheWillThatChoosesIt

namespace Aquinas.DivineMotionAndTwoOrdersOfPriorityInConversion

/-- III.85.5, arg. 1. The objection starts with displeasure about sin, which the previous article associated with charity, and identifies it without qualification with the first affective movement. -/
theorem locating_all_displeasure_at_the_origin_of_penitence_in_charity_would_put_love_at_its_first_affective_origin
    {A : Type}
    (initial : A)
    (displeasure fromCharity firstAffective : A → Prop)
    (aversion : displeasure initial)
    (general : ∀ a, displeasure a → fromCharity a)
    (placement : firstAffective initial) :
    firstAffective initial ∧ fromCharity initial := ⟨placement,general _ aversion⟩

/-- III.85.5, ad 1. The answer distinguishes the object of servile fear from what is rejected for love of God. Earlier fear in a sinner does not already include the later objection to the fault as such. -/
theorem a_person_can_first_avoid_a_fault_for_its_penalty_and_only_later_reject_it_as_offensive_or_base
    {T : Type}
    (fear love : T)
    (avoidsPenalty hatesOffense : T → Prop)
    (initial : avoidsPenalty fear ∧ ¬ hatesOffense fear)
    (transformed : hatesOffense love) :
    (avoidsPenalty fear ∧ hatesOffense love) ∧ fear ≠ love ∧ ¬ (∀ t, avoidsPenalty t → hatesOffense t) := ⟨⟨initial.1,transformed⟩,fun h => initial.2 (h ▸ transformed),fun h => initial.2 (h _ initial.1)⟩

/-- III.85.5, arg. 2. The objector reads the reason given for the summons in Matthew 4 as the prospect of heavenly reward and therefore as a motive of hope. -/
theorem if_the_approach_of_the_kingdom_were_exclusively_a_promise_of_reward_the_summons_would_point_only_to_hope
    {M : Type}
    (announcement : M)
    (promisedReward motiveOfHope excludesFear : M → Prop)
    (kingdom : promisedReward announcement)
    (appetite : ∀ m, promisedReward m → motiveOfHope m)
    (exclusive : ∀ m, motiveOfHope m → excludesFear m) :
    motiveOfHope announcement ∧ excludesFear announcement := by
  have h := appetite _ kingdom
  exact ⟨h,exclusive _ h⟩

/-- III.85.5, ad 2. John’s warning in Matthew 3 clarifies a second aspect of the coming kingdom. The promise of reward and the prospect of judgment ground distinct responses to one event. -/
theorem the_coming_of_the_same_king_can_give_grounds_for_hope_of_reward_and_for_fear_of_judgment
    {E : Type}
    (coming : E)
    (rewards judges groundsHope groundsFear : E → Prop)
    (king : rewards coming ∧ judges coming)
    (hope : ∀ e, rewards e → groundsHope e)
    (fear : ∀ e, judges e → groundsFear e) :
    (groundsHope coming ∧ groundsFear coming) ∧ ¬ (∀ e, groundsHope e → ¬ groundsFear e) := by
  have a := hope _ king.1
  have b := fear _ king.2
  exact ⟨⟨a,b⟩,fun all => all _ a b⟩

/-- III.85.5, arg. 3. Jeremiah attributes the turning to God. The objection construes divine operation and a motion of the human affect as mutually exclusive beginnings. -/
theorem divine_authorship_of_conversion_would_exclude_fear_only_if_a_human_fear_could_not_itself_be_divinely_moved
    {E : Type}
    (conversion : E)
    (fromGod fromFear : E → Prop)
    (jeremiah : fromGod conversion)
    (incompatible : ∀ e, fromGod e → ¬ fromFear e) :
    ¬ fromFear conversion := incompatible _ jeremiah

/-- III.85.5, ad 3. Deuteronomy 5 asks that the people have a heart disposed to fear God. The presence of an intervening human act is compatible with God’s movement as the originating cause. -/
theorem a_motion_of_fear_can_mediate_the_divine_conversion_of_the_heart
    {A : Type}
    (divine fear penance : A)
    (moves causesThrough : A → A → Prop)
    (heart : moves divine fear)
    (disposition : moves fear penance)
    (mediation : ∀ x y z, moves x y → moves y z → causesThrough x z) :
    causesThrough divine penance ∧ moves fear penance := ⟨mediation _ _ _ heart disposition,disposition⟩

/-- III.85.5, s. c.. Aquinas expressly marks another reading in Isaiah 26. The reading quoted by Lombard names fear and the spirit of salvation. Its application to saving penance depends on identifying the childbearing figure with the penitential act. -/
theorem the_alternative_text_of_isaiah_gives_an_explicit_connection_between_fear_and_a_saving_birth_that_the_other_latin_wording_does_not_supply
    {T A : Type}
    (alternative ordinary : T)
    (penance : A)
    (birth savingFruit namesFear : T → Prop)
    (underReading : T → A → Prop)
    (beginsInFear salutary : A → Prop)
    (words : birth alternative ∧ savingFruit alternative ∧ namesFear alternative)
    (comparison : birth ordinary ∧ ¬ savingFruit ordinary)
    (reading : underReading alternative penance)
    (interpret : ∀ t x, underReading t x → savingFruit t → namesFear t → beginsInFear x)
    (applied : ∀ x, underReading alternative x → salutary x) :
    (beginsInFear penance ∧ salutary penance) ∧ alternative ≠ ordinary ∧ ¬ (∀ t, birth t → savingFruit t) := by
  have h := Lombard.isaiahs_birth_image_supplies_the_stated_beginning_of_penance_under_the_reading_lombard_quotes alternative ordinary penance birth savingFruit namesFear underReading beginsInFear words comparison reading interpret
  exact ⟨⟨h.1,applied _ reading⟩,h.2⟩

/-- III.85.5, co.. The habit is infused by God, while the cooperative acts have an order of explanation. The ranks represent this order, leaving open whether every transition occupies a different moment of time. -/
theorem the_originating_motion_of_grace_and_faith_precede_servile_fear_in_the_explanation_while_filial_fear_is_the_nearest_principle_of_amendment
    (divine faith servile hope love filial amendment : Nat)
    (source : divine < faith)
    (belief : faith < servile)
    (warning : servile < hope)
    (expectation : hope < love)
    (reverence : love < filial)
    (offering : filial < amendment) :
    (divine < servile ∧ servile < filial) ∧ love < amendment := by
  have h := Aquinas.Tertia.initial_servile_fear_can_precede_the_filial_fear_immediately_ordered_to_reparation servile hope love filial amendment warning expectation reverence offering
  exact ⟨⟨Nat.lt_trans source belief,h.1⟩,h.2⟩

/-- III.85.6, arg. 1. The gloss calls repentance first in the work of subduing the old self. The objection transfers a beginning in that work to absolute priority among habits. -/
theorem taking_the_gloss_at_matthew_three_to_assert_unqualified_priority_would_put_penance_before_every_other_virtue
    {H : Type}
    (penance : H)
    (firstInAmendment firstInEveryOrder : H → Prop)
    (gloss : firstInAmendment penance)
    (transfer : ∀ h, firstInAmendment h → firstInEveryOrder h) :
    firstInEveryOrder penance := transfer _ gloss

/-- III.85.6, ad 1. The reply limits the gloss to the first act met in returning from fault. One can grant that initial practical priority while recognizing a prior reason grounded in love. -/
theorem first_in_time_among_the_corresponding_moral_acts_does_not_entail_first_in_the_order_of_explanation
    {H : Type}
    (penance : H)
    (firstInRecovery dependsOnLove naturallyFirst : H → Prop)
    (gloss : firstInRecovery penance)
    (love : dependsOnLove penance)
    (orderRule : ∀ h, naturallyFirst h → ¬ dependsOnLove h) :
    (firstInRecovery penance ∧ ¬ naturallyFirst penance) ∧ ¬ (∀ h, firstInRecovery h → naturallyFirst h) := by
  have no : ¬ naturallyFirst penance := fun h => orderRule _ h love
  exact ⟨⟨gloss,no⟩,fun all => no (all _ gloss)⟩

/-- III.85.6, arg. 2. The objection compares departure from a terminus with movement toward the good. Applying that order to all virtues requires a uniformity premise connecting things done with things intended. -/
theorem generalizing_the_order_of_departure_and_arrival_in_a_journey_would_put_aversion_to_sin_before_every_approach_to_good
    {A : Type}
    (repentance approach : A)
    (leavesEvil approachesGood : A → Prop)
    (prior : A → A → Prop)
    (departure : leavesEvil repentance)
    (arrival : approachesGood approach)
    (comparison : ∀ a b, leavesEvil a → approachesGood b → prior a b) :
    prior repentance approach := comparison _ _ departure arrival

/-- III.85.6, ad 2. Aquinas distinguishes the material subject’s successive movement from the order of the agent and final cause. The ranks compare the same two terms under two different orderings. -/
theorem the_end_can_be_first_in_intention_even_when_departure_comes_before_arrival_in_execution
    {A : Type}
    (departure arrival : A)
    (temporal intentional : A → Nat)
    (travel : temporal departure < temporal arrival)
    (aim : intentional arrival < intentional departure) :
    (temporal departure < temporal arrival ∧ intentional arrival < intentional departure) ∧ ¬ (∀ a b, temporal a < temporal b → intentional a < intentional b) := ⟨⟨travel,aim⟩,fun h => Nat.lt_asymm aim (h _ _ travel)⟩

/-- III.85.6, arg. 3. The objection treats opening a way by removing an impediment as an event necessarily earlier than the entry of grace and virtue. -/
theorem the_obstacle_of_prior_sin_would_require_temporal_priority_for_penance_if_every_removal_had_to_precede_every_entry_by_a_distinct_instant
    {T : Type}
    (detestation infusion : T)
    (removes entry : T → Prop)
    (before : T → T → Prop)
    (obstacle : removes detestation)
    (arrival : entry infusion)
    (successive : ∀ a b, removes a → entry b → before a b) :
    before detestation infusion := successive _ _ obstacle arrival

/-- III.85.6, ad 3. Aquinas repeats the four components of justification already represented in I–II.113.8. Specializing that result makes the chronological equality of faith, detestation, remission, and infusion explicit alongside the priority of faith over detestation. -/
theorem the_acts_of_faith_and_detestation_can_share_one_instant_while_the_first_has_priority_in_the_account_of_justification
    (instant : Nat) :
    ∃ timeOf : Aquinas.MoralJustification.Moment → Nat, (∀ m, timeOf m = instant) ∧ Aquinas.MoralJustification.naturalOrder .faith < Aquinas.MoralJustification.naturalOrder .detestation := by
  obtain ⟨timeOf,allAt,_,order,_⟩ := Aquinas.MoralJustification.natural_priority_is_compatible_with_simultaneity instant
  exact ⟨timeOf,allAt,order⟩

/-- III.85.6, s. c.. The counterauthority applies the preceding article. If an act of penance presupposes a theological virtue, its ranking cannot be absolutely first in the order of such dependence. -/
theorem having_an_explanatory_principle_in_faith_hope_and_charity_excludes_absolute_priority_among_virtues
    {H : Type}
    (penance faith : H)
    (dependsOn : H → H → Prop)
    (first : H → Prop)
    (principle : dependsOn penance faith)
    (priority : ∀ h, first h → ¬ (∃ x, dependsOn h x)) :
    ¬ first penance := fun h => priority _ h ⟨faith,principle⟩

/-- III.85.6, co.. Unformed acts of faith, hope and servile fear can precede. Formed faith through charity and detestation of sin occur together in justification, where love of God provides the reason for rejecting the offense. -/
theorem the_simultaneous_infusion_of_charity_and_penance_leaves_room_for_an_earlier_disposition_and_for_a_distinct_order_of_reasons
    {A : Type}
    (preparation love repentance : A)
    (timeOf reasonOrder : A → Nat)
    (disposition : timeOf preparation < timeOf love)
    (justification : timeOf love = timeOf repentance)
    (cause : reasonOrder love < reasonOrder repentance) :
    (timeOf love = timeOf repentance ∧ love ≠ repentance) ∧ timeOf preparation < timeOf repentance := ⟨Aquinas.Tertia.simultaneity_in_justification_does_not_exclude_an_order_of_explanation A love repentance timeOf reasonOrder justification cause,justification ▸ disposition⟩

end Aquinas.DivineMotionAndTwoOrdersOfPriorityInConversion
