import Scholasticism.Aquinas.HiddenGiftsTheMeasureOfPublicConductAndTheFormOfHumilityDisputed

namespace Aquinas.TheComparisonOfMixedDispositionsAndTwoFoundationsDisputed

theorem chrysostoms_comparison_of_the_pharisee_and_publican_changes_two_features_at_once : (3 : Nat) > 4 - 2 ∧ ¬ (3 : Nat) > 4 := by decide

/-- II-II.161.5, arg. 2. The objection relies on Augustine’s image of a foundation. A prerequisite that makes the agent receptive can differ from the virtue that reaches the end immediately. The earlier body makes precise why the first feature alone does not establish unqualified primacy. -/
theorem being_foundational_for_acquisition_is_distinct_from_being_highest_by_immediate_relation_to_the_last_end
    {V : Type}
    (disposes reaches ranksFirst : V → Prop)
    (humility : V)
    (foundation : disposes humility)
    (indirect : ¬ reaches humility)
    (ruleOfOrder : ∀ v, ranksFirst v → reaches v) :
    ∃ v, disposes v ∧ ¬ ranksFirst v := Aquinas.HumilityAndAspiration.disposing_the_appetite_to_right_order_and_having_the_last_end_as_object_differ disposes reaches ranksFirst humility foundation indirect ruleOfOrder

/-- II-II.161.5, arg. 3. The objection reads the promise in Luke 14 as an unqualified ordering of virtues. The same promised spiritual good may figure in another promise, in which case receiving that promise need not single out humility among all the virtues. -/
theorem the_lukan_promise_of_exaltation_does_not_assign_humility_a_unique_reward_over_every_other_virtue
    {V R : Type}
    (promised : V → R → Prop)
    (humility other : V)
    (spiritualGood : R)
    (luke : promised humility spiritualGood)
    (otherPromise : promised other spiritualGood)
    (distinction : other ≠ humility) :
    promised humility spiritualGood ∧ ¬ (∀ v, promised v spiritualGood → v = humility) := ⟨luke,fun h => distinction (h other otherPromise)⟩

/-- II-II.161.5, arg. 4. The objection invokes Christ’s example and Gregory’s account of redemption. Teaching a practice that removes a major obstacle can justify emphasis without identifying the remedy with the good to which it opens access. -/
theorem a_remedy_christ_foregrounds_for_discipleship_need_not_be_highest_simply_by_virtue_of_its_teaching_role
    {V : Type}
    (removesObstacle directlyUnites highest : V → Prop)
    (humility : V)
    (exampleGiven : removesObstacle humility)
    (preparatory : ¬ directlyUnites humility)
    (rank : ∀ v, highest v → directlyUnites v) :
    ∃ v, removesObstacle v ∧ ¬ highest v := Aquinas.ClemencyAndMeekness.removing_an_obstacle_to_good_does_not_make_a_virtue_supreme_simply removesObstacle directlyUnites highest humility exampleGiven preparatory rank

/-- II-II.161.5, s. c.. The contrary appeals to Colossians 3:14. Humility or lowliness appears among the practices already named at verse 12. The earlier inference about mercy applies to humility under the same scope for Paul’s comparison. -/
theorem pauls_placement_of_charity_above_the_named_virtues_also_applies_to_the_humility_named_in_colossians_three
    {V : Type}
    (named : V → Prop)
    (prior : V → V → Prop)
    (charity humility : V)
    (catalogue : named humility)
    (distinction : humility ≠ charity)
    (colossians : ∀ v, named v → v ≠ charity → prior charity v) :
    prior charity humility := Aquinas.SufferingCompassionAndMercyDisputed.pauls_order_in_colossians_places_charity_above_the_mercy_he_has_already_named named prior charity humility catalogue distinction colossians

/-- II-II.161.5, ad 1. Aquinas says justice accompanied by pride has ceased to be virtue in the sense under comparison. The Pharisee’s apparent claim and the publican’s justified return therefore do not compare two intact virtues considered separately. -/
theorem pride_changes_the_status_of_the_apparently_just_act_in_the_comparison_of_the_two_prayers
    {A : Type}
    (appearsJust proud intactJustice : A → Prop)
    (pharisee : A)
    (profession : appearsJust pharisee)
    (obstacle : proud pharisee)
    (integrity : ∀ a, intactJustice a → ¬ proud a) :
    ∃ a, appearsJust a ∧ ¬ intactJustice a := ⟨pharisee,profession,fun h => integrity pharisee h obstacle⟩

/-- II-II.161.5, ad 2. The reply applies James 4 to humility’s removal of pride and Hebrews 11 to the direct beginning of approach through faith. The earlier distinction in question 4 allows both priorities to hold under their proper explanations. -/
theorem the_foundations_of_humility_and_faith_correspond_to_obstacle_removal_and_a_direct_first_access
    {H : Type}
    (removesObstacle presentsEnd preparatory intrinsic : H → Prop)
    (humility faith : H)
    (james : removesObstacle humility)
    (hebrews : presentsEnd faith)
    (reception : ∀ h, removesObstacle h → preparatory h)
    (access : ∀ h, presentsEnd h → intrinsic h) :
    preparatory humility ∧ intrinsic faith := Aquinas.FaithAsVirtue.removing_an_obstacle_and_giving_a_principle_are_distinct_kinds_of_priority removesObstacle presentsEnd preparatory intrinsic humility faith james hebrews reception access

/-- II-II.161.5, ad 3. Aquinas compares spiritual exaltation promised to humility with heavenly treasure promised where earthly riches are relinquished and comfort promised to those who mourn. Several correspondences can coexist. The shared reward of spiritual good in this reconstruction does not require exclusive merit by one virtue. -/
theorem a_correspondence_of_rewards_to_what_is_renounced_does_not_require_one_exclusive_ground_of_reward
    {V R : Type}
    (promise : V → R → Prop)
    (humility mourning : V)
    (exaltation consolation : R)
    (luke : promise humility exaltation)
    (matthew : promise mourning consolation)
    (distinction : humility ≠ mourning) :
    ∃ v w r s, v ≠ w ∧ promise v r ∧ promise w s := ⟨humility,mourning,exaltation,consolation,distinction,luke,matthew⟩

/-- II-II.161.5, ad 4. The reply assigns Christ’s emphasis to helping the disciple turn from an obstacle to spiritual goods. The earlier distinction between preparation and direct attainment places this benefit in its proper order. -/
theorem removing_the_search_for_earthly_status_can_prepare_access_without_itself_being_the_immediate_union_sought
    {V : Type}
    (prepares directlyReaches greatest : V → Prop)
    (humility : V)
    (discipleship : prepares humility)
    (disposition : ¬ directlyReaches humility)
    (endPriority : ∀ v, greatest v → directlyReaches v) :
    ∃ v, prepares v ∧ ¬ greatest v := Aquinas.HumilityAndAspiration.disposing_the_appetite_to_right_order_and_having_the_last_end_as_object_differ prepares directlyReaches greatest humility discipleship disposition endPriority

end Aquinas.TheComparisonOfMixedDispositionsAndTwoFoundationsDisputed
