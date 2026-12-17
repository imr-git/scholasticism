import Scholasticism.Aquinas.SubjectGiftAndIntensityDisputed

namespace Aquinas.GrowthAndPerfectCharityDisputed

/-- II-II.24.5, arg. 1. Aristotle describes growth in bodily magnitude by addition. The objection extends that description to spiritual quantity. -/
theorem the_argument_from_bodily_growth_needs_to_transfer_addition_to_intensive_quantity
    {Q : Type}
    (growsByAddition : Q → Prop)
    (bodily intensive : Q)
    (physicalGrowth : growsByAddition bodily)
    (transfer : growsByAddition bodily → growsByAddition intensive) :
    growsByAddition intensive := transfer physicalGrowth

/-- II-II.24.5, arg. 2. First John 2 compares love with light. The objector appeals to a second candle brightening a house. -/
theorem the_second_candle_argument_needs_the_spiritual_analogue_of_an_additional_light_source
    {C : Type}
    (hasSecondSource brighterByAddition : C → Prop)
    (room soul : C)
    (twoCandles : hasSecondSource room)
    (analogy : hasSecondSource room → hasSecondSource soul)
    (lightRule : ∀ c, hasSecondSource c → brighterByAddition c) :
    brighterByAddition soul := lightRule soul (analogy twoCandles)

/-- II-II.24.5, arg. 3. The objection cites Second Corinthians 9 and takes the novelty involved in initial infusion to be involved again in every increase. -/
theorem divine_agency_in_the_first_gift_and_in_growth_yields_novelty_of_form_only_if_the_effect_is_the_same_kind
    {A : Type}
    (divineAction addsNewForm : A → Prop)
    (firstGift increase : A)
    (firstInfusion : divineAction firstGift ∧ addsNewForm firstGift)
    (divineIncrease : divineAction increase)
    (commonAgency : ∀ x y, divineAction x → divineAction y → addsNewForm x → addsNewForm y) :
    addsNewForm increase := commonAgency firstGift increase firstInfusion.1 divineIncrease firstInfusion.2

/-- II-II.24.5, s. c.. The opposing authority brings charity’s simplicity together with the cited account of addition in Physics VI. -/
theorem simplicity_blocks_increase_by_merely_adding_a_second_simple_form_on_the_physicists_premise
    {F : Type}
    (simple additiveIncrease : F → Prop)
    (charity : F)
    (simplicity : simple charity)
    (physicsPremise : ∀ f, simple f → ¬ additiveIncrease f) :
    ¬ additiveIncrease charity := physicsPremise charity simplicity

/-- II-II.24.5, ad 1. Aquinas illustrates the two measures with knowing more things and knowing the same things with greater certainty. -/
theorem a_knower_can_gain_certainty_while_the_set_of_known_propositions_stays_fixed
    {S P : Type}
    (knows : S → P → Prop)
    (moreCertain : S → S → Prop)
    (old newState : S)
    (noNewProposition : ∀ p, knows newState p → knows old p)
    (certainty : moreCertain newState old) :
    moreCertain newState old ∧ ¬ (∃ p, knows newState p ∧ ¬ knows old p) := ⟨certainty, fun ⟨p, later, before⟩ => before (noNewProposition p later)⟩

/-- II-II.24.5, ad 2. The reply attributes charity to one giver, removing a premise used to explain the brighter room. -/
theorem one_source_of_charity_precludes_the_second_distinct_illuminant_needed_for_the_candle_analogy
    {S : Type}
    (illuminatesCharity : S → Prop)
    (source : S)
    (oneSource : ∀ s, illuminatesCharity s → s = source) :
    ¬ (∃ x y, illuminatesCharity x ∧ illuminatesCharity y ∧ x ≠ y) := fun ⟨x, y, hx, hy, distinct⟩ => distinct ((oneSource x hx).trans (oneSource y hy).symm)

/-- II-II.24.5, ad 3. The reply distinguishes transition from absence to possession in infusion from increase in intensity of a possessed form. -/
theorem growth_of_an_existing_form_excludes_the_new_form_posited_by_an_addition_model
    {S F : Type}
    (formOf : S → F)
    (addsDistinctForm : S → S → Prop)
    (earlier later : S)
    (continuity : formOf earlier = formOf later)
    (addition : ∀ x y, addsDistinctForm x y → formOf x ≠ formOf y) :
    ¬ addsDistinctForm earlier later := Aquinas.CharityAndGrowth.one_form_can_be_more_intensely_possessed_without_a_second_form formOf addsDistinctForm earlier later continuity addition

/-- II-II.24.6, arg. 1. The objector reasons from every act’s meriting eternal life to an immediate increase of charity. -/
theorem meriting_a_greater_end_implies_an_immediate_lesser_effect_only_if_the_timing_is_transferred
    {A : Type}
    (meritsEternalLife meritsIncrease increasesNow : A → Prop)
    (greaterToLesser : ∀ a, meritsEternalLife a → meritsIncrease a)
    (immediacy : ∀ a, meritsIncrease a → increasesNow a) :
    ∀ a, meritsEternalLife a → increasesNow a := fun a h => immediacy a (greaterToLesser a h)

/-- II-II.24.6, arg. 2. The objection treats each virtuous act as working toward the generation of virtue and extends that relation to the increase of charity. -/
theorem the_analogy_with_acquired_virtue_establishes_contribution_before_it_establishes_completion
    {A : Type}
    (contributesToAcquisition contributesToIncrease immediatelyIncreases : A → Prop)
    (analogy : ∀ a, contributesToAcquisition a → contributesToIncrease a)
    (conflation : ∀ a, contributesToIncrease a → immediatelyIncreases a) :
    ∀ a, contributesToAcquisition a → immediatelyIncreases a := fun a h => conflation a (analogy a h)

/-- II-II.24.6, arg. 3. The objection reasons that a charitable act does not retreat, then takes every instance of progress as an actual increase in charity. -/
theorem gregorys_contrast_between_standing_still_and_going_back_requires_a_further_premise_to_prove_immediate_increase
    {A : Type}
    (recedes progresses increasesNow : A → Prop)
    (act : A)
    (charitableAct : ¬ recedes act)
    (gregoryReading : ∀ a, ¬ recedes a → progresses a)
    (immediate : ∀ a, progresses a → increasesNow a) :
    increasesNow act := immediate act (gregoryReading act charitableAct)

/-- II-II.24.6, s. c.. The sed contra invokes the limit of an effect by its cause and considers an individual act performed with diminished fervor. -/
theorem the_proportionality_principle_excludes_a_greater_immediate_effect_of_a_lukewarm_act_taken_alone
    {A : Type}
    (sufficientForGrowth increasesByItself : A → Prop)
    (act : A)
    (limitedAct : ¬ sufficientForGrowth act)
    (causalProportion : ∀ a, increasesByItself a → sufficientForGrowth a) :
    ¬ increasesByItself act := fun h => limitedAct (causalProportion act h)

/-- II-II.24.6, ad 1. Aquinas compares the deferred reception of eternal life with an increase received when the person puts forth effort toward it. -/
theorem meriting_an_increase_is_compatible_with_its_being_received_at_a_later_time
    {A : Type}
    (meritsIncrease increasesNow : A → Prop)
    (act : A)
    (merit : meritsIncrease act)
    (deferred : ¬ increasesNow act) :
    ¬ (∀ a, meritsIncrease a → increasesNow a) := fun h => deferred (h act merit)

/-- II-II.24.6, ad 2. The drops hollowing a stone illustrate the difference between a contribution and completion. A two-step threshold supplies a concrete example without assigning a numerical scale to charity. -/
theorem several_contributions_can_prepare_an_effect_completed_only_at_a_later_step
    (start : Nat) : start < start + 1 ∧ ¬ (start + 2 ≤ start + 1) ∧
      start + 2 ≤ (start + 1) + 1 :=
  ⟨Nat.lt_succ_self start, Nat.not_succ_le_self (start + 1), Nat.le_refl _⟩

/-- II-II.24.6, ad 3. Aquinas counts an act disposing someone to a future increase as one way of proceeding in the way of God. -/
theorem progress_through_preparation_need_not_be_an_immediate_increase
    {A : Type}
    (prepares increasesNow : A → Prop)
    (act : A)
    (progress : prepares act)
    (deferred : ¬ increasesNow act) :
    ¬ (∀ a, prepares a → increasesNow a) := Aquinas.CharityAndGrowth.disposition_to_growth_can_precede_an_actual_increase prepares increasesNow act progress deferred

/-- II-II.24.7, arg. 1. The objection reads the teleology of motion in Metaphysics II as imposing a terminus on increase in the earthly state. -/
theorem an_end_for_growth_imposes_a_highest_earthly_degree_only_if_the_end_belongs_to_the_present_state
    {D : Type}
    (terminus attainedOnWay greatestOnWay : D → Prop)
    (endDegree : D)
    (finality : terminus endDegree)
    (sameState : attainedOnWay endDegree)
    (maximality : ∀ d, terminus d → attainedOnWay d → greatestOnWay d) :
    ∃ d, attainedOnWay d ∧ greatestOnWay d := ⟨endDegree, sameState, maximality endDegree finality sameState⟩

/-- II-II.24.7, arg. 2. The objection puts the form within the subject’s finite capacity. A uniform bound follows if every later capacity is still below a fixed ceiling. -/
theorem the_finite_capacity_objection_requires_a_single_bound_that_persists_as_the_subject_changes
    {S D : Type}
    (degree capacity : S → D)
    (below : D → D → Prop)
    (ceiling : D)
    (reception : ∀ s, below (degree s) (capacity s))
    (fixedCapacity : ∀ s, below (capacity s) ceiling)
    (transitivity : ∀ x y z, below x y → below y z → below x z) :
    ∀ s, below (degree s) ceiling := fun s => transitivity (degree s) (capacity s) ceiling (reception s) (fixedCapacity s)

/-- II-II.24.7, arg. 3. The objector distinguishes shrinking increments from equal or larger increments. This discrete case proves the quantitative premise when start and target share a unit, leaving the comparability of the two states to be examined. -/
theorem repeated_steps_of_one_unit_reach_any_finite_target_on_the_same_natural_number_scale
    (target : Nat) : ∃ steps : Nat, 0 + steps = target :=
  ⟨target, Nat.zero_add target⟩

/-- II-II.24.7, s. c.. The gloss interprets Philippians 3 as refusing to let any pilgrim declare progress sufficient. The conclusion concerns a last attained degree. -/
theorem the_gloss_on_philippians_excludes_the_claim_that_some_attained_earthly_degree_admits_no_further_growth
    {D : Type}
    (attained : D → Prop)
    (greater : D → D → Prop)
    (progress : ∀ d, attained d → ∃ e, attained e ∧ greater e d) :
    ¬ (∃ d, attained d ∧ ∀ e, attained e → ¬ greater e d) := Aquinas.CharityAndGrowth.the_ability_to_grow_from_every_attained_degree_excludes_a_last_degree attained greater progress

/-- II-II.24.7, ad 1. The reply assigns the term of increase to a future state. An end for the movement therefore need not be a final attained degree of the earthly journey. -/
theorem the_existence_of_a_later_end_does_not_make_that_end_a_stage_reached_on_the_way
    {S : Type}
    (isEnd onEarthlyWay : S → Prop)
    (beatitude : S)
    (terminus : isEnd beatitude)
    (laterState : ¬ onEarthlyWay beatitude) :
    ¬ (∀ s, isEnd s → onEarthlyWay s) := fun h => laterState (h beatitude terminus)

/-- II-II.24.7, ad 2. Aquinas appeals to the heart’s enlargement in Second Corinthians 6. Natural-number successor models the logical point that a finite current capacity need not supply a uniform final capacity. -/
theorem an_expanding_finite_capacity_has_no_fixed_last_attained_degree_in_a_successor_model :
    ¬ ∃ d : Nat, ∀ e : Nat, ¬ d < e := by
  simpa using Aquinas.CharityAndGrowth.the_ability_to_grow_from_every_attained_degree_excludes_a_last_degree
    (fun _ : Nat => True) (fun e d => d < e)
    (fun d _ => ⟨d + 1, True.intro, Nat.lt_succ_self d⟩)

/-- The article compares increase measured under faith with possession
under open vision. Each description may have a degree internally. -/
inductive CharityMode where
  | onWay (degree : Nat)
  | inGlory (degree : Nat)

/-- II-II.24.7, ad 3. Aquinas compares line and surface to dispute the shared scale, then distinguishes charity under faith and under open vision. The two-mode model leaves both with finite internal degrees. -/
theorem increasing_a_degree_within_one_mode_does_not_by_arithmetic_alone_change_the_mode
    (earthly further heavenly : Nat) :
    CharityMode.onWay (earthly + further) ≠ .inGlory heavenly := by
  intro equality
  cases equality

/-- II-II.24.8, arg. 1. The objection reads Philippians 3 as a denial of perfection even in the apostle and treats him as the strongest earthly case. -/
theorem failure_of_perfection_in_paul_would_exclude_every_earthly_case_if_paul_were_an_exhaustive_test
    {P : Type}
    (earthly perfect : P → Prop)
    (paul : P)
    (philippians : ¬ perfect paul)
    (strongestCase : ∀ p, earthly p → perfect p → perfect paul) :
    ∀ p, earthly p → ¬ perfect p := fun p here h => philippians (strongestCase p here h)

/-- II-II.24.8, arg. 2. The objection joins Augustine on perfection without cupidity to First John 1 on the persistence of sin. -/
theorem the_absence_of_all_disordered_desire_imposes_a_stronger_condition_on_perfection_than_earthly_life_satisfies
    {P : Type}
    (livesHere hasDisorderedDesire perfect : P → Prop)
    (johnReading : ∀ p, livesHere p → hasDisorderedDesire p)
    (augustineReading : ∀ p, perfect p → ¬ hasDisorderedDesire p) :
    ∀ p, livesHere p → ¬ perfect p := fun p h perf => augustineReading p perf (johnReading p h)

/-- II-II.24.8, arg. 3. The objection combines the preceding question’s result about growth on the way with an unqualified meaning of perfection. -/
theorem possible_further_growth_excludes_perfection_if_perfection_means_no_further_growth
    {S : Type}
    (onTheWay canIncrease unqualifiedlyPerfect : S → Prop)
    (priorResult : ∀ s, onTheWay s → canIncrease s)
    (maximality : ∀ s, unqualifiedlyPerfect s → ¬ canIncrease s) :
    ∀ s, onTheWay s → ¬ unqualifiedlyPerfect s := fun s h p => maximality s p (priorResult s h)

/-- II-II.24.8, s. c.. The sed contra applies Augustine’s description of a strengthened charity to the desire Paul expresses while alive. -/
theorem augustines_test_of_mature_charity_can_be_met_in_pauls_earthly_desire_to_be_with_christ
    {P : Type}
    (livesHere longsToBeWithChrist matureLove : P → Prop)
    (paul : P)
    (earthly : livesHere paul)
    (paulineDesire : longsToBeWithChrist paul)
    (augustine : ∀ p, longsToBeWithChrist p → matureLove p) :
    ∃ p, livesHere p ∧ matureLove p := ⟨paul, earthly, augustine paul paulineDesire⟩

/-- II-II.24.8, ad 1. The gloss on Philippians distinguishes the perfection of the pilgrim from that of someone who has reached the destination. -/
theorem being_a_perfect_wayfarer_is_consistent_with_not_having_arrived_at_the_goal
    {P : Type}
    (perfectAsPilgrim hasArrived : P → Prop)
    (paul : P)
    (pilgrimage : perfectAsPilgrim paul)
    (ongoing : ¬ hasArrived paul) :
    ¬ (∀ p, perfectAsPilgrim p → hasArrived p) := fun h => ongoing (h paul pilgrimage)

/-- II-II.24.8, ad 2. The reply places venial fault in opposition to an act as distinct from opposition to the habit itself. -/
theorem an_obstacle_to_a_particular_act_need_not_destroy_the_habit_already_present
    {P : Type}
    (retainsCharity actImpeded lostHabit : P → Prop)
    (pilgrim : P)
    (habit : retainsCharity pilgrim)
    (lapse : actImpeded pilgrim)
    (loss : ∀ p, lostHabit p → ¬ retainsCharity p) :
    ¬ (∀ p, actImpeded p → lostHabit p) := fun h => loss pilgrim (h pilgrim lapse) habit

/-- II-II.24.8, ad 3. The reply denies the equation of perfection fitting to the earthly state with perfection without qualification. -/
theorem relative_perfection_on_the_way_can_coexist_with_room_to_grow
    {S : Type}
    (perfectForWay hasFurtherDegree : S → Prop)
    (mature : S)
    (stage : perfectForWay mature)
    (advance : hasFurtherDegree mature) :
    ¬ (∀ s, perfectForWay s → ¬ hasFurtherDegree s) := fun h => h mature stage advance

end Aquinas.GrowthAndPerfectCharityDisputed
