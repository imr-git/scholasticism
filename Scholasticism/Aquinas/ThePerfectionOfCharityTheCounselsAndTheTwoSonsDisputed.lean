import Scholasticism.Aquinas.CharityAndTheStateOfPerfection
import Scholasticism.Lombard.OrderedAffectionAndEnemiesArguments
import Scholasticism.Aquinas.TheThreeInteriorPowersAndTheCommandOfExteriorActsDisputed
import Scholasticism.Aquinas.UprightnessTheDividedWorkAndTheThreeStagesOfFreedomDisputed

namespace Aquinas.ThePerfectionOfCharityTheCounselsAndTheTwoSonsDisputed

/-- II-II.184.1, arg. 1. First Corinthians 14:20 commends mature understanding alongside innocence of malice. Classifying an act by its cognitive subject distinguishes it from affection. The inference to independence from charity would require ruling out influence between acts of the two powers. -/
theorem pauls_call_to_be_mature_in_understanding_concerns_a_different_power_from_the_affection_in_which_charity_resides
    {P : Type}
    (knows loves : P → Prop)
    (judges : P)
    (understands : knows judges)
    (noCurrentAffection : ¬ loves judges) :
    ¬ (∀ p, knows p → loves p) := fun h => noCurrentAffection (h _ understands)

/-- II-II.184.1, ad 1. The reply reads 1 Corinthians 14 together with Paul’s call for agreement in 1 Corinthians 1:10. Charity can bring persons into consent while the truth remains the measure of their shared judgment. The conclusion is limited to agreement with the truth under the stated premises. -/
theorem accord_in_truth_can_depend_on_charitys_role_in_bringing_minds_to_consent
    {P : Type}
    (charity consent trueJudgment accord : P → Prop)
    (assemblyMember : P)
    (love : charity assemblyMember)
    (agreement : ∀ p, charity p → consent p)
    (truth : trueJudgment assemblyMember)
    (standard : ∀ p, consent p → trueJudgment p → accord p) :
    accord assemblyMember := standard _ (agreement _ love) truth

/-- II-II.184.1, arg. 2. Ephesians 6 names justice, faith and truth. The objector establishes that more than one virtue can belong to the Christian life. This refutes treating charity as the only virtue present, while leaving open its priority in regard to the end. -/
theorem pauls_armor_image_supplies_multiple_virtues_where_the_objector_negates_a_single_exclusive_constituent
    {V : Type}
    (belongs : V → Prop)
    (justice faith : V)
    (justiceGiven : belongs justice)
    (faithGiven : belongs faith)
    (distinguished : justice ≠ faith) :
    (∃ v w, belongs v ∧ belongs w ∧ v ≠ w) ∧ ¬ (∀ v w, belongs v → belongs w → v = w) := ⟨⟨justice,faith,justiceGiven,faithGiven,distinguished⟩,fun all => distinguished (all _ _ justiceGiven faithGiven)⟩

/-- II-II.184.1, ad 2. Aquinas distinguishes the perfection constitutive of Christian life from perfection in a particular quality. The underlying proof taken from 1 John relates charity to union and union to the mind’s end. This gives the ground for ranking charity without denying other excellences. -/
theorem attainment_of_the_end_through_union_with_god_supplies_a_different_ground_of_perfection_from_a_particular_virtue
    {P : Type}
    (charity united reaches : P → Prop)
    (person : P)
    (love : charity person)
    (communion : ∀ p, charity p → united p)
    (properEnd : ∀ p, united p → reaches p) :
    reaches person := Aquinas.CharityAndTheStateOfPerfection.attaining_the_last_end_through_charity_explains_its_place_in_perfection charity united reaches person love communion properEnd

/-- II-II.184.1, arg. 3. The objection uses James 1:4 and the specification of habits through acts. An act of endurance can be a perfect operation of patience. Extending this one characterization to every excellent act requires a separate premise. -/
theorem the_perfect_work_named_by_james_identifies_an_act_of_patience_without_making_every_perfect_work_one_of_endurance
    {A : Type}
    (patient excellent : A → Prop)
    (endurance otherAct : A)
    (james : patient endurance ∧ excellent endurance)
    (other : excellent otherAct ∧ ¬ patient otherAct) :
    excellent endurance ∧ ¬ (∀ a, excellent a → patient a) := ⟨james.2,fun all => other.2 (all _ other.1)⟩

/-- II-II.184.1, ad 3. Aquinas reads James together with Romans 8:35 on tribulation’s inability to separate the person from Christ’s love. On his account abundant love can produce patient endurance in the particular trial. Cause and expression occupy different places in the explanation. -/
theorem patient_endurance_can_express_the_love_preserved_through_an_affliction
    {P : Type}
    (loves tried endures retains : P → Prop)
    (believer : P)
    (love : loves believer)
    (hardship : tried believer)
    (patience : ∀ p, loves p → tried p → endures p)
    (perseverance : ∀ p, loves p → endures p → retains p) :
    endures believer ∧ retains believer := ⟨patience _ love hardship,perseverance _ love (patience _ love hardship)⟩

/-- II-II.184.1, s. c.. Colossians 3:14 calls charity the bond of perfection. Aquinas reads the bond as ordering the virtues to a common unity. Distinct virtues can therefore retain distinct acts while sharing a common end through charity. -/
theorem the_bond_of_perfection_in_colossians_can_unite_different_virtues_in_their_orientation_to_one_end
    {V E : Type}
    (directed : V → E → Prop)
    (boundByLove : V → Prop)
    (faith justice : V)
    (endOfLove : E)
    (two : faith ≠ justice ∧ boundByLove faith ∧ boundByLove justice)
    (bond : ∀ v, boundByLove v → directed v endOfLove) :
    ∃ v w, v ≠ w ∧ directed v endOfLove ∧ directed w endOfLove := ⟨faith,justice,two.1,bond _ two.2.1,bond _ two.2.2⟩

/-- II-II.184.2, arg. 1. First Corinthians 13 is deployed by contraposition. If the future perfection excludes partial knowledge and the partial mode still occurs in this life, that future mode is absent here. This does not yet distinguish other senses of perfection. -/
theorem pauls_cessation_of_the_partial_excludes_the_complete_future_mode_as_long_as_faith_and_hope_remain_in_their_present_mode
    {T : Type}
    (partialMode heavenly : T → Prop)
    (way : T)
    (wayfaring : partialMode way)
    (paul : ∀ t, heavenly t → ¬ partialMode t) :
    ¬ heavenly way := fun h => paul _ h wayfaring

/-- II-II.184.2, ad 1. The reply restricts the Pauline promise to the perfection of the homeland. The earlier proof on 1 Corinthians 13 shows precisely how charity can endure from pilgrimage to fulfillment while its partial mode ceases. Present and future charity are compatible with a difference of perfection. -/
theorem applying_pauls_promise_to_heaven_leaves_room_for_the_same_charity_to_exist_before_its_present_imperfection_ceases
    {T : Type}
    (way glory : T)
    (love incomplete : T → Prop)
    (here : love way ∧ incomplete way)
    (thenCase : love glory ∧ ¬ incomplete glory) :
    (love way ∧ love glory) ∧ ¬ (∀ t, love t → incomplete t) := Aquinas.TheDelightOfTheWayfarerAndTheCharityThatEnduresDisputed.the_enduring_charity_of_contemplation_does_not_require_the_wayfarers_present_mode_to_persist way glory love incomplete here thenCase

/-- II-II.184.2, arg. 2. The objection takes lacking nothing without qualification and applies James 3:2 and the psalm of divine knowledge. The syllogism works for faultlessness under that definition. Aquinas’s reply specifies a different standard for those perfect in this life. -/
theorem if_having_no_fault_whatever_is_required_then_the_faults_mentioned_by_james_exclude_that_perfection_here
    {P : Type}
    (earthly offends faultless : P → Prop)
    (james : ∀ p, earthly p → offends p)
    (absence : ∀ p, faultless p → ¬ offends p) :
    ∀ p, earthly p → ¬ faultless p := fun p here perfect => absence p perfect (james p here)

/-- II-II.184.2, ad 2. Aquinas treats venial faults as compatible with maturity here and as defects relative to heaven. The earlier result makes the difference explicit for a mature person with room for further growth. The result neither predicts a fault of every kind nor lowers the standard for heaven. -/
theorem the_mature_wayfarers_remaining_weakness_does_not_erase_the_distinction_between_earthly_and_heavenly_perfection
    {P : Type}
    (mature room : P → Prop)
    (person : P)
    (way : mature person)
    (shortOfHeaven : room person) :
    ¬ (∀ p, mature p → ¬ room p) := Aquinas.GrowthAndPerfectCharityDisputed.relative_perfection_on_the_way_can_coexist_with_room_to_grow mature room person way shortOfHeaven

/-- II-II.184.2, arg. 3. The objection distinguishes actual from habitual love. Even an agent ready toward each neighbor may lack an occurrent act toward one particular neighbor now. The universal quantifier over possible recipients must be kept distinct from the universal quantifier over present acts. -/
theorem habitual_readiness_toward_all_neighbors_does_not_mean_actually_attending_to_every_individual_at_once
    {P : Type}
    (ready attends : P → Prop)
    (absentNeighbor : P)
    (habit : ∀ p, ready p)
    (attention : ¬ attends absentNeighbor) :
    (∃ p, ready p ∧ ¬ attends p) ∧ ¬ (∀ p, attends p) := ⟨⟨absentNeighbor,habit _,attention⟩,fun h => attention (h _)⟩

/-- II-II.184.2, ad 3. Aquinas cites Augustine’s Enchiridion 73 for the scope of mature love and separately distinguishes its intensity and effects. Lombard III.30 c.1 quotes the same passage and distinguishes extension from intensity. The earlier result supplies a strict extension to the enemy compatible with greater intensity toward the friend. Aquinas’s own illustrations of costly love address a further question. -/
theorem augustines_extension_of_love_to_an_enemy_is_distinct_from_the_intensity_shown_by_what_a_person_will_bear
:
    ∀ {P : Type} (friend enemy : P) (narrow broad : P → Prop) (intensity : P → Nat),
      narrow friend → (∀ p, narrow p → broad p) →
      (broad enemy ∧ ¬ narrow enemy) → intensity enemy < intensity friend →
      (∃ p, broad p ∧ ¬ narrow p) ∧ ¬ (intensity friend ≤ intensity enemy) := by
  intro P friend enemy narrow broad intensity old inclusion added degree
  have exampleCase := Lombard.a_wider_love_can_encompass_an_enemy_without_claiming_that_the_enemy_is_loved_more_intensely
    friend enemy narrow broad intensity old inclusion added degree
  exact ⟨exampleCase.2.1,Nat.not_le_of_gt exampleCase.2.2⟩

/-- II-II.184.2, s. c.. The counterargument reads Matthew 5:48 with the premise that a divine command does not direct its subjects to an impossibility. This gives attainability under the applicable description. Identifying its sense with an absolutely exhaustive act of love would require a further premise. -/
theorem matthews_call_to_perfection_presupposes_an_attainable_sense_on_the_principle_that_divine_law_does_not_command_the_impossible
    {G : Type}
    (commanded attainable : G → Prop)
    (goal : G)
    (matthew : commanded goal)
    (law : ∀ g, commanded g → attainable g) :
    attainable goal := law _ matthew

/-- II-II.184.3, arg. 1. The objection treats the counsel to the rich young man as showing what perfection consists in. Given the instruction to relinquish possessions as a means of following, it yields a route to an end. A relation between means and end allows them to be different. -/
theorem matthews_instruction_to_sell_and_follow_establishes_a_route_to_perfection_only_with_an_account_of_the_end
    {A : Type}
    (enables : A → A → Prop)
    (renunciation following : A)
    (matthew : enables renunciation following)
    (distinct : renunciation ≠ following) :
    ∃ a e, enables a e ∧ a ≠ e := ⟨renunciation,following,matthew,distinct⟩

/-- II-II.184.3, ad 1. Jerome distinguishes leaving possessions from following Christ. Ambrose locates following in the affection of the mind. In Aquinas’s application the concrete counsel can serve the end by removing a hindrance to it. -/
theorem the_sale_of_possessions_can_remove_a_hindrance_to_the_following_that_jesus_commands
    {C O : Type}
    (removes : C → O → Prop)
    (distracts : O → Prop)
    (assists : C → Prop)
    (sale : C)
    (care : O)
    (release : removes sale care)
    (hindrance : distracts care)
    (instrument : ∀ c obstacle, removes c obstacle → distracts obstacle → assists c) :
    assists sale := Aquinas.CharityAndTheStateOfPerfection.a_counsel_can_remove_an_obstacle_to_the_fulfillment_of_a_precept removes distracts assists sale care release hindrance instrument

/-- II-II.184.3, arg. 2. The objector supposes that making perfection the object of a universal precept makes the highest perfection necessary to everyone. If a person fulfills the precept in one admitted degree while lacking the highest attainment, the proposed implication fails. -/
theorem the_inference_from_a_universal_precept_to_universal_highest_attainment_needs_an_extra_premise_about_its_fulfillment
    {P : Type}
    (fulfills highest : P → Prop)
    (beginner : P)
    (obedience : fulfills beginner)
    (lower : ¬ highest beginner) :
    ¬ (∀ p, fulfills p → highest p) := fun h => lower (h _ obedience)

/-- II-II.184.3, ad 2. Augustine’s runner needs to know the finish. Aquinas sets the lowest degree at loving nothing above, against or equally with God. A person attaining that degree has met the condition of obedience even where the same precept still directs that person to greater perfection. -/
theorem a_precept_can_point_toward_the_final_degree_while_one_who_reaches_its_lowest_permitted_degree_escapes_transgression
    {P : Type}
    (minimum highest transgress : P → Prop)
    (pilgrim : P)
    (beginning : minimum pilgrim ∧ ¬ highest pilgrim)
    (ruleAtThreshold : ∀ p, minimum p → ¬ transgress p) :
    ¬ transgress pilgrim ∧ ¬ (∀ p, ¬ highest p → transgress p) := ⟨ruleAtThreshold _ beginning.1,fun h => ruleAtThreshold _ beginning.1 (h _ beginning.2)⟩

/-- II-II.184.3, arg. 3. The objection appeals to Augustine on charity’s beginning, increase and perfection, and John 14 on keeping Christ’s word. The earlier proof on growth shows why the classification as a beginner does not exclude present advance. Thus the precept can already bear on that person before mature attainment. -/
theorem a_person_can_already_be_observing_the_commandment_while_charity_is_at_its_beginning_and_still_grows
    {P : Type}
    (beginner grows : P → Prop)
    (person : P)
    (beginning : beginner person)
    (movement : grows person) :
    ¬ (∀ p, beginner p → ¬ grows p) := Aquinas.StagesAndLossOfCharityDisputed.progress_by_a_beginner_refutes_the_claim_that_beginners_never_make_progress beginner grows person beginning movement

/-- II-II.184.3, ad 3. Aquinas compares birth with later development. The requisite ordering of love belongs to charity already. A later renunciation of something lawful can permit freer attention to God. Distinguishing these two accomplishments prevents maturity from becoming a condition of the very first act. -/
theorem having_the_form_of_charity_at_its_beginning_can_precede_the_freedom_gained_through_further_growth
    {T : Type}
    (charity primary laterFreedom : T → Prop)
    (beginning maturity : T)
    (entry : charity beginning ∧ ¬ laterFreedom beginning)
    (growth : charity maturity ∧ laterFreedom maturity)
    (essential : ∀ t, charity t → primary t) :
    primary beginning ∧ laterFreedom maturity ∧ ¬ (∀ t, primary t → laterFreedom t) := ⟨essential _ entry.1,growth.2,fun h => entry.2 (h _ (essential _ entry.1))⟩

/-- II-II.184.3, s. c.. Aquinas joins Deuteronomy 6:5 and Leviticus 19:18 under Matthew 22:40. For the first command the earlier examination of whole heart, soul and mind gives an account of the reach of the injunction. The formal application selects the inward scope and its extension to acts which obey that intention. Love of the neighbor is the separately specified second precept. -/
theorem the_wholehearted_command_places_the_end_within_the_precept_and_claims_the_acts_by_which_the_intention_is_carried_out
    {I E F : Type}
    (intellect will memory : F)
    (power : I → F)
    (inward : I → Prop)
    (executes : E → I)
    (outward : E → Prop)
    (ranger : ∀ i, power i = intellect ∨ power i = will ∨ power i = memory)
    (knowing : ∀ i, power i = intellect → inward i)
    (volition : ∀ i, power i = will → inward i)
    (recalling : ∀ i, power i = memory → inward i)
    (obedience : ∀ e, inward (executes e) → outward e) :
    (∀ i, inward i) ∧ (∀ e, outward e) := Aquinas.TheThreeInteriorPowersAndTheCommandOfExteriorActsDisputed.the_gloss_on_the_three_interior_powers_and_the_obedience_of_exterior_acts_have_distinct_scopes intellect will memory power inward executes outward ranger knowing volition recalling obedience

/-- II-II.184.4, arg. 1. The objection moves from the fixed condition reached by bodily growth to an acquired spiritual condition. For the comparison to establish a public state as well, the inward attainment would have to involve an outward undertaking. An instance of growth without such a profession blocks that extension. -/
theorem the_analogy_between_bodily_maturity_and_spiritual_maturity_supports_an_interior_state_before_any_public_obligation_is_considered
    {P : Type}
    (inwardMaturity outwardProfession : P → Prop)
    (person : P)
    (growth : inwardMaturity person)
    (noProfession : ¬ outwardProfession person) :
    ¬ (∀ p, inwardMaturity p → outwardProfession p) := fun h => noProfession (h _ growth)

/-- II-II.184.4, ad 1. The reply distinguishes the inner condition under divine judgment from an ecclesial state assessed through exterior facts. An increase in one while the latter remains fixed supplies a concrete failure of the inference across these two orders. -/
theorem the_temporal_growth_by_which_a_person_matures_inwardly_need_not_change_what_is_publicly_undertaken
    {T I E : Type}
    (inner : T → I)
    (exterior : T → E)
    (earlier later : T)
    (growth : inner earlier ≠ inner later)
    (sameProfession : exterior earlier = exterior later) :
    ¬ (∀ a d, inner a ≠ inner d → exterior a ≠ exterior d) := fun change => change _ _ growth sameProfession

/-- II-II.184.4, arg. 2. The objection compares the passage from sin to grace with the passage from lesser to greater grace. The latter can have the same predicate of grace at both ends while the former does not. Calling both a change therefore leaves open their different effects on standing. -/
theorem a_transition_out_of_a_contrary_and_a_later_increase_in_the_same_quality_can_be_changes_of_distinct_kinds
    {T : Type}
    (grace : T → Prop)
    (unconverted converted grown : T)
    (former : ¬ grace unconverted)
    (first : grace converted)
    (later : grace grown) :
    (grace converted ∧ grace grown) ∧ unconverted ≠ converted := ⟨⟨first,later⟩,fun eq => former (eq ▸ first)⟩

/-- II-II.184.4, ad 2. Aquinas describes the transition from sin to grace as release from servitude, and distinguishes a simple increase of grace from assuming an additional obligation. The two moments of charitable growth share liberty when both lie on the free side of the original transition. -/
theorem growth_within_grace_can_leave_intact_the_liberty_already_received_at_conversion
    {T : Type}
    (grace free : T → Prop)
    (beginning maturity : T)
    (beginningGrace : grace beginning)
    (laterGrace : grace maturity)
    (release : ∀ t, grace t → free t) :
    free beginning ∧ free maturity := ⟨release _ beginningGrace,release _ laterGrace⟩

/-- II-II.184.4, arg. 3. The objection links Proverbs 10 on charity’s covering offenses to the acquisition of freedom. If charity removes the condition grounding that servitude, the conclusion concerns freedom in that respect. A new public profession is no premise in this inference. -/
theorem charitys_release_from_sin_concerns_what_previously_bound_the_person
    {P : Type}
    (charity bondage released : P → Prop)
    (person : P)
    (love : charity person)
    (removal : ∀ p, charity p → ¬ bondage p)
    (spiritualCondition : ∀ p, ¬ bondage p → released p) :
    released person := spiritualCondition _ (removal _ love)

/-- II-II.184.4, ad 3. The reply distinguishes the change effected by charity from its further increase. A later moment with greater love and continued spiritual freedom does not include a transition from bondage if the earlier moment was already free of it. -/
theorem once_the_condition_of_servitude_has_ceased_further_increase_of_charity_need_not_mark_a_second_release
    {T : Type}
    (bound advanced : T → Prop)
    (before after : T)
    (beforeFree : ¬ bound before)
    (afterGrowth : advanced after ∧ ¬ bound after) :
    advanced after ∧ ¬ (bound before ∧ ¬ bound after) := ⟨afterGrowth.1,fun h => beforeFree h.1⟩

/-- II-II.184.4, s. c.. The counterargument cites bad bishops or religious as instances of a state without interior perfection, then suggests the converse. One such instance alone cannot imply the converse. Matthew 21 supplies two directions in the response. An explicit single-example model and the already established two-son model distinguish the inferences. -/
theorem a_failed_profession_supplies_only_one_direction_until_the_second_son_provides_the_converse_witness
:
    (∃ profess fulfills : Bool → Bool,
        (∃ p, profess p = true ∧ fulfills p = false) ∧
          ¬ (∃ q, profess q = false ∧ fulfills q = true)) ∧
    (∃ profess fulfills : Bool → Bool,
        (∃ p, profess p = true ∧ fulfills p = false) ∧
          (∃ q, profess q = false ∧ fulfills q = true)) := by
  constructor
  · exact ⟨fun _ => true,fun _ => false,⟨true,rfl,rfl⟩,fun ⟨_,h,_⟩ => Bool.noConfusion h⟩
  · exact Aquinas.CharityAndTheStateOfPerfection.exterior_profession_and_interior_fulfillment_are_logically_independent

end Aquinas.ThePerfectionOfCharityTheCounselsAndTheTwoSonsDisputed
