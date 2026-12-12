import Scholasticism.Aquinas.DanielsAbstentionTheNeedsOfEmbodiedReasonAndTheAnalogyOfAppetiteDisputed

namespace Aquinas.VoluntarinessOfParticularChoicesAndTheDistinctionFromPublicReproachDisputed

/-- II-II.142.3, arg. 1. The objection compares the vices by the virtues to which they are opposed. Its inference from the rank of fortitude needs an order-preserving relation between a virtue and its opposite. -/
theorem the_higher_place_of_fortitude_yields_a_graver_opposed_vice_only_if_the_order_of_virtues_transfers_to_their_opposites
    {V B : Type}
    (superiorVirtue : V → V → Prop)
    (graverVice : B → B → Prop)
    (opposite : V → B)
    (fortitude temperance : V)
    (ordered : superiorVirtue fortitude temperance)
    (transfer : ∀ x y, superiorVirtue x y → graverVice (opposite x) (opposite y)) :
    graverVice (opposite fortitude) (opposite temperance) := transfer fortitude temperance ordered

/-- II-II.142.3, arg. 2. The objection cites Ethics 7 on unusually strong pressures before comparing pleasure with anger and fear. The prior analysis of softness supplies the limitation on the first step. The relative strength of the particular passions still needs its own argument. -/
theorem aristotles_concession_for_overwhelming_pressure_blocks_an_inference_from_the_mere_fact_of_yielding
    {A : Type}
    (yields weakPressure soft : A → Prop)
    (unusuallyStrong : A)
    (concession : yields unusuallyStrong)
    (impediment : ¬ weakPressure unusuallyStrong)
    (failure : ∀ a, soft a → weakPressure a) :
    ¬ (∀ a, yields a → soft a) := Aquinas.FailuresOfPersistence.yielding_under_overwhelming_pressure_does_not_establish_excessive_softness yields weakPressure soft unusuallyStrong concession impediment failure

/-- II-II.142.3, arg. 3. The objection compares a general desire for survival with the general rejection of an intemperate character. One can both reject that character and still select an enjoyable instance, which defeats the identification of the two judgments. -/
theorem wanting_safety_and_rejecting_a_vicious_identity_order_only_the_desire_for_the_general_end
    {P : Type}
    (seeksSurvival rejectsCharacter choosesPleasure : P → Prop)
    (chooser : P)
    (endOfFear : seeksSurvival chooser)
    (general : rejectsCharacter chooser)
    (individual : choosesPleasure chooser) :
    seeksSurvival chooser ∧ ¬ (∀ p, rejectsCharacter p → ¬ choosesPleasure p) := ⟨endOfFear,fun h => h chooser general individual⟩

/-- II-II.142.3, s. c.. The contrary adopts Aristotle’s comparative judgment. The already proved qualification of a fear-driven choice explains one side. A particular loss the person chooses under pressure can be refused under calm conditions. -/
theorem the_choice_of_a_particular_loss_under_pressure_retains_the_qualification_needed_in_comparing_its_voluntariness_to_enjoyment
    {S A : Type}
    (chooses refuses : S → A → Prop)
    (underDuress atEase : S)
    (loss : A)
    (choice : chooses underDuress loss)
    (normal : refuses atEase loss)
    (opposite : ∀ s a, refuses s a → ¬ chooses s a) :
    chooses underDuress loss ∧ ¬ chooses atEase loss ∧ underDuress ≠ atEase := Aquinas.TheOrderOfFearConsentAndChoiceUnderPressureDisputed.an_action_chosen_under_pressure_can_still_be_refused_in_the_absence_of_that_pressure chooses refuses underDuress atEase loss choice normal opposite

/-- II-II.142.3, ad 1. The reply concedes a loss by the criterion of the common good, while allowing the harder pressure to diminish blame. The distinction of rankings proved in the preceding question applies to these two comparisons. -/
theorem the_common_good_and_the_difficulty_of_resistance_can_order_the_two_failures_differently
    {V : Type}
    (greaterLossToCommonGood moreBlameGivenPressure : V → V → Prop)
    (timidity intemperance : V)
    (publicLoss : greaterLossToCommonGood timidity intemperance)
    (relativeDifficulty : moreBlameGivenPressure intemperance timidity)
    (asymmetric : ∀ x y, moreBlameGivenPressure x y → ¬ moreBlameGivenPressure y x) :
    ¬ (∀ x y, greaterLossToCommonGood x y → moreBlameGivenPressure x y) := Aquinas.TheNeedOfLifeTheGoodOfTheWorkAndTheReachOfTemperanceDisputed.difficulty_and_the_dignity_of_the_good_can_rank_temperance_and_justice_in_different_orders greaterLossToCommonGood moreBlameGivenPressure timidity intemperance publicLoss relativeDifficulty asymmetric

/-- II-II.142.3, ad 2. The reply distinguishes fear for life from fears of other evils. Aquinas sets the pull of pleasure above anger and below the pull of self-preservation. The ranking is an explicit premise about these particular objects. -/
theorem the_difficulty_of_resisting_pleasure_relative_to_anger_leaves_room_for_a_still_stronger_fear_for_ones_life
    (ordinaryAnger attractionToPleasure fearForLife : Nat)
    (comparison : ordinaryAnger < attractionToPleasure)
    (preservation : attractionToPleasure < fearForLife) :
    ordinaryAnger < fearForLife ∧ ¬ fearForLife ≤ attractionToPleasure := ⟨Nat.lt_trans comparison preservation,Nat.not_le_of_lt preservation⟩

theorem opposing_preferences_over_the_general_end_and_the_particular_act_do_not_give_the_same_ranking_of_voluntariness : ∃ (likesGeneral likesParticular : Bool → Bool), likesGeneral true = true ∧ likesParticular true = false ∧ likesGeneral false = false ∧ likesParticular false = true :=
  ⟨id, Bool.not, rfl, rfl, rfl, rfl⟩

/-- II-II.142.4, arg. 1. The objection cites homicide and blasphemy as graver than intemperance and takes reproach as corresponding to the gravity of fault. If the comparison transfers across those measures, the graver case refutes an upper bound for reproach. -/
theorem the_existence_of_a_graver_wrong_excludes_greatest_reproach_only_on_the_assumption_that_reproach_tracks_gravity
    {A : Type}
    (gravity reproach : A → Nat)
    (intemperance graverWrong : A)
    (comparison : gravity intemperance < gravity graverWrong)
    (correspondence : ∀ x y, gravity x < gravity y → reproach x < reproach y) :
    ¬ (∀ a, reproach a ≤ reproach intemperance) := fun bound => Nat.not_le_of_lt (correspondence intemperance graverWrong comparison) (bound graverWrong)

/-- II-II.142.4, arg. 2. The objection argues from common occasions and widespread failure to lower felt shame. Its proposed comparison concerns customary human opinion, leaving the moral properties of the acts unmeasured. -/
theorem the_frequency_of_a_fault_can_reduce_felt_shame_given_an_additional_connection_to_public_opinion
    {A : Type}
    (moreFrequent lessPublicShame : A → A → Prop)
    (ordinary rare : A)
    (practice : moreFrequent ordinary rare)
    (habituation : ∀ x y, moreFrequent x y → lessPublicShame x y) :
    lessPublicShame ordinary rare := habituation ordinary rare practice

/-- II-II.142.4, arg. 3. The objection invokes Ethics 7 and its classification of ordinary and extraordinary desires. Any example Aquinas ranks above ordinary intemperance refutes the unqualified maximality claim when both are included in the comparison. -/
theorem an_example_outside_aristotles_named_class_can_defeat_an_unrestricted_upper_bound_on_reproach
    {A : Type}
    (ordinaryHumanPassion : A → Prop)
    (reproach : A → Nat)
    (intemperance exceptionalCase : A)
    (domain : ordinaryHumanPassion intemperance)
    (more : reproach intemperance < reproach exceptionalCase) :
    ordinaryHumanPassion intemperance ∧ ¬ (∀ a, reproach a ≤ reproach intemperance) := ⟨domain,fun h => Nat.not_le_of_lt more (h exceptionalCase)⟩

/-- II-II.142.4, s. c.. The contrary cites Ethics 3. The respondeo relates reproach to the rational beauty of human action. The earlier result gives the selected rationale for that attribution with the account of beauty explicitly assumed. -/
theorem the_lack_of_visible_rational_order_supplies_the_ground_for_aristotles_ascription_of_reproach
    {A : Type}
    (obscuresReason lacksBeauty reproachable : A → Prop)
    (excess : A)
    (matter : obscuresReason excess)
    (clarity : ∀ a, obscuresReason a → lacksBeauty a)
    (judgment : ∀ a, lacksBeauty a → reproachable a) :
    reproachable excess := Aquinas.FailuresOfTemperance.the_loss_of_rational_measure_explains_a_ground_of_reproach obscuresReason lacksBeauty reproachable excess matter clarity judgment

theorem gregory_can_ascribe_greater_infamy_and_lesser_guilt_to_the_same_fault_when_the_two_judgments_answer_different_questions : ∃ (guilt infamy : Bool → Nat), guilt false < guilt true ∧ infamy true < infamy false :=
  ⟨fun x => if x then 4 else 1,fun x => if x then 2 else 3,by decide⟩

/-- II-II.142.4, ad 2. Aquinas distinguishes opinion changed by familiarity from the nature of the fault. Modeling intrinsic judgment as a function of the act alone allows the same act to receive different ratings from two communities. -/
theorem a_change_in_public_shame_under_custom_can_occur_while_the_kind_of_act_and_its_intrinsic_evaluation_stay_fixed
    {A C : Type}
    (judged : C → A → Nat)
    (intrinsic : A → Nat)
    (familiar unfamiliar : C)
    (sameAct : A)
    (custom : judged familiar sameAct < judged unfamiliar sameAct) :
    ¬ (∀ c, judged c sameAct = intrinsic sameAct) := fun h => Nat.ne_of_lt custom ((h familiar).trans (h unfamiliar).symm)

/-- II-II.142.4, ad 3. The reply restricts its superlative to a named class. In Aquinas’s historical classifications a further case can exceed the bound for the class. The proof deduces only that the further case lies outside the quantified class. -/
theorem the_bound_on_reproach_among_ordinary_passions_does_not_bound_what_aquinas_classes_beyond_that_domain
    {A : Type}
    (ordinary : A → Prop)
    (estimate : A → Nat)
    (intemperance furtherCase : A)
    (within : ∀ a, ordinary a → estimate a ≤ estimate intemperance)
    (beyond : estimate intemperance < estimate furtherCase) :
    ¬ ordinary furtherCase := fun h => Nat.not_le_of_lt beyond (within furtherCase h)

end Aquinas.VoluntarinessOfParticularChoicesAndTheDistinctionFromPublicReproachDisputed
