import Scholasticism.Aquinas.PrecedenceOfTheTwoLives
import Scholasticism.Aquinas.TheMoralActTheTeachersHearerAndTheFutureExerciseOfJusticeDisputed

namespace Aquinas.TheTwoSistersTheMeasureOfMeritAndTheOrderOfLearningDisputed

inductive SistersPart where | hospitality | hearing deriving DecidableEq
def enduringPart : SistersPart → Bool | .hospitality => false | .hearing => true
def greaterByPermanence (a b : SistersPart) : Prop :=
  enduringPart a = true ∧ enduringPart b = false

open Aquinas.PrecedenceOfTheTwoLives

/-- II-II.182.1, arg. 1. The objection applies a maxim from the Topics to ecclesial office. Given a superior office appropriated to one of the lives and the proposed principle that such ownership determines rank, its conclusion follows. The reply challenges the appropriation of the superior office to action alone. -/
theorem the_rank_of_a_prelate_can_establish_an_order_of_lives_only_with_a_rule_transferring_rank_to_the_work
    {P L : Type}
    (attends : P → L → Prop)
    (ranks : L → L → Prop)
    (prelate : P)
    (action contemplation : L)
    (officeWork : attends prelate action)
    (inference : ∀ l, attends prelate l → ranks l contemplation) :
    ranks action contemplation := inference _ officeWork

/-- II-II.182.1, ad 1. Gregory requires the ruler to excel in both action and contemplation. The same officeholder attending to both supplies a counterexample to a scheme that assigns every officer attending to action exclusively to action. -/
theorem gregorys_requirement_that_a_ruler_contemplate_blocks_the_identification_of_office_with_action_alone
    {P L : Type}
    (attends : P → L → Prop)
    (prelate : P)
    (action contemplation : L)
    (pastoralRule : attends prelate action ∧ attends prelate contemplation)
    (distinct : action ≠ contemplation) :
    ¬ (∀ l, attends prelate l → l = action) := fun exclusive => distinct (exclusive _ pastoralRule.2).symm

/-- II-II.182.1, arg. 2. The objection interprets the instruction to Moses in Exodus 19 as direct authority over the activity of seeing. If this classification is granted, its principle about the commanding art yields its ranking. The particular command regulates the people’s approach to a boundary. -/
theorem the_order_to_moses_supports_a_claim_of_superiority_only_if_the_command_governs_contemplation_itself
    {L D : Type}
    (issues : L → D → Prop)
    (controls : D → L → Prop)
    (ranks : L → L → Prop)
    (action contemplation : L)
    (charge : D)
    (moses : issues action charge)
    (ambitiousReading : controls charge contemplation)
    (commandArt : ∀ x d y, issues x d → controls d y → ranks x y) :
    ranks action contemplation := commandArt _ _ _ moses ambitiousReading

/-- II-II.182.1, ad 2. The charge to the people orders an outward work. The reply puts the preparatory action under command and relates it to the contemplative end it serves. A command over means by itself confers no command over the act of knowing. -/
theorem commanding_an_outward_preparation_can_serve_an_end_while_leaving_the_act_of_contemplation_free
    {A : Type}
    (commanded prepares : A → Prop)
    (approach contemplation : A)
    (moses : commanded approach ∧ prepares approach)
    (innerFreedom : ¬ commanded contemplation) :
    (∃ a, commanded a ∧ prepares a) ∧ approach ≠ contemplation := ⟨⟨approach,moses⟩,fun eq => innerFreedom (eq ▸ moses.1)⟩

/-- II-II.182.1, arg. 3. The objector infers the superiority of active life from legitimate transfers into the prelacy, appealing to Paul’s recommendation of better gifts. The earlier distinction supplies a counterexample to the claim that an absolute ranking determines every particular choice. -/
theorem a_transfer_to_urgent_ministry_can_reverse_the_practical_choice_even_if_contemplation_has_priority_in_itself
    {L C : Type}
    (higher : L → L → Prop)
    (preferIn : C → L → L → Prop)
    (contemplation ministry : L)
    (urgent : C)
    (rankOfEnds : higher contemplation ministry)
    (callToOffice : preferIn urgent ministry contemplation)
    (asymmetry : ∀ c a d, preferIn c a d → ¬ preferIn c d a) :
    higher contemplation ministry ∧ ¬ (∀ c, preferIn c contemplation ministry) := Aquinas.PrecedenceOfTheTwoLives.priority_in_itself_is_compatible_with_a_different_choice_under_urgent_need higher preferIn contemplation ministry urgent rankOfEnds callToOffice asymmetry

/-- II-II.182.1, ad 3. Augustine’s City of God XIX.19 distinguishes a just burden accepted from charity from abandoning the sweetness of truth. Taken together, the newly required task and continued contemplation give a strict expansion of the works of this example. -/
theorem augustines_imposed_burden_adds_a_ministry_to_a_life_that_retains_time_for_truth
    {A : Type}
    (before after : A → Prop)
    (contemplation office : A)
    (original : before contemplation ∧ ¬ before office)
    (retained : ∀ a, before a → after a)
    (newTask : after office) :
    after contemplation ∧ after office ∧ ¬ (∀ a, after a → before a) := ⟨retained _ original.1,newTask,fun subtract => original.2 (subtract _ newTask)⟩

/-- II-II.182.1, s. c.. Luke 10:42 calls Mary’s part good in the Greek and best in Aquinas’s Latin. Augustine’s sermon explains a comparison by the permanence of hearing and the cessation of Martha’s present office. The two-part model proves the strict order by that criterion and exhibits an empty strict order compatible with both parts being good. -/
theorem marys_good_part_can_be_ranked_by_its_permanence_while_the_goodness_of_both_parts_alone_gives_no_strict_order
:
    greaterByPermanence .hearing .hospitality ∧
    (∃ good : SistersPart → Prop, ∃ higher : SistersPart → SistersPart → Prop,
      (∀ p, good p) ∧ (∀ p, ¬ higher p p) ∧ ¬ higher .hearing .hospitality) :=
  ⟨⟨rfl,rfl⟩, fun _ => True, fun _ _ => False, fun _ => True.intro,
    fun _ h => h, fun h => h⟩

/-- II-II.182.2, arg. 1. The objector combines 1 Corinthians 3:8 with Leah’s labor and Rachel’s rest. A rule associating labor with one reward covers a working deed. It does not exclude a distinct good attributable to charity in an act of contemplation. -/
theorem pauls_association_of_labor_and_reward_does_not_identify_every_kind_of_reward_with_the_return_for_toil
    {A : Type}
    (toils loved rewarded : A → Prop)
    (work rest : A)
    (instances : toils work ∧ (loved rest ∧ ¬ toils rest))
    (laborRule : ∀ a, toils a → rewarded a)
    (loveRule : ∀ a, loved a → rewarded a) :
    rewarded work ∧ rewarded rest ∧ ¬ (∀ a, rewarded a → toils a) := ⟨laborRule _ instances.1,loveRule _ instances.2.1,fun h => instances.2.2 (h _ (loveRule _ instances.2.1))⟩

/-- II-II.182.2, ad 1. Aquinas grounds essential merit principally in charity. Labor endured for Christ and freely delighting in divine contemplation indicate charity in different ways. On the stated premises a restful act can possess the ground of essential merit without earning the accidental reward of toil. -/
theorem exterior_labor_as_a_sign_of_charity_and_as_an_occasion_of_accidental_reward_has_two_different_uses
    {A : Type}
    (charity toil essential extra : A → Prop)
    (rest : A)
    (contemplative : charity rest ∧ ¬ toil rest)
    (rootOfMerit : ∀ a, charity a → essential a)
    (accidental : ∀ a, extra a → toil a) :
    essential rest ∧ ¬ extra rest := ⟨rootOfMerit _ contemplative.1,fun h => contemplative.2 (accidental _ h)⟩

/-- II-II.182.2, arg. 2. The objection employs Augustine’s Tractate 124.5 on John 21, where Peter’s action follows and John’s contemplation awaits its fulfillment. Calling the latter by one name across two states does not transfer the lack of scope for growth in the perfected state to the beginning. -/
theorem augustines_figure_of_john_distinguishes_a_contemplation_begun_now_from_its_perfection_at_the_coming
    {T : Type}
    (contemplation perfect growth : T → Prop)
    (here future : T)
    (start : contemplation here ∧ growth here)
    (completion : contemplation future ∧ perfect future)
    (closure : ∀ t, perfect t → ¬ growth t) :
    ¬ perfect here ∧ ¬ growth future ∧ ¬ (∀ t, contemplation t → perfect t) := ⟨fun h => closure _ h start.2,closure _ completion.2,fun h => closure _ (h _ start.1) start.2⟩

/-- II-II.182.2, ad 2. Aquinas identifies perfection, which leaves no place for further progress, as the relevant future condition. Present contemplation can exercise charity with room to advance. Distinct conditions explain how it can have merit here before its fulfillment. -/
theorem there_is_room_for_present_merit_while_the_charitable_exercise_of_contemplation_can_still_grow
    {T : Type}
    (grows loves merits perfect : T → Prop)
    (here there : T)
    (exercise : grows here ∧ loves here)
    (meritRule : ∀ t, grows t → loves t → merits t)
    (attained : perfect there)
    (closure : ∀ t, perfect t → ¬ grows t) :
    merits here ∧ ¬ grows there := ⟨meritRule _ exercise.1 exercise.2,closure _ attained⟩

/-- II-II.182.2, arg. 3. The objection identifies zeal with a turn to outward ministry. A counterexample to the implied exclusive classification arises if directing another toward contemplation is an expression of the same zeal and has contemplation for its object. -/
theorem gregorys_zeal_for_souls_names_what_one_offers_without_specifying_every_operation_by_which_it_is_offered
    {A : Type}
    (zeal outward : A → Prop)
    (ministry contemplativeDirection : A)
    (work : zeal ministry ∧ outward ministry)
    (spiritualDirection : zeal contemplativeDirection ∧ ¬ outward contemplativeDirection) :
    zeal ministry ∧ ¬ (∀ a, zeal a → outward a) := ⟨work.1,fun all => spiritualDirection.2 (all _ spiritualDirection.1)⟩

/-- II-II.182.2, ad 3. The reply reads Gregory’s comparison as turning on what the offering contains. Bringing a soul near to God can itself lead to contemplation. A ranking of offerings by this criterion need not put every outward ministry above that exercise. -/
theorem valuing_the_good_of_a_soul_over_exterior_gifts_does_not_rank_every_ministry_above_contemplation
    {A : Type}
    (closer preferred : A → A → Prop)
    (direction gift outwardWork : A)
    (spiritual : closer direction gift)
    (comparison : ∀ a b, closer a b → preferred a b)
    (limits : ¬ preferred outwardWork direction) :
    preferred direction gift ∧ ¬ (∀ a, preferred a gift → preferred outwardWork a) := ⟨comparison _ _ spiritual,fun all => limits (all _ (comparison _ _ spiritual))⟩

/-- II-II.182.2, s. c.. Gregory ascribes great merits to active life and greater ones to contemplation. Aquinas takes this as a comparison of kinds and considers the minister who gives up contemplation for another in a more abundant love of God. The two comparisons have different subjects. -/
theorem gregorys_ranking_of_the_two_kinds_of_merit_leaves_open_the_case_of_a_minister_with_greater_charity
    {P K : Type}
    (kind : P → K)
    (rank : K → K → Prop)
    (greaterLove merit : P → P → Prop)
    (minister student : P)
    (kinds : rank (kind student) (kind minister))
    (exceptional : greaterLove minister student)
    (principal : ∀ a b, greaterLove a b → merit a b) :
    rank (kind student) (kind minister) ∧ merit minister student := Aquinas.PrecedenceOfTheTwoLives.comparison_by_kind_does_not_determine_each_individuals_merit kind rank greaterLove merit minister student kinds exceptional principal

/-- II-II.182.3, arg. 1. The objector combines the psalmist’s injunction to be still with Martha’s present distraction. A contradiction arises if contemplation at that same time requires quiet and occupied attention precludes it. This is a local claim about an interval. -/
theorem marthas_divided_attention_excludes_the_quiet_needed_for_contemplation_while_that_attention_is_divided
    {T : Type}
    (distracted quiet contemplating : T → Prop)
    (now : T)
    (martha : distracted now)
    (occupation : ∀ t, distracted t → ¬ quiet t)
    (condition : ∀ t, contemplating t → quiet t) :
    ¬ contemplating now := fun h => occupation _ martha (condition _ h)

/-- II-II.182.3, arg. 2. Gregory calls Leah both dim-eyed and fruitful. The objector uses the first feature to exclude an act requiring clear vision. The second feature leaves open a practical benefit during the same occupation. -/
theorem gregorys_image_of_leahs_dim_eyes_concerns_clarity_during_an_occupation
    {T : Type}
    (clear fruitful sees : T → Prop)
    (atWork : T)
    (leah : ¬ clear atWork ∧ fruitful atWork)
    (sight : ∀ t, sees t → clear t) :
    ¬ sees atWork ∧ fruitful atWork := ⟨fun h => leah.1 (sight _ h),leah.2⟩

/-- II-II.182.3, arg. 3. The objector contrasts Martha’s many concerns with Mary’s one. Opposition is proved for simultaneous attention where completely occupying the mind with many concerns excludes concentration on the one. Its scope is the current exercise of attention. -/
theorem exclusive_attention_to_many_things_and_to_one_thing_cannot_each_be_the_same_current_focus
    {T : Type}
    (many single service contemplation : T → Prop)
    (busy : ∀ t, service t → many t)
    (recollect : ∀ t, contemplation t → single t)
    (contrary : ∀ t, many t → ¬ single t) :
    ∀ t, service t → ¬ contemplation t := fun t s c => contrary t (busy t s) (recollect t c)

/-- II-II.182.3, s. c.. Gregory asks whether one can bear an injury with equanimity and respond to gain or loss without excessive joy or grief. Under the reading of the preceding question a deed can remain active while the habituation removes a disturbance of subsequent contemplation. -/
theorem gregorys_trial_in_outward_work_can_prepare_the_person_who_seeks_quiet_attention
    {A : Type}
    (active quiets removes prepares : A → Prop)
    (practice : A)
    (task : active practice)
    (goodExercise : quiets practice)
    (distraction : ∀ a, quiets a → removes a)
    (formation : ∀ a, removes a → prepares a) :
    active practice ∧ prepares practice := Aquinas.TheMoralActTheTeachersHearerAndTheFutureExerciseOfJusticeDisputed.an_active_work_can_prepare_for_contemplation_without_losing_its_own_kind_of_immediate_effect active quiets removes prepares practice task goodExercise distraction formation

/-- II-II.182.3, ad arg.. Aquinas answers all three objections in one paragraph. They concern the occupation itself. Its effect on passion can prepare attention after the work has ended. The earlier result applies with different times and a specified improvement in disposition. -/
theorem the_collected_reply_grants_the_objections_about_present_occupation_and_preserves_the_later_effect_of_moderated_passions
    {T : Type}
    (engaged contemplates regulated : T → Prop)
    (now later : T)
    (work : engaged now)
    (exclusion : ∀ t, engaged t → ¬ contemplates t)
    (formation : regulated later) :
    ¬ contemplates now ∧ regulated later := Aquinas.PrecedenceOfTheTwoLives.exercise_of_service_can_prepare_later_contemplation_while_occupying_present_attention engaged contemplates regulated now later work exclusion formation

/-- II-II.182.4, arg. 1. The objector compares contemplating God and ministering to a neighbor through the order of their loves. If a reason for loving another comes from love of God, an ordering of ends by that explanatory relation places the first love ahead of the second. -/
theorem the_order_in_which_love_of_god_gives_a_reason_for_loving_the_neighbor_can_determine_an_order_of_ends
    {L : Type}
    (reasonFor orders : L → L → Prop)
    (loveGod loveNeighbor : L)
    (forGod : reasonFor loveGod loveNeighbor)
    (ruleOfEnds : ∀ a d, reasonFor a d → orders a d) :
    orders loveGod loveNeighbor := ruleOfEnds _ _ forGod

/-- II-II.182.4, ad 1. Gregory’s example is the person who does what good lies within reach though unable to undertake contemplation. The necessity of practicable works and the possibility of reaching the end without contemplative exercise disprove the claim that all who reach the end must exercise both in the same way. -/
theorem good_works_required_of_everyone_can_precede_the_act_of_contemplation_proper_to_the_perfect
    {P : Type}
    (reaches works contemplates : P → Prop)
    (neighbor : P)
    (accepted : reaches neighbor ∧ ¬ contemplates neighbor)
    (duty : ∀ p, reaches p → works p) :
    works neighbor ∧ ¬ (∀ p, reaches p → contemplates p) := ⟨duty _ accepted.1,fun h => accepted.2 (h _ accepted.1)⟩

/-- II-II.182.4, arg. 2. Gregory describes both a passage toward contemplation and a fruitful return to action. The earlier two-order result gives both relations between the lives. Identifying them would force a self-edge if one also used transitivity across them, although both individual relations are irreflexive. -/
theorem gregorys_return_to_action_need_not_reverse_the_order_by_which_the_contemplative_life_was_acquired
:
    precedesInAcquisition .active .contemplative ∧
    precedesInDirection .contemplative .active ∧
    ¬ (∀ a b, precedesInAcquisition a b → precedesInDirection a b) := by
  obtain ⟨_, _, forward, backward⟩ := Aquinas.PrecedenceOfTheTwoLives.priority_in_acquisition_and_priority_in_direction_can_run_opposite_ways
  exact ⟨forward, backward, fun h => FormOfLife.noConfusion (h _ _ forward).1⟩

/-- II-II.182.4, ad 2. The reply compares learning a habit by actions with performing later actions under the direction of the acquired habit. Taking the previously proved failure of implication, one obtains a specific ordered pair witnessing that the relations do not coincide. -/
theorem the_practice_that_acquires_a_habit_and_the_habit_that_directs_later_practice_exemplify_two_orders
:
    ∃ a b, precedesInAcquisition a b ∧ ¬ precedesInDirection a b := by
  classical
  exact Classical.byContradiction fun h =>
    gregorys_return_to_action_need_not_reverse_the_order_by_which_the_contemplative_life_was_acquired.2.2
      (fun a b before => Classical.byContradiction fun missing => h ⟨a,b,before,missing⟩)

/-- II-II.182.4, arg. 3. Gregory contrasts a person overwhelmed by business with a restless person who fares badly in idleness. If the same assignment benefits one and harms the other in the relevant respect, it cannot be prescribed as beneficial for everyone on those grounds. -/
theorem different_aptitudes_can_make_the_same_assignment_harmful_to_one_person_and_beneficial_to_another
    {P : Type}
    (benefits harmed : P → Prop)
    (restless quietPerson : P)
    (one : benefits restless)
    (other : harmed quietPerson)
    (incompatible : ∀ p, harmed p → ¬ benefits p) :
    restless ≠ quietPerson ∧ ¬ (∀ p, benefits p) := ⟨fun eq => incompatible _ other (eq ▸ one),fun all => incompatible _ other (all _)⟩

/-- II-II.182.4, ad 3. Gregory allows love to move a quiet person to action and fear to restrain a restless one. Aquinas applies the same formative work to two different starting points. The proof specifies the distinct motivational routes and derives a common capacity for preparation. -/
theorem natural_aptitude_and_the_effect_of_training_leave_open_two_different_routes_to_preparation
    {P : Type}
    (movedByLove restrained practiced prepared : P → Prop)
    (quietPerson restless : P)
    (quietRoute : movedByLove quietPerson)
    (restlessRoute : restrained restless)
    (love : ∀ p, movedByLove p → practiced p)
    (fear : ∀ p, restrained p → practiced p)
    (training : ∀ p, practiced p → prepared p) :
    prepared quietPerson ∧ prepared restless := ⟨training _ (love _ quietRoute),training _ (fear _ restlessRoute)⟩

/-- II-II.182.4, s. c.. Gregory asserts temporal priority in the passage from good action to contemplation. For someone who follows that path, a work that prepares contemplation must already precede the attainment. This argument is explicitly indexed to the order of coming to be. -/
theorem gregorys_temporal_priority_follows_when_a_person_reaches_contemplation_through_a_prior_good_work
    {T : Type}
    (earlier prepares : T → T → Prop)
    (work attainment : T)
    (path : prepares work attainment)
    (orderOfAcquisition : ∀ t u, prepares t u → earlier t u)
    (irreversible : ∀ t u, earlier t u → ¬ earlier u t) :
    earlier work attainment ∧ ¬ earlier attainment work := ⟨orderOfAcquisition _ _ path,irreversible _ _ (orderOfAcquisition _ _ path)⟩

end Aquinas.TheTwoSistersTheMeasureOfMeritAndTheOrderOfLearningDisputed
