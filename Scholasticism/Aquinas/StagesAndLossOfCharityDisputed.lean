import Scholasticism.Aquinas.GrowthAndPerfectCharityDisputed

namespace Aquinas.StagesAndLossOfCharityDisputed

/-- II-II.24.9, arg. 1. The objection observes many intermediate degrees where the division names one intermediate stage. -/
theorem many_intermediate_degrees_refute_a_threefold_scheme_only_if_each_degree_must_be_a_different_stage
    {D S : Type}
    (stage : D → S)
    (first second : D)
    (middle : S)
    (distinctDegrees : first ≠ second)
    (coarseDivision : stage first = middle ∧ stage second = middle) :
    ¬ (∀ x y, stage x = stage y → x = y) := fun h => distinctDegrees (h first second (coarseDivision.1.trans coarseDivision.2.symm))

/-- II-II.24.9, arg. 2. The objection notes that someone can begin to grow at the very inception of charity. -/
theorem progress_by_a_beginner_refutes_the_claim_that_beginners_never_make_progress
    {P : Type}
    (beginner makesProgress : P → Prop)
    (person : P)
    (beginning : beginner person)
    (growth : makesProgress person) :
    ¬ (∀ p, beginner p → ¬ makesProgress p) := fun h => h person beginning growth

/-- II-II.24.9, arg. 3. The preceding result about growth in this life provides a mature earthly case with further progress. -/
theorem growth_of_the_mature_refutes_defining_earthly_maturity_as_the_absence_of_all_progress
    {P : Type}
    (mature canAdvance : P → Prop)
    (person : P)
    (maturity : mature person)
    (priorResult : canAdvance person) :
    ¬ (∀ p, mature p → ¬ canAdvance p) := fun h => h person maturity priorResult

/-- II-II.24.9, s. c.. The commentary on First John gives the progression from birth and nourishment through strengthening to perfection. -/
theorem augustines_image_of_birth_nourishment_and_strength_assigns_one_stage_between_origin_and_perfection
    {S : Type}
    (nextInDescription : S → S → Prop)
    (nascent strengthened mature : S)
    (firstStep : nextInDescription nascent strengthened)
    (secondStep : nextInDescription strengthened mature) :
    ∃ s, nextInDescription nascent s ∧ nextInDescription s mature := ⟨strengthened, firstStep, secondStep⟩

/-- II-II.24.9, ad 1. Aquinas compares degrees of increase with divisions of a continuum under beginning, middle and end. The chosen proof addresses multiplicity inside a single category. -/
theorem a_threefold_division_of_roles_can_include_arbitrarily_many_instances_in_its_middle_role
    {D S : Type}
    (category : D → S)
    (middle : S)
    (middleDegree : D → Prop)
    (scope : ∀ d, middleDegree d → category d = middle) :
    ∀ x y, middleDegree x → middleDegree y → category x = category y := fun x y hx hy => (scope x hx).trans (scope y hy).symm

/-- II-II.24.9, ad 2. The reply illustrates simultaneous concerns by the builders of Jerusalem working and keeping guard, while stages are distinguished by the principal concern. -/
theorem building_and_keeping_guard_can_coincide_despite_one_concern_having_priority
    {P : Type}
    (builds guards hasPrincipalGuardingConcern : P → Prop)
    (worker : P)
    (ezraReading : builds worker ∧ guards worker)
    (priority : hasPrincipalGuardingConcern worker) :
    ¬ (∀ p, hasPrincipalGuardingConcern p → ¬ builds p) := fun h => h worker priority ezraReading.1

/-- II-II.24.9, ad 3. Beginners and the mature both seek God. The reply distinguishes their chief occupation as resisting faults or cleaving to God. -/
theorem shared_progress_does_not_cancel_the_difference_between_the_principal_concerns_of_beginning_and_maturity
    {S C : Type}
    (chiefCare : S → C)
    (beginner mature : S)
    (avoidingFall cleaving : C)
    (first : chiefCare beginner = avoidingFall)
    (last : chiefCare mature = cleaving)
    (difference : avoidingFall ≠ cleaving) :
    beginner ≠ mature := Aquinas.CharityAndGrowth.distinct_principal_concerns_mark_stages_of_charity chiefCare beginner mature avoidingFall cleaving first last difference

/-- II-II.24.10, arg. 1. The objection moves from the contrariety of increase and diminution to their joint availability for charity. -/
theorem admitting_an_increase_implies_possible_decrease_only_if_the_subject_admits_both_contraries
    {H : Type}
    (admitsIncrease admitsDecrease : H → Prop)
    (charity : H)
    (growth : admitsIncrease charity)
    (symmetricPossibility : ∀ h, admitsIncrease h → admitsDecrease h) :
    admitsDecrease charity := symmetricPossibility charity growth

/-- II-II.24.10, arg. 2. The objection infers that an increase of cupidity must reduce charity from texts linking charity’s nourishment with a decrease in cupidity. -/
theorem the_converse_of_augustines_account_requires_an_inverse_order_in_both_directions
    {S : Type}
    (moreCupidity lessCharity : S → S → Prop)
    (first second : S)
    (rivalGrowth : moreCupidity second first)
    (converseReading : ∀ x y, moreCupidity x y → lessCharity x y) :
    lessCharity second first := converseReading second first rivalGrowth

/-- II-II.24.10, arg. 3. The objection takes Augustine’s description of continued divine action as grounds for transferring variations in preparation at reception to later conservation. -/
theorem the_comparison_of_infusion_and_conservation_depends_on_preserving_the_dispositional_measure_between_them
    {S : Type}
    (lowerPreparation lowerInitialGift lowerConservedGift : S → Prop)
    (state : S)
    (preparation : lowerPreparation state)
    (reception : ∀ s, lowerPreparation s → lowerInitialGift s)
    (transfer : ∀ s, lowerInitialGift s → lowerConservedGift s) :
    lowerConservedGift state := transfer state (reception state preparation)

/-- II-II.24.10, s. c.. The Song of Songs compares charity with fire. The sed contra selects fire’s upward tendency while it remains. -/
theorem the_conclusion_from_the_fire_image_depends_on_the_feature_the_interpretation_transfers
    {H : Type}
    (remainsInBeing movesDownward : H → Prop)
    (charity : H)
    (abiding : remainsInBeing charity)
    (imageReading : ∀ h, remainsInBeing h → ¬ movesDownward h) :
    ¬ movesDownward charity := imageReading charity abiding

/-- II-II.24.10, ad 1. The reply restricts the joint possibility of contraries to subjects equally disposed to both and distinguishes availability of their causes. -/
theorem a_cause_of_increase_does_not_supply_a_cause_of_decrease
    {H : Type}
    (hasIncreasingCause hasDecreasingCause canDecrease : H → Prop)
    (charity : H)
    (increase : hasIncreasingCause charity)
    (noDecreasingCause : ¬ hasDecreasingCause charity)
    (causeRequired : ∀ h, canDecrease h → hasDecreasingCause h) :
    hasIncreasingCause charity ∧ ¬ canDecrease charity := ⟨increase, fun h => noDecreasingCause (causeRequired charity h)⟩

/-- II-II.24.10, ad 2. Aquinas distinguishes cupiditous love of a creature as an ultimate end from a defect concerning the means compatible with habitual direction to God. -/
theorem a_disposition_toward_loss_is_distinct_from_abandoning_the_end_in_a_present_choice
    {A : Type}
    (disposesToLoss withdrawsFromEnd : A → Prop)
    (venial : A)
    (disposition : disposesToLoss venial)
    (habitualDirection : ¬ withdrawsFromEnd venial) :
    ¬ (∀ a, disposesToLoss a → withdrawsFromEnd a) := Aquinas.CharityAndGrowth.being_disposed_to_lose_a_habit_does_not_establish_a_present_decrease disposesToLoss withdrawsFromEnd venial disposition habitualDirection

/-- II-II.24.10, ad 3. Aquinas appeals to charity’s remaining in someone asleep in order to distinguish the conditions of conservation from those of initial reception. -/
theorem sleep_supplies_a_counterexample_to_requiring_a_present_free_act_for_conservation_of_charity
    {P : Type}
    (sleeping exercisesFreeChoice retainsCharity : P → Prop)
    (sleeper : P)
    (sleep : sleeping sleeper)
    (noPresentExercise : ∀ p, sleeping p → ¬ exercisesFreeChoice p)
    (persistence : retainsCharity sleeper) :
    ¬ (∀ p, retainsCharity p → exercisesFreeChoice p) := fun h => noPresentExercise sleeper sleep (h sleeper persistence)

/-- II-II.24.11, arg. 1. The objector reads First John 3 on those born of God, relates that birth to charity through Augustine, and makes loss depend on sin. -/
theorem the_johannine_objection_requires_applying_immunity_from_sin_to_every_bearer_of_charity_without_qualification
    {P : Type}
    (hasCharity bornOfGod sins losesCharity : P → Prop)
    (augustine : ∀ p, hasCharity p → bornOfGod p)
    (johnReading : ∀ p, bornOfGod p → ¬ sins p)
    (lossBySin : ∀ p, losesCharity p → sins p) :
    ∀ p, hasCharity p → ¬ losesCharity p := fun p h l => johnReading p (augustine p h) (lossBySin p l)

/-- II-II.24.11, arg. 2. The objector interprets the two attributed Augustinian sayings as rules excluding as false any charity later abandoned. -/
theorem augustines_true_love_objection_requires_desertibility_to_disqualify_the_earlier_love_in_every_sense
    {L : Type}
    (genuine calledCharity laterAbandoned : L → Prop)
    (firstText : ∀ l, calledCharity l → genuine l)
    (secondText : ∀ l, laterAbandoned l → ¬ genuine l) :
    ∀ l, calledCharity l → ¬ laterAbandoned l := fun l h loss => secondText l loss (firstText l h)

/-- II-II.24.11, arg. 3. The objector treats great works as an uninterrupted activity of someone who possesses charity. -/
theorem the_gregorian_objection_needs_to_transfer_constancy_of_loves_purpose_to_every_actual_moment
    {P : Type}
    (hasCharity nowWorksGreatly nowLosesCharity : P → Prop)
    (gregoryReading : ∀ p, hasCharity p → nowWorksGreatly p)
    (incompatible : ∀ p, nowWorksGreatly p → ¬ nowLosesCharity p) :
    ∀ p, hasCharity p → ¬ nowLosesCharity p := fun p h => incompatible p (gregoryReading p h)

/-- II-II.24.11, arg. 4. The objection assumes that charity as a habit excludes every possible inducement to a contrary choice. -/
theorem the_motive_objection_requires_an_ongoing_exclusion_of_all_contrary_motives
    {P : Type}
    (hasCharity findsContraryMotive makesContraryChoice : P → Prop)
    (constantExclusion : ∀ p, hasCharity p → ¬ findsContraryMotive p)
    (needForMotive : ∀ p, makesContraryChoice p → findsContraryMotive p) :
    ∀ p, hasCharity p → ¬ makesContraryChoice p := fun p h c => constantExclusion p h (needForMotive p c)

/-- II-II.24.11, s. c.. Revelation 2 addresses the community that has left its first love. A single case rebuts a universal claim of inamissibility in the earthly state. -/
theorem the_charge_in_revelation_reports_former_charity_and_its_subsequent_abandonment
    {P : Type}
    (formerlyHadCharity laterLeftIt : P → Prop)
    (addressee : P)
    (firstLove : formerlyHadCharity addressee)
    (revelation : laterLeftIt addressee) :
    ¬ (∀ p, formerlyHadCharity p → ¬ laterLeftIt p) := fun h => h addressee firstLove revelation

/-- II-II.24.11, ad 1. Aquinas reads First John’s statement in relation to the Spirit’s power and the duration of the preserving motion. -/
theorem immunity_under_the_spirits_actual_preserving_motion_has_a_specified_condition
    {P T : Type}
    (preservingMotion immunity : P → T → Prop)
    (person : P)
    (moment : T)
    (motion : preservingMotion person moment)
    (efficacy : ∀ p t, preservingMotion p t → immunity p t) :
    ∃ t, preservingMotion person t ∧ immunity person t := ⟨moment, motion, efficacy person moment motion⟩

/-- II-II.24.11, ad 2. Aquinas denies that a love intended only for a fixed term is genuine charity and distinguishes later departure through the mutability of the subject. -/
theorem a_later_failure_can_contradict_an_original_intention_without_being_part_of_that_original_intention
    {P : Type}
    (intendedToContinue laterCeased intendedToCease : P → Prop)
    (person : P)
    (initialPurpose : intendedToContinue person)
    (contraryIntentions : ∀ p, intendedToContinue p → ¬ intendedToCease p)
    (laterChange : laterCeased person) :
    ¬ (∀ p, laterCeased p → intendedToCease p) := fun h => contraryIntentions person initialPurpose (h person laterChange)

/-- II-II.24.11, ad 3. The reply construes Gregory’s statement under the intention belonging to charity and allows interruptions in actual execution. -/
theorem intending_great_works_is_distinct_from_executing_one_at_every_moment
    {P T : Type}
    (intendsGreatWorks : P → Prop)
    (performsGreatWork : P → T → Prop)
    (person : P)
    (moment : T)
    (purpose : intendsGreatWorks person)
    (interval : ¬ performsGreatWork person moment) :
    ¬ (∀ p, intendsGreatWorks p → ∀ t, performsGreatWork p t) := fun h => interval (h person purpose moment)

/-- II-II.24.11, ad 4. The reply locates the contrary motive in an interval during which charity is not actively exercising its office and distinguishes the added need for consent. -/
theorem loss_of_charity_through_consent_can_be_explained_without_the_act_of_charity_causing_the_contrary_motive
    {A : Type}
    (charityAct presentMotive consents loses : A → Prop)
    (episode : A)
    (interval : ¬ charityAct episode)
    (motive : presentMotive episode)
    (consent : consents episode)
    (choice : ∀ a, presentMotive a → consents a → loses a) :
    ¬ charityAct episode ∧ loses episode := ⟨interval, choice episode motive consent⟩

/-- II-II.24.12, arg. 1. The objector uses Origen’s language about a gradual decline from perfection to exclude the decisive effect of a single act. -/
theorem a_gradual_fall_in_origens_description_excludes_immediate_loss_only_if_preparation_and_loss_take_the_same_time
    {P : Type}
    (graduallyPrepared losesInOneAct : P → Prop)
    (person : P)
    (origen : graduallyPrepared person)
    (sameDuration : ∀ p, graduallyPrepared p → ¬ losesInOneAct p) :
    ¬ losesInOneAct person := sameDuration person origen

/-- II-II.24.12, arg. 2. Leo’s words about Peter and Bernard’s description of charity as asleep enter the objection as evidence about the denial. -/
theorem the_petrine_objection_depends_on_identifying_a_surviving_affection_with_the_uninterrupted_habit_of_charity
    {P : Type}
    (retainsAffection retainsCharityAfterDenial : P → Prop)
    (peter : P)
    (leoReading : retainsAffection peter)
    (identification : ∀ p, retainsAffection p → retainsCharityAfterDenial p) :
    retainsCharityAfterDenial peter := identification peter leoReading

/-- II-II.24.12, arg. 3. The objection reasons from the persistence of an acquired habit after a single contrary act and the greater excellence of charity. -/
theorem the_comparison_with_acquired_virtue_requires_the_same_conditions_of_conservation_for_the_infused_habit
    {H : Type}
    (persistsAfterAct greaterThanAcquired : H → Prop)
    (acquired charity : H)
    (acquiredHabit : persistsAfterAct acquired)
    (rank : greaterThanAcquired charity)
    (transfer : ∀ h, greaterThanAcquired h → persistsAfterAct acquired → persistsAfterAct h) :
    persistsAfterAct charity := transfer charity rank acquiredHabit

/-- II-II.24.12, arg. 4. The objector treats a fault concerning created goods as an inconsistency about means, leaving intact love of God and neighbor. -/
theorem an_irregularity_about_a_means_preserves_love_of_the_end_only_if_it_does_not_prefer_a_contrary_end
    {A : Type}
    (concernsMeans retainsLoveOfEnd mortal : A → Prop)
    (act : A)
    (caseDescription : mortal act ∧ concernsMeans act)
    (unrestrictedMeansRule : ∀ a, concernsMeans a → retainsLoveOfEnd a) :
    ∃ a, mortal a ∧ retainsLoveOfEnd a := ⟨act, caseDescription.1, unrestrictedMeansRule act caseDescription.2⟩

/-- II-II.24.12, arg. 5. The objection compares charity to faith and hope that can survive some mortal faults without their form. -/
theorem persistence_of_faith_and_hope_transfers_to_charity_only_if_all_theological_habits_have_the_same_incompatibilities
    {H : Type}
    (theological persistsThroughSpecifiedFault : H → Prop)
    (faith charity : H)
    (faithCase : theological faith ∧ persistsThroughSpecifiedFault faith)
    (charityKind : theological charity)
    (parity : ∀ x y, theological x → theological y → persistsThroughSpecifiedFault x → persistsThroughSpecifiedFault y) :
    persistsThroughSpecifiedFault charity := parity faith charity faithCase.1 charityKind faithCase.2

/-- II-II.24.12, s. c.. Romans 6 and John 14 and 17 supply the opposing attributions of death and life in the sed contra. -/
theorem the_wages_of_sin_and_the_promised_life_cannot_both_be_deserved_in_the_same_state_under_the_cited_premises
    {P : Type}
    (mortalFault hasCharity dueDeath dueLife : P → Prop)
    (romans : ∀ p, mortalFault p → dueDeath p)
    (johanninePromise : ∀ p, hasCharity p → dueLife p)
    (exclusive : ∀ p, dueDeath p → ¬ dueLife p) :
    ∀ p, mortalFault p → ¬ hasCharity p := fun p h c => exclusive p (romans p h) (johanninePromise p c)

/-- II-II.24.12, ad 1. Aquinas allows Origen’s gradual development of negligence while distinguishing the decisive act. He also records a second reading concerning fully malicious collapse. -/
theorem gradual_preparation_and_decisive_loss_by_a_single_choice_can_both_describe_one_history
    {P : Type}
    (graduallyPrepared choosesContrary losesThroughChoice : P → Prop)
    (person : P)
    (preparation : graduallyPrepared person)
    (act : choosesContrary person)
    (loss : ∀ p, choosesContrary p → losesThroughChoice p) :
    ∃ p, graduallyPrepared p ∧ losesThroughChoice p := ⟨person, preparation, loss person act⟩

/-- II-II.24.12, ad 2. Aquinas distinguishes direct contempt from a contrary act under passion. He interprets Peter as rapidly recovering the charity lost in the latter way. -/
theorem peters_fear_motivated_failure_can_be_distinguished_from_deliberate_contempt_and_followed_by_recovery
    {P : Type}
    (givesWayToFear directContempt laterRecovers : P → Prop)
    (peter : P)
    (denial : givesWayToFear peter)
    (motive : ¬ directContempt peter)
    (repentance : laterRecovers peter) :
    ∃ p, givesWayToFear p ∧ ¬ directContempt p ∧ laterRecovers p := ⟨peter, denial, motive, repentance⟩

/-- II-II.24.12, ad 4. The reply concerns a fault about a created good that is actually placed in opposition to the divine will. -/
theorem a_choice_violating_supreme_friendship_through_its_order_of_preference_cannot_leave_that_friendship_intact
    {P G : Type}
    (prefers : P → G → G → Prop)
    (inCharity : P → Prop)
    (person : P)
    (rival god : G)
    (contraryChoice : prefers person rival god)
    (supremeFriendship : ∀ p g, inCharity p → ¬ prefers p g god) :
    ¬ inCharity person := Aquinas.CharityAndGrowth.preferring_a_contrary_end_is_incompatible_with_supreme_friendship prefers inCharity person rival god contraryChoice supremeFriendship

/-- II-II.24.12, ad 5. The reply identifies union with the ultimate end as constitutive of charity. Other theological habits have particular contrary faults of their own. -/
theorem the_loss_of_charity_need_not_remove_every_habit_of_faith_or_hope
    {P : Type}
    (turnedFromEnd hasCharity hasFaith : P → Prop)
    (person : P)
    (withdrawal : turnedFromEnd person)
    (faithRetained : hasFaith person)
    (union : ∀ p, hasCharity p → ¬ turnedFromEnd p) :
    hasFaith person ∧ ¬ hasCharity person := ⟨faithRetained, fun h => union person h withdrawal⟩

end Aquinas.StagesAndLossOfCharityDisputed
