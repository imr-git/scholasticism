import Scholasticism.Aquinas.OmissionVoluntaryControlAndTheTwoRulesOfAction
import Scholasticism.Lombard.KnowledgeAndAuthorshipArguments
import Scholasticism.Aquinas.IgnoranceMercyAndTheScopeOfTheRomanGloss

namespace Aquinas.TheMissingPremiseAndTheDutyToInquire

/-- I-II.76.1, ad 1. Physics VIII.4 distinguishes the natural tendency of the wineskin from the effect of the removal of the stone. The absence of obstructing weight can change what occurs while the power belongs to the body throughout. The formal correspondence concerns the explanatory role of an impediment. -/
theorem releasing_the_obstacle_can_explain_the_motion_of_a_body_without_giving_it_its_prior_tendency
    {T : Type}
    (laden released : T)
    (tends blocked moves : T → Prop)
    (power : tends laden ∧ tends released)
    (states : blocked laden ∧ ¬ blocked released)
    (obstruction : ∀ t, blocked t → ¬ moves t)
    (release : ∀ t, tends t → ¬ blocked t → moves t) :
    (tends laden ∧ ¬ moves laden) ∧ (tends released ∧ moves released) ∧ laden ≠ released ∧ ¬ (∀ t, tends t → moves t) := by
  have still := obstruction _ states.1
  have rises := release _ power.2 states.2
  exact ⟨⟨power.1,still⟩,⟨power.2,rises⟩,fun eq => still (eq.symm ▸ rises),fun all => still (all _ power.1)⟩

/-- I-II.76.1, s. c.. Augustine supplies Psalm 24:7 as a witness to responsibility for certain acts through ignorance. Greek Psalm 24 and the Gallican Latin specify ignorance. The Hebrew wording of Psalm 25:7 supplies transgressions, leaving the relation to ignorance to an interpreter. -/
theorem the_psalmists_petition_in_both_psalters_mentions_youthful_faults_while_the_greek_version_explicitly_extends_it_to_acts_of_ignorance
    {W A : Type}
    (greek hebrew : W)
    (youth ignorance : A)
    (asksRemission explicitlyNames : W → A → Prop)
    (youthful : explicitlyNames greek youth ∧ explicitlyNames hebrew youth)
    (versions : explicitlyNames greek ignorance ∧ ¬ explicitlyNames hebrew ignorance)
    (context : ∀ w a, explicitlyNames w a → asksRemission w a) :
    (asksRemission greek youth ∧ asksRemission hebrew youth ∧ asksRemission greek ignorance) ∧ ¬ explicitlyNames hebrew ignorance ∧ greek ≠ hebrew ∧ ¬ (∀ a, explicitlyNames greek a → explicitlyNames hebrew a) := by
  exact ⟨⟨context _ _ youthful.1,context _ _ youthful.2,context _ _ versions.1⟩,versions.2,fun eq => versions.2 (eq ▸ versions.1),fun all => versions.2 (all _ versions.1)⟩

/-- I-II.76.2, s. c.. Augustine writes to Evodius about a claimant to spiritual excellence who disrupts the assembly and a believer unable to comprehend the Trinity. Lombard uses the judgment of disapproval in I.36. The resulting distinction sets the scope of the punitive reading of First Corinthians. -/
theorem the_pauline_warning_can_disapprove_a_disruptive_claimant_while_a_believer_unable_to_comprehend_the_trinity_remains_within_the_promise
    {P : Type}
    (claimant beginner : P)
    (toldUnknown judged known approved lacksInsight trusts reachesLife : P → Prop)
    (address : toldUnknown claimant)
    (tribunal : ∀ p, toldUnknown p → judged p)
    (justice : ∀ p, judged p → known p)
    (reproof : ∀ p, toldUnknown p → ¬ approved p)
    (believer : lacksInsight beginner ∧ trusts beginner)
    (promise : ∀ p, trusts p → reachesLife p)
    (saved : ∀ p, reachesLife p → approved p) :
    (known claimant ∧ ¬ approved claimant) ∧ (lacksInsight beginner ∧ reachesLife beginner ∧ ¬ toldUnknown beginner) ∧ claimant ≠ beginner ∧ ¬ (∀ p, lacksInsight p → toldUnknown p) := by
  have h := Lombard.the_verdict_of_nonrecognition_identifies_a_disapproved_person_already_known_to_the_judge claimant toldUnknown judged known approved address tribunal justice reproof
  have s := promise _ believer.2
  have a := saved _ s
  have n := fun und => reproof _ und a
  exact ⟨⟨h.1.2.1,h.1.2.2⟩,⟨believer.1,s,n⟩,fun eq => n (eq ▸ address),fun all => n (all _ believer.1)⟩

/-- I-II.76.2, co.. Celestial Hierarchy VII reads Isaiah 63 as the celestial orders first asking one another and learning about the saving action. Their inquiry is evidence of a knowledge still to be received and of the exercise of an appetite for truth. It cannot support a universal charge of refusing to learn. -/
theorem the_celestial_questioners_can_receive_an_answer_they_previously_lacked_while_exercising_their_desire_to_learn
    {T : Type}
    (before after : T)
    (lacks asks informed understands refuses : T → Prop)
    (seeking : lacks before ∧ asks before)
    (teaching : informed after)
    (learns : ∀ t, informed t → understands t)
    (absence : ∀ t, lacks t → ¬ understands t)
    (inquiry : ∀ t, asks t → ¬ refuses t) :
    (lacks before ∧ ¬ understands before ∧ ¬ refuses before) ∧ understands after ∧ before ≠ after ∧ ¬ (∀ t, lacks t → refuses t) := by
  have n := absence _ seeking.1
  have i := inquiry _ seeking.2
  have a := learns _ teaching
  exact ⟨⟨seeking.1,n,i⟩,a,fun eq => n (eq.symm ▸ a),fun all => i (all _ seeking.1)⟩

/-- I-II.76.2, ad 5. The distinction of I–II.71.5 fixes when a still binding affirmative command entails a presently culpable omission. The two occasions may have the very same lack of information. The additional differentiating condition is that the performance of study is then due. -/
theorem the_duty_to_learn_can_apply_when_an_office_requires_it_without_making_every_intervening_moment_of_ignorance_a_new_fault
    {T : Type}
    (appointed intervening : T)
    (standing due absent omits culpable : T → Prop)
    (requirement : ∀ t, standing t)
    (timing : due appointed ∧ ¬ due intervening)
    (unlearned : absent appointed ∧ absent intervening)
    (nonperformance : omits appointed ∧ omits intervening)
    (criteria : ∀ t, omits t → (culpable t ↔ due t)) :
    (absent appointed ∧ standing appointed ∧ culpable appointed) ∧ (absent intervening ∧ standing intervening ∧ ¬ culpable intervening) ∧ appointed ≠ intervening ∧ ¬ (∀ t, absent t → culpable t) := by
  have h := Aquinas.OmissionVoluntaryControlAndTheTwoRulesOfAction.an_affirmative_precept_can_bind_throughout_while_requiring_performance_only_at_a_particular_time appointed intervening standing due omits culpable requirement timing nonperformance criteria
  exact ⟨⟨unlearned.1,h.1⟩,⟨unlearned.2,h.2⟩,fun eq => timing.2 (eq ▸ timing.1),fun all => h.2.2 (all _ unlearned.2)⟩

/-- I-II.76.3, s. c.. In On Free Choice III.19.53 Augustine answers the objection from inherited weakness. Unwanted ignorance differs from neglecting to inquire and a wounded condition differs from rejecting one who offers to heal. The reply concerns avoidable responses under conditions already given. -/
theorem unwanted_ignorance_and_a_refusal_to_seek_or_to_accept_healing_have_different_objects_of_blame_in_augustines_reply
    {A : Type}
    (ignorance neglect wound refusal : A)
    (inherited omittedInquiry rejectsHealing fault : A → Prop)
    (conditions : inherited ignorance ∧ inherited wound)
    (omissions : omittedInquiry neglect ∧ rejectsHealing refusal)
    (given : ∀ a, inherited a → ¬ fault a)
    (search : ∀ a, omittedInquiry a → fault a)
    (medicine : ∀ a, rejectsHealing a → fault a) :
    (¬ fault ignorance ∧ fault neglect ∧ ignorance ≠ neglect) ∧ (¬ fault wound ∧ fault refusal ∧ wound ≠ refusal) := by
  have i := given _ conditions.1
  have w := given _ conditions.2
  have n := search _ omissions.1
  have r := medicine _ omissions.2
  exact ⟨⟨i,n,fun eq => i (eq.symm ▸ n)⟩,w,r,fun eq => w (eq.symm ▸ r)⟩

/-- I-II.76.3, co.. Ethics III.1 uses pain and repentance on discovering the circumstances to distinguish the involuntary within acts done through ignorance. The Summa asks whether knowledge would have restrained the prior choice. An identification requires a bridge between the counterfactual choice and the response upon learning. -/
theorem later_regret_and_the_choice_one_would_have_made_with_knowledge_are_separate_tests_in_the_two_accounts_of_unwilling_action
    {P : Type}
    (one two : P)
    (throughIgnorance regrets calledInvoluntary wouldRefrain : P → Prop)
    (cases : throughIgnorance one ∧ throughIgnorance two)
    (laterResponses : regrets one ∧ ¬ regrets two)
    (aristotle : ∀ p, throughIgnorance p → (calledInvoluntary p ↔ regrets p)) :
    (calledInvoluntary one ∧ ¬ calledInvoluntary two ∧ one ≠ two) ∧ ((∀ p, regrets p → wouldRefrain p) → wouldRefrain one) ∧ ((∀ p, wouldRefrain p → regrets p) → ¬ wouldRefrain two) := by
  have a := (aristotle _ cases.1).2 laterResponses.1
  have n := fun h => laterResponses.2 ((aristotle _ cases.2).1 h)
  exact ⟨⟨a,n,fun eq => n (eq ▸ a)⟩,fun link => link _ laterResponses.1,fun link w => laterResponses.2 (link _ w)⟩

/-- I-II.76.4, s. c.. In his lecture on 1 Timothy 1:13 Aquinas argues that Paul would have refrained had he recognized Christ. In his exposition of Psalm 24:7 he connects the same verse with mitigation and makes divine mercy the basis of the petition. The causal condition falls short of innocence or a personal claim to grace. -/
theorem pauls_case_can_satisfy_the_counterfactual_test_for_ignorance_while_mercy_still_answers_to_a_real_offense
    {P : Type}
    (paul : P)
    (ignorant wouldRefrain partlyExcused committed needsMercy innocent : P → Prop)
    (recognition : ignorant paul ∧ wouldRefrain paul)
    (history : committed paul)
    (excuse : ∀ p, ignorant p → wouldRefrain p → partlyExcused p)
    (petition : ∀ p, committed p → needsMercy p)
    (innocence : ∀ p, innocent p → ¬ committed p) :
    (partlyExcused paul ∧ needsMercy paul ∧ ¬ innocent paul) ∧ ¬ (∀ p, partlyExcused p → innocent p) := by
  have a := excuse _ recognition.1 recognition.2
  have n := fun h => innocence _ h history
  exact ⟨⟨a,petition _ history,n⟩,fun all => n (all _ a)⟩

/-- I-II.76.4, arg. 4. Ethics III.5 makes responsibility for getting drunk relevant to a double penalty. Politics II.12 adds the frequency of the mischief and compares penalties for drunken and sober offenders. The citation of two maledictions in the Latin Summa corresponds to a legislative sanction. Penal multiplicity and relative voluntariness are distinct quantities. -/
theorem the_law_on_drunken_offenders_can_double_the_sanction_for_the_same_kind_of_deed_without_fixing_its_individual_degree_of_voluntariness
    {A : Type}
    (sober intoxicated : A)
    (sameKind : A → A → Prop)
    (penalty awareness : A → Nat)
    (law : penalty intoxicated = penalty sober + penalty sober)
    (scale : 0 < penalty sober)
    (alike : sameKind sober intoxicated)
    (obstacle : awareness intoxicated < awareness sober) :
    sameKind sober intoxicated ∧ penalty sober < penalty intoxicated ∧ awareness intoxicated < awareness sober ∧ ¬ (∀ x y, penalty x < penalty y → awareness x < awareness y) := by
  have heavier : penalty sober < penalty intoxicated := law.symm ▸ Nat.lt_add_of_pos_right scale
  exact ⟨alike,heavier,obstacle,fun all => (Nat.lt_asymm obstacle) (all _ _ heavier)⟩

/-- I-II.76.2, ad 2. The response distinguishes what an agent can acquire through study from what remains a gift. Negligence can affect preparation in either case. The corresponding causal inference from completed human operations to an acquired good fails when grace is treated as a human product. -/
theorem a_course_of_study_can_explain_possession_of_a_learned_truth_while_preparation_for_grace_still_leaves_the_gift_to_the_giver
    {G : Type}
    (science grace : G)
    (prepared humanlyAcquired bestowed : G → Prop)
    (work : prepared science ∧ humanlyAcquired science)
    (gift : prepared grace ∧ bestowed grace)
    (divineGift : ∀ g, bestowed g → ¬ humanlyAcquired g) :
    (prepared science ∧ humanlyAcquired science) ∧ (prepared grace ∧ ¬ humanlyAcquired grace) ∧ science ≠ grace ∧ ¬ (∀ g, prepared g → humanlyAcquired g) := by
  have n := divineGift _ gift.2
  exact ⟨work,⟨gift.1,n⟩,fun eq => n (eq ▸ work.2),fun all => n (all _ gift.1)⟩

/-- I-II.76.4, co.. The Leonine alternative between intensity and intention leaves the following explanation intact. A person who chooses to bear the harm of ignorance in order to act more freely takes the loss as a means. Another can pursue a distinct object while culpably neglecting study. Both may foresee the loss. -/
theorem accepting_the_loss_of_knowledge_as_the_price_of_unrestrained_action_differs_from_foreseeing_that_loss_as_a_side_effect
    {P : Type}
    (affected negligent : P)
    (foresees choosesLoss pursuesFreedom studies indirectlyVoluntary directlyVoluntary : P → Prop)
    (designed : foresees affected ∧ choosesLoss affected ∧ pursuesFreedom affected)
    (omitted : foresees negligent ∧ ¬ choosesLoss negligent ∧ ¬ studies negligent)
    (purpose : ∀ p, choosesLoss p → pursuesFreedom p → directlyVoluntary p)
    (necessary : ∀ p, directlyVoluntary p → choosesLoss p)
    (neglect : ∀ p, foresees p → ¬ studies p → indirectlyVoluntary p) :
    (directlyVoluntary affected ∧ foresees affected) ∧ (indirectlyVoluntary negligent ∧ ¬ directlyVoluntary negligent) ∧ affected ≠ negligent ∧ ¬ (∀ p, foresees p → directlyVoluntary p) := by
  have a := purpose _ designed.2.1 designed.2.2
  have n := fun h => omitted.2.1 (necessary _ h)
  exact ⟨⟨a,designed.1⟩,⟨neglect _ omitted.1 omitted.2.2,n⟩,fun eq => n (eq ▸ a),fun all => n (all _ omitted.1)⟩

/-- I-II.76.2, s. c.. The transmitted imperative in First Corinthians 14:38 instructs how to leave a person who persists. That instruction can be identical under two possible assignments of the future verdict. An interpretation taking it to imply future disapproval needs a further connection. -/
theorem permission_to_remain_uninstructed_does_not_itself_decide_whether_the_agent_will_meet_the_punitive_verdict_in_the_latin_reading
    {R : Type}
    (first second : R)
    (permits pronouncesLater : R → Prop)
    (directions : permits first ∧ permits second)
    (verdicts : pronouncesLater first ∧ ¬ pronouncesLater second) :
    (permits first ∧ pronouncesLater first) ∧ (permits second ∧ ¬ pronouncesLater second) ∧ first ≠ second ∧ ¬ (∀ r, permits r → pronouncesLater r) ∧ ¬ (∀ r, permits r → ¬ pronouncesLater r) := by
  exact ⟨⟨directions.1,verdicts.1⟩,⟨directions.2,verdicts.2⟩,fun eq => verdicts.2 (eq ▸ verdicts.1),fun all => verdicts.2 (all _ directions.2),fun all => all _ directions.1 verdicts.1⟩

end Aquinas.TheMissingPremiseAndTheDutyToInquire
