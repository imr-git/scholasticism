import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
import Scholasticism.Aquinas.PassionPriorResolutionAndTheThreeSensesOfVenial

namespace Aquinas.TheUseOfKnowledgeAndTheGroundsOfResponsibilityUnderPassion

/-- I-II.77.1, s. c.. The two forms address the second false witness. Theodotion states separately that desire perverted his heart. The Old Greek has the charge of deception by beauty and the additional phrase concerning foul desire, without that second explicit assertion. The historical action and the scope of the verbal witness are distinct. -/
theorem the_two_greek_forms_of_susannas_examination_agree_on_beautys_deception_while_only_one_adds_the_clause_about_the_elders_heart
    {W C : Type}
    (older later : W)
    (beauty heart : C)
    (attests : W → C → Prop)
    (former : attests older beauty ∧ ¬ attests older heart)
    (latter : attests later beauty ∧ attests later heart) :
    (attests older beauty ∧ attests later beauty) ∧ (attests later heart ∧ ¬ attests older heart) ∧ older ≠ later ∧ beauty ≠ heart ∧ ¬ (∀ w, attests w beauty → attests w heart) := by
  exact ⟨⟨former.1,latter.1⟩,⟨latter.2,former.2⟩,fun eq => former.2 (eq.symm ▸ latter.2),fun eq => former.2 (eq ▸ former.1),fun all => former.2 (all _ former.1)⟩

/-- I-II.77.2, arg. 4. Aristotle’s Prior Analytics II.21 allows a person who knows both premises to entertain a contrary belief when not attending to them jointly. The Posterior Analytics I.1 supplies the distinct principle of recognizing a particular under a universal. Logical consequence need not be an occurrent judgment. -/
theorem the_mule_conclusion_can_follow_from_two_known_premises_which_the_observer_has_not_considered_together
    {A P : Type}
    (animal : A)
    (learner : P)
    (mule sterile : A → Prop)
    (knowsMajor knowsMinor joins deniesConclusion : P → Prop)
    (major : ∀ x, mule x → sterile x)
    (minor : mule animal)
    (knows : knowsMajor learner ∧ knowsMinor learner)
    (mistake : deniesConclusion learner)
    (joint : ∀ p, joins p → ¬ deniesConclusion p) :
    sterile animal ∧ (knowsMajor learner ∧ knowsMinor learner ∧ ¬ joins learner) ∧ ¬ (∀ p, knowsMajor p → knowsMinor p → ¬ deniesConclusion p) := by
  have result := Aquinas.AttentionAppearanceAndThePracticalRuleUnderPassion.the_mule_syllogism_yields_a_singular_conclusion_when_the_universal_rule_and_the_animals_membership_are_both_applied animal mule sterile major minor
  exact ⟨result,⟨knows.1,knows.2,fun j => joint _ j mistake⟩,fun all => all _ knows.1 knows.2 mistake⟩

/-- I-II.77.2, ad 4. De malo III.9 ad 7 contrasts two agents under the same two influences. The continent agent subsumes this action under the prohibition and refrains. The incontinent agent subsumes it under the rule about pleasure and pursues it. Both available rules leave the actual conclusion open. -/
theorem the_continent_and_incontinent_agents_can_have_the_same_two_available_rules_while_applying_different_ones_in_their_contrary_choices
    {P R : Type}
    (continent yielding : P)
    (reason pleasure : R)
    (available applies : P → R → Prop)
    (acts : P → Prop)
    (held : ∀ p, available p reason ∧ available p pleasure)
    (first : applies continent reason)
    (second : applies yielding pleasure)
    (avoid : ∀ p, applies p reason → ¬ acts p)
    (pursue : ∀ p, applies p pleasure → acts p) :
    ((available continent reason ∧ available continent pleasure) ∧ ¬ acts continent) ∧ ((available yielding reason ∧ available yielding pleasure) ∧ acts yielding) ∧ continent ≠ yielding ∧ reason ≠ pleasure := by
  have no := avoid _ first
  have yes := pursue _ second
  exact ⟨⟨held _,no⟩,⟨held _,yes⟩,fun eq => no (eq.symm ▸ yes),fun eq => no (pursue _ (eq ▸ first))⟩

/-- I-II.77.2, co.. Luke’s servant knows his master’s will and fails to prepare. James identifies the omission of a good the agent knows to do as sin. A compatible case of someone who recognizes something good beyond her present ability prevents extending culpability to every unperformed good recognized. -/
theorem a_past_judgment_under_lukes_command_and_a_present_opportunity_for_good_in_james_do_not_force_performance
    {P : Type}
    (servant unable : P)
    (knows canDo neglects performs culpable : P → Prop)
    (luke : knows servant ∧ canDo servant ∧ neglects servant)
    (omission : ∀ p, neglects p → ¬ performs p)
    (james : ∀ p, knows p → canDo p → neglects p → culpable p)
    (limit : knows unable ∧ ¬ canDo unable ∧ ¬ performs unable)
    (responsible : ∀ p, culpable p → canDo p) :
    (knows servant ∧ ¬ performs servant ∧ culpable servant) ∧ (knows unable ∧ ¬ performs unable ∧ ¬ culpable unable) ∧ ¬ (∀ p, knows p → ¬ performs p → culpable p) := by
  have guilt := james _ luke.1 luke.2.1 luke.2.2
  have n := fun h => limit.2.1 (responsible _ h)
  exact ⟨⟨luke.1,omission _ luke.2.2,guilt⟩,⟨limit.1,limit.2.2,n⟩,fun all => n (all _ limit.1 limit.2.2)⟩

/-- I-II.77.3, arg. 3. The Latin version read by Augustine refers to its turning and has a masculine pronoun. He explicitly rejects making the brother Abel the subject whom Cain must rule. The capacity to restrain a culpable movement differs both in object and exercise from rule over the brother. -/
theorem the_two_objects_of_dominion_in_the_possible_readings_of_genesis_are_not_interchangeable_in_augustines_argument
    {O : Type}
    (motion brother : O)
    (underGovernance assentsTo person : O → Prop)
    (precept : underGovernance motion)
    (resistance : ¬ assentsTo motion)
    (abel : person brother)
    (scope : ∀ x, person x → ¬ underGovernance x) :
    (underGovernance motion ∧ ¬ assentsTo motion) ∧ ¬ underGovernance brother ∧ motion ≠ brother ∧ ¬ (∀ x, underGovernance x → assentsTo x) := by
  have n := scope _ abel
  exact ⟨⟨precept,resistance⟩,n,fun eq => n (eq ▸ precept),fun all => resistance (all _ precept)⟩

/-- I-II.77.4, ad 3. Augustine on Psalm 79:17 tests the same witness first by promised gain and then by a threat. Holding fast to truth defeats both proposals. The two possible proximal motives for deceit do not exhaust the witness’s reasons for telling the truth. -/
theorem augustines_witness_can_face_both_the_lure_of_payment_and_the_fear_of_loss_without_the_two_temporal_goods_being_his_final_reason_for_truth
    {P : Type}
    (witness : P)
    (offered threatened prizesTruth takesOffer yieldsThreat tellsTruth : P → Prop)
    (trials : offered witness ∧ threatened witness)
    (fidelity : prizesTruth witness)
    (orientation : ∀ p, prizesTruth p → tellsTruth p)
    (first : ∀ p, offered p → tellsTruth p → ¬ takesOffer p)
    (second : ∀ p, threatened p → tellsTruth p → ¬ yieldsThreat p) :
    (offered witness ∧ ¬ takesOffer witness) ∧ (threatened witness ∧ ¬ yieldsThreat witness) ∧ tellsTruth witness ∧ ¬ (∀ p, offered p → threatened p → takesOffer p ∨ yieldsThreat p) := by
  have t := orientation _ fidelity
  have n := first _ trials.1 t
  have k := second _ trials.2 t
  exact ⟨⟨trials.1,n⟩,⟨trials.2,k⟩,t,fun all => (all _ trials.1 trials.2).elim n k⟩

/-- I-II.77.5, ad 3. In the sermon on Luke 14 the five pairs stand for five bodily senses. Everyday speech can use a word for seeing when the organ that tests the object is the ear. A common verb does not reduce every sensory operation to vision. -/
theorem augustines_five_pairs_of_oxen_distinguish_sensory_objects_even_when_a_single_word_for_seeing_is_applied_to_them
    {O : Type}
    (light sound : O)
    (termedSeeing seenByEye heard : O → Prop)
    (sight : termedSeeing light ∧ seenByEye light)
    (hearing : termedSeeing sound ∧ heard sound)
    (kinds : ∀ item, heard item → ¬ seenByEye item) :
    (termedSeeing light ∧ seenByEye light) ∧ (termedSeeing sound ∧ ¬ seenByEye sound) ∧ light ≠ sound ∧ ¬ (∀ item, termedSeeing item → seenByEye item) := by
  have n := kinds _ hearing.2
  exact ⟨sight,⟨hearing.1,n⟩,fun eq => n (eq ▸ sight.2),fun all => n (all _ hearing.1)⟩

/-- I-II.77.6, s. c.. Augustine City XIV.12 emphasizes the goodness of the food, abundance of lawful alternatives, and the absence of resisting lust in the first state. Nature and Grace XXV.28 adds the loss of bodily obedience as a subsequent penalty. The suitability of food by nature does not make the disobedience light. -/
theorem an_easy_precept_with_abundant_alternatives_and_no_rebellious_impulse_can_be_gravely_broken_even_when_the_food_is_good
    {F P : Type}
    (forbidden permitted : F)
    (first : P)
    (good allowed : F → Prop)
    (assaults appetiteRebels : P → Prop)
    (takes : P → F → Prop)
    (disregards lightFault : P → Prop)
    (foods : good forbidden ∧ ¬ allowed forbidden ∧ good permitted ∧ allowed permitted)
    (eating : takes first forbidden)
    (ease : ¬ assaults first ∧ ¬ appetiteRebels first)
    (precept : ∀ p f, takes p f → ¬ allowed f → disregards p)
    (gravity : ∀ p, disregards p → ¬ assaults p → ¬ appetiteRebels p → ¬ lightFault p) :
    (good forbidden ∧ disregards first ∧ ¬ lightFault first) ∧ (good permitted ∧ allowed permitted ∧ forbidden ≠ permitted) ∧ ¬ (∀ p f, takes p f → good f → lightFault p) := by
  have dis := precept _ _ eating foods.2.1
  have grave := gravity _ dis ease.1 ease.2
  exact ⟨⟨foods.1,dis,grave⟩,⟨foods.2.2.1,foods.2.2.2,fun eq => foods.2.1 (eq.symm ▸ foods.2.2.2)⟩,fun all => grave (all _ _ eating foods.1)⟩

/-- I-II.77.6, co.. Lombard II.24 defines free judgment through reason and will and contrasts it with animal desire. Aquinas uses that definition to locate fault in the human agent’s free act. If sensitive appetite is present on each side of the comparison, its presence cannot establish the rational act in both. -/
theorem the_free_judgment_that_makes_a_fault_voluntary_cannot_be_inferred_from_sensation_and_desire_alone_even_when_another_subject_deliberately_consents
    {P : Type}
    (animal human : P)
    (senses desires discerns freeJudgment consents accountable : P → Prop)
    (animalSense : senses animal)
    (attraction : desires animal)
    (noReason : ¬ discerns animal)
    (faculty : ∀ p, freeJudgment p → discerns p)
    (decision : desires human ∧ freeJudgment human ∧ consents human)
    (condition : ∀ p, accountable p ↔ freeJudgment p ∧ consents p) :
    (desires animal ∧ ¬ accountable animal) ∧ (desires human ∧ accountable human) ∧ animal ≠ human ∧ ¬ (∀ p, desires p → accountable p) := by
  have restrict := Lombard.sensation_and_appetite_are_insufficient_for_the_rational_choice_lombard_defines animal senses desires discerns freeJudgment animalSense attraction noReason faculty
  have n := fun h => restrict.1 ((condition _).1 h).1
  have h := (condition _).2 decision.2
  exact ⟨⟨attraction,n⟩,⟨decision.1,h⟩,fun eq => n (eq.symm ▸ h),fun all => n (all _ attraction)⟩

/-- I-II.77.2, s. c.. Aquinas on Romans 7:23 distinguishes the resistance shared by those experiencing the law in the members from captivity through consent and act in one case or involuntary appetite in another. Lombard distinguishes a roused but resisted movement from the absence of a movement in the first place. -/
theorem in_pauls_two_readings_a_captive_inward_movement_without_consent_and_captivity_with_consent_have_different_limits
    {E : Type}
    (unmoved resisted yielding : E)
    (suggestion stirred restrained consented crown calledCaptive deed : E → Prop)
    (first : suggestion unmoved ∧ ¬ stirred unmoved)
    (second : suggestion resisted ∧ stirred resisted)
    (restraint : restrained resisted)
    (refusal : ∀ e, restrained e → ¬ consented e)
    (struggle : ∀ e, stirred e → restrained e → crown e)
    (oneReading : ∀ e, stirred e → calledCaptive e)
    (otherReading : consented yielding ∧ deed yielding ∧ calledCaptive yielding) :
    (calledCaptive resisted ∧ ¬ consented resisted ∧ crown resisted) ∧ (calledCaptive yielding ∧ consented yielding ∧ deed yielding) ∧ resisted ≠ yielding ∧ ¬ (∀ e, calledCaptive e → consented e) := by
  have r := Lombard.a_roused_impulse_can_be_restrained_before_consent_and_so_receive_the_outcome_attributed_to_resistance unmoved resisted suggestion stirred restrained consented crown first second restraint refusal struggle
  have no := r.2.1.2.1
  have captive := oneReading _ r.2.1.1
  exact ⟨⟨captive,no,r.2.1.2.2⟩,⟨otherReading.2.2,otherReading.1,otherReading.2.1⟩,fun eq => no (eq.symm ▸ otherReading.1),fun all => no (all _ captive)⟩

/-- I-II.77.5, co.. Augustine Sermon 112.6 pairs an estate with ambition, testing the oxen with curiosity, and a marriage with bodily pleasure. Luke begins with the estate and John with bodily appetite. The verb for testing the oxen supplies the reason to place the second excuse under curiosity. -/
theorem the_three_excuses_in_luke_and_the_three_johannine_desires_can_correspond_in_reverse_order_without_the_oxen_being_a_bodily_pleasure
    {E : Type}
    (estate oxen marriage : E)
    (dominion tests pleasure pride curiosity flesh : E → Prop)
    (three : dominion estate ∧ tests oxen ∧ pleasure marriage)
    (classify : (∀ e, dominion e → pride e) ∧ (∀ e, tests e → curiosity e) ∧ (∀ e, pleasure e → flesh e))
    (middle : ∀ e, curiosity e → ¬ flesh e) :
    (pride estate ∧ curiosity oxen ∧ flesh marriage) ∧ ¬ flesh oxen ∧ oxen ≠ marriage ∧ ¬ (∀ e, tests e → flesh e) := by
  have c := classify.2.1 _ three.2.1
  have f := classify.2.2 _ three.2.2
  have no := middle _ c
  exact ⟨⟨classify.1 _ three.1,c,f⟩,no,fun eq => no (eq.symm ▸ f),fun all => no (all _ three.2.1)⟩

/-- I-II.77.7, ad 2. The reply distinguishes the unascertainable circumstance despite due diligence from the failure, due to resistible passion, to apply a rule the agent knows. The shared absence of an operative judgment does not establish the same excuse. -/
theorem reasonable_inquiry_can_leave_one_person_unaware_of_a_circumstance_while_another_fails_to_apply_a_known_rule_to_an_identified_deed
    {P : Type}
    (diligent distracted : P)
    (sought couldLearn knowsRule canResist applies unaware excusedByCircumstance : P → Prop)
    (first : sought diligent ∧ ¬ couldLearn diligent ∧ unaware diligent)
    (second : knowsRule distracted ∧ canResist distracted ∧ ¬ applies distracted ∧ couldLearn distracted)
    (given : ∀ p, sought p → ¬ couldLearn p → unaware p → excusedByCircumstance p)
    (limit : ∀ p, excusedByCircumstance p → ¬ couldLearn p) :
    excusedByCircumstance diligent ∧ (knowsRule distracted ∧ ¬ applies distracted ∧ ¬ excusedByCircumstance distracted) ∧ diligent ≠ distracted ∧ ¬ (∀ p, ¬ applies p → excusedByCircumstance p) := by
  have yes := given _ first.1 first.2.1 first.2.2
  have no := fun h => limit _ h second.2.2.2
  exact ⟨yes,⟨second.1,second.2.2.1,no⟩,fun eq => no (eq ▸ yes),fun all => no (all _ second.2.2.1)⟩

/-- I-II.77.8, ad 2. The objection transfers a judgment about passion itself to what follows. Lombard II.24 distinguishes suggestion and a first movement without assent from an imputed inward consent before outward execution. The Summa locates mortal aversion in deliberate assent or action concerning the end. -/
theorem a_first_sensible_movement_and_a_later_inward_consent_can_differ_in_imputability_before_any_outward_act_is_done
    {E : Type}
    (first resolved : E)
    (suggested moved agrees deed imputed venial mortal opposesEnd : E → Prop)
    (firstMotion : suggested first ∧ moved first)
    (noConsent : ¬ agrees first)
    (interior : agrees resolved)
    (noDeed : ¬ deed resolved)
    (accountability : ∀ e, agrees e → imputed e)
    (light : ∀ e, suggested e → moved e → ¬ agrees e → venial e)
    (serious : ∀ e, mortal e → agrees e)
    (endAtIssue : opposesEnd resolved)
    (aversion : ∀ e, agrees e → opposesEnd e → mortal e) :
    (venial first ∧ ¬ mortal first) ∧ (mortal resolved ∧ imputed resolved ∧ ¬ deed resolved) ∧ first ≠ resolved ∧ ¬ (∀ e, mortal e → deed e) := by
  have low := Lombard.the_unaccepted_sensitive_movement_can_be_a_venial_fault_without_the_free_rational_assent_required_for_mortal_fault first resolved suggested moved agrees deed imputed venial mortal firstMotion noConsent interior noDeed accountability light serious
  have high := aversion _ interior endAtIssue
  exact ⟨low.1,⟨high,accountability _ interior,noDeed⟩,fun eq => noConsent (eq.symm ▸ interior),fun all => noDeed (all _ high)⟩

/-- I-II.77.2, co.. In Plato’s Protagoras the speaker proposes measurement against distortions of appearance produced by nearness and distance. The Socratic argument concerns a comparison in use. Its explanation need not be applied unchanged to an agent who possesses a sound rule while failing to use it. -/
theorem a_nearer_good_can_look_larger_until_measurement_reverses_the_comparison_without_a_change_in_the_goods_compared
    {O : Type}
    (nearGood remoteGood : O)
    (looksGreater measuresGreater reallyGreater : O → O → Prop)
    (appearance : looksGreater nearGood remoteGood)
    (measure : measuresGreater remoteGood nearGood)
    (reliability : ∀ x y, measuresGreater x y → reallyGreater x y)
    (order : ∀ x y, reallyGreater x y → ¬ reallyGreater y x) :
    (looksGreater nearGood remoteGood ∧ ¬ reallyGreater nearGood remoteGood) ∧ reallyGreater remoteGood nearGood ∧ nearGood ≠ remoteGood ∧ ¬ (∀ x y, looksGreater x y → reallyGreater x y) := by
  have larger := reliability _ _ measure
  have n := order _ _ larger
  exact ⟨⟨appearance,n⟩,larger,fun eq => (eq ▸ n) (eq ▸ larger),fun all => n (all _ _ appearance)⟩

/-- I-II.77.3, co.. History of Animals X tests an organ by its ability to perform its characteristic operation and to perform it again without being disabled through use. Aquinas borrows the functional criterion when he asks how a strong movement can coincide with impairment of rational governance. -/
theorem the_eye_that_sees_once_but_cannot_repeat_its_operation_distinguishes_one_success_from_the_health_of_a_power
    {O : Type}
    (sound fatigued : O)
    (seesNow canSeeAgain healthy : O → Prop)
    (first : healthy sound)
    (second : seesNow fatigued ∧ ¬ canSeeAgain fatigued)
    (normal : ∀ item, healthy item → seesNow item ∧ canSeeAgain item) :
    (seesNow sound ∧ canSeeAgain sound) ∧ (seesNow fatigued ∧ ¬ healthy fatigued) ∧ sound ≠ fatigued ∧ ¬ (∀ item, seesNow item → healthy item) := by
  have a := normal _ first
  have n := fun h => second.2 ((normal _ h).2)
  exact ⟨a,⟨second.1,n⟩,fun eq => n (eq ▸ first),fun all => n (all _ second.1)⟩

end Aquinas.TheUseOfKnowledgeAndTheGroundsOfResponsibilityUnderPassion
