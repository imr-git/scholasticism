import Scholasticism.Aquinas.OneRationalAppetiteForTheVariedKindsOfGood
import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments

namespace Aquinas.Prima

/-- ST I. 83.1, arg. 1 What the first objection requires of freedom. -/
theorem pauls_unfinished_good_excludes_guaranteed_performance_of_every_good_he_wills
    (Person : Type)
    (bound just : Person)
    (willsGood completesGood redeemed performsGood : Person → Prop)
    (firstVoice : willsGood bound ∧ ¬ completesGood bound)
    (boundState : ¬ redeemed bound)
    (secondVoice : willsGood just ∧ ¬ completesGood just)
    (rescued : redeemed just)
    (act : performsGood just)
    : ¬ (∀ p, willsGood p → completesGood p) ∧ ¬ (∀ p, ¬ completesGood p → ¬ performsGood p) ∧ bound ≠ just := by
  have h := Lombard.the_same_words_about_willing_and_perfecting_can_be_spoken_of_bondage_or_of_the_unfinished_healing_of_a_just_person bound just willsGood completesGood redeemed performsGood firstVoice boundState secondVoice rescued act
  exact ⟨fun all => firstVoice.2 (all _ firstVoice.1),h.2.2.2,fun e => boundState (e.symm ▸ rescued)⟩

/-- ST I. 83.1, arg. 2 The explanatory subject of Romans 9. -/
theorem denying_sufficiency_to_the_one_who_runs_does_not_remove_the_runners_own_activity
    (Episode : Type)
    (journey : Episode)
    (performedMercifully performedByRunner succeeds sufficientAlone : Episode → Prop)
    (achievement : succeeds journey ∧ performedByRunner journey)
    (dependence : ∀ e, succeeds e → performedMercifully e)
    (insufficiency : ∀ e, performedMercifully e → ¬ sufficientAlone e)
    : (performedMercifully journey ∧ performedByRunner journey ∧ ¬ sufficientAlone journey) ∧ ¬ (∀ e, ¬ sufficientAlone e → ¬ performedByRunner e) := by
  have m := dependence _ achievement.1
  have n := insufficiency _ m
  exact ⟨⟨m,achievement.2,n⟩,fun all => all _ n achievement.2⟩

/-- ST I. 83.1, arg. 3 The free person in Metaphysics I. -/
theorem being_an_end_for_oneself_does_not_by_itself_make_one_the_first_efficient_cause_of_ones_willing
    (Agent : Type)
    (person god : Agent)
    (forSakeOf earlierMover : Agent → Agent → Prop)
    (freeEnd : forSakeOf person person)
    (higher : earlierMover god person)
    (earlier : ∀ x y, earlierMover x y → x ≠ y)
    : (forSakeOf person person ∧ god ≠ person) ∧ ¬ (∀ a, forSakeOf a a → ¬ (∃ c, earlierMover c a)) := by
  exact ⟨⟨freeEnd,earlier _ _ higher⟩,fun rule => rule _ freeEnd ⟨god,higher⟩⟩

/-- ST I. 83.1, arg. 4 Jeremiah’s figure of the road. -/
theorem lack_of_control_over_a_step_falsifies_the_demand_for_unqualified_mastery_of_execution
    (Step : Type)
    (intended : Step)
    (chooses impeded canExecute : Step → Prop)
    (decision : chooses intended)
    (obstacle : impeded intended)
    (hindrance : ∀ s, impeded s → ¬ canExecute s)
    : (chooses intended ∧ ¬ canExecute intended) ∧ ¬ (∀ s, chooses s → canExecute s) := by
  have n := hindrance _ obstacle
  exact ⟨⟨decision,n⟩,fun all => n (all _ decision)⟩

/-- ST I. 83.1, arg. 5 Aristotle’s argument about character. -/
theorem a_difference_in_apparent_ends_can_be_traced_to_prior_choices_if_the_resulting_characters_differ
    (History Character End : Type)
    (one two : History)
    (character : History → Character)
    (appearance : Character → End)
    (pursued : History → End)
    (formed : ∀ h, pursued h = appearance (character h))
    (difference : appearance (character one) ≠ appearance (character two))
    : pursued one ≠ pursued two ∧ character one ≠ character two ∧ one ≠ two := by
  refine ⟨?_,fun e => difference (congrArg appearance e),fun e => difference (congrArg (fun h => appearance (character h)) e)⟩
  simpa only [formed] using difference

/-- ST I. 83.1, s. c. A person left to his counsel. -/
theorem sirachs_two_alternatives_give_content_to_being_left_in_the_hand_of_ones_own_counsel
    (Object : Type)
    (fire water : Object)
    (canReach : Object → Prop)
    (offered : canReach fire ∧ canReach water)
    (distinct : fire ≠ water)
    : (∃ x y, canReach x ∧ canReach y ∧ x ≠ y) ∧ ¬ (∃ sole, ∀ x, canReach x → x = sole) := by
  refine ⟨⟨fire,water,offered.1,offered.2,distinct⟩,?_⟩
  rintro ⟨sole,only⟩
  exact distinct ((only _ offered.1).trans (only _ offered.2).symm)

/-- ST I. 83.1, co. Why exhort and counsel. -/
theorem the_use_of_exhortation_as_an_appeal_to_judgment_presupposes_that_its_acceptance_can_make_a_difference
    (History Act : Type)
    (heed ignore : History)
    (attends : History → Prop)
    (response : History → Act)
    (heard : attends heed)
    (ignored : ¬ attends ignore)
    (efficacy : response heed ≠ response ignore)
    : heed ≠ ignore ∧ ¬ (∀ x y, attends x → ¬ attends y → response x = response y) := by
  exact ⟨fun e => ignored (e ▸ heard),fun all => efficacy (all _ _ heard ignored)⟩

/-- ST I. 83.1, co. Three ways an action proceeds. -/
theorem the_stone_the_sheep_and_the_deliberating_person_exhibit_three_distinct_relations_to_judgment
    (Agent : Type)
    (stone sheep person : Agent)
    (judges senses desires discerns freeJudgment : Agent → Prop)
    (stoneCase : ¬ judges stone)
    (sheepCase : judges sheep ∧ senses sheep ∧ desires sheep ∧ ¬ discerns sheep)
    (humanCase : judges person ∧ freeJudgment person)
    (rule : ∀ a, freeJudgment a → discerns a)
    : (judges sheep ∧ ¬ freeJudgment sheep) ∧ stone ≠ sheep ∧ sheep ≠ person ∧ stone ≠ person := by
  have h := Lombard.sensation_and_appetite_are_insufficient_for_the_rational_choice_lombard_defines sheep senses desires discerns freeJudgment sheepCase.2.1 sheepCase.2.2.1 sheepCase.2.2.2 rule
  exact ⟨⟨sheepCase.1,h.1⟩,fun e => stoneCase (e.symm ▸ sheepCase.1),fun e => h.1 (e.symm ▸ humanCase.2),fun e => stoneCase (e.symm ▸ humanCase.1)⟩

/-- ST I. 83.1, co. What the appeal to dialectic establishes. -/
theorem opposed_practical_judgments_under_admissible_considerations_exclude_determination_to_one_response
    (Choice : Type)
    (pursue avoid : Choice)
    (admissible fixed : Choice → Prop)
    (opposition : pursue ≠ avoid)
    (reasons : admissible pursue ∧ admissible avoid)
    (determination : ∀ x, fixed x → (∀ y, admissible y → y = x))
    : (∃ x y, admissible x ∧ admissible y ∧ x ≠ y) ∧ ¬ (∃ x, fixed x) := by
  exact ⟨⟨pursue,avoid,reasons.1,reasons.2,opposition⟩,rational_judgment_admits_opposed_particular_options Choice pursue avoid admissible fixed opposition reasons determination⟩

/-- ST I. 83.1, ad 1 The good Paul wishes to complete. -/
theorem a_desire_can_be_felt_against_the_judgment_of_reason_while_consented_execution_is_withheld
    (Episode : Type)
    (temptation : Episode)
    (feels assents executes wantsNoUrge : Episode → Prop)
    (wish : wantsNoUrge temptation)
    (disturbance : feels temptation)
    (refusal : ¬ assents temptation)
    (voluntary : ∀ e, executes e → assents e)
    : (wantsNoUrge temptation ∧ feels temptation ∧ ¬ executes temptation) ∧ ¬ (∀ e, feels e → assents e) := by
  have h := sensitive_urge_alone_does_not_command_human_action Episode temptation feels executes assents disturbance refusal voluntary
  exact ⟨⟨wish,h⟩,fun all => refusal (all _ disturbance)⟩

/-- ST I. 83.1, ad 2 Willing and running under mercy. -/
theorem the_good_choice_made_with_aid_and_the_earlier_inclination_distinguish_cooperation_from_self_sufficiency
    (Occasion : Type)
    (before after : Occasion)
    (inclined helped choosesGood : Occasion → Prop)
    (begins : inclined before)
    (alone : ¬ helped before)
    (need : ∀ x, choosesGood x → helped x)
    (receiving : helped after ∧ inclined after)
    (cooperate : ∀ x, helped x → inclined x → choosesGood x)
    : (inclined before ∧ ¬ choosesGood before) ∧ (choosesGood after ∧ helped after) ∧ ¬ (∀ x, inclined x → choosesGood x) := by
  have h := Lombard.natural_inclination_toward_the_good_can_precede_the_aid_required_for_effectively_choosing_it before after inclined helped choosesGood begins alone need receiving cooperate
  exact ⟨h.1,⟨h.2.1.1,need _ h.2.1.1⟩,h.2.2⟩

/-- ST I. 83.1, ad 3 First cause and proximate self-motion. -/
theorem a_proximate_self_mover_can_act_voluntarily_while_depending_on_a_distinct_prior_cause
    (Agent Mode : Type)
    (god human stone : Agent)
    (natural voluntary : Mode)
    (mode actsAs : Agent → Mode)
    (firstMoves : Agent → Agent → Prop)
    (movesSelf : Agent → Prop)
    (motion : firstMoves god human ∧ firstMoves god stone)
    (character : mode human = voluntary ∧ mode stone = natural)
    (preservation : ∀ a, firstMoves god a → actsAs a = mode a)
    (selfMotion : movesSelf human)
    (prior : god ≠ human)
    : (actsAs human = voluntary ∧ actsAs stone = natural) ∧ movesSelf human ∧ ¬ (∀ a, movesSelf a → ¬ (∃ c, c ≠ a ∧ firstMoves c a)) := by
  exact ⟨⟨(preservation _ motion.1).trans character.1,(preservation _ motion.2).trans character.2⟩,selfMotion,fun all => all _ selfMotion ⟨god,prior,motion.1⟩⟩

/-- ST I. 83.1, ad 4 Choosing and carrying out the choice. -/
theorem an_impediment_to_executing_a_choice_does_not_cancel_the_assisted_choice_itself
    (Course : Type)
    (route : Course)
    (chooses helped blocked reaches attributable : Course → Prop)
    (decision : chooses route ∧ helped route)
    (obstruction : blocked route)
    (hindrance : ∀ x, blocked x → ¬ reaches x)
    (own : ∀ x, chooses x → helped x → attributable x)
    : (attributable route ∧ ¬ reaches route) ∧ ¬ (∀ x, attributable x → reaches x) := by
  have h := own _ decision.1 decision.2
  have n := hindrance _ obstruction
  exact ⟨⟨h,n⟩,fun all => n (all _ h)⟩

/-- ST I. 83.1, ad 5 Natural end and bodily disposition. -/
theorem a_common_desire_for_happiness_can_persist_when_a_bodily_inclination_is_reviewed_and_refused
    (Occasion : Type)
    (follows resists : Occasion)
    (wantsHappiness bodilyPull accepts : Occasion → Prop)
    (ultimate : ∀ x, wantsHappiness x)
    (inclination : bodilyPull follows ∧ bodilyPull resists)
    (outcomes : accepts follows ∧ ¬ accepts resists)
    : (wantsHappiness follows ∧ wantsHappiness resists) ∧ follows ≠ resists ∧ ¬ (∀ x, bodilyPull x → accepts x) := by
  exact ⟨⟨ultimate _,ultimate _⟩,fun e => outcomes.2 (e ▸ outcomes.1),fun all => outcomes.2 (all _ inclination.2)⟩

/-- ST I. 83.1, ad 5 How acquired character enters responsibility. -/
theorem the_acquisition_of_a_disposition_can_change_how_strongly_one_option_attracts_without_settling_the_choice
    (History : Type)
    (trained untrained : History)
    (undertakes : History → Prop)
    (attraction : History → Nat)
    (consents : History → Prop)
    (training : undertakes trained ∧ ¬ undertakes untrained)
    (change : attraction untrained < attraction trained)
    (review : ¬ consents trained)
    : trained ≠ untrained ∧ (∃ h, undertakes h ∧ ¬ consents h) ∧ ¬ (∀ x y, attraction x < attraction y → consents y) := by
  exact ⟨fun e => training.2 (e ▸ training.1),⟨trained,training.1,review⟩,fun all => review (all _ _ change)⟩

end Aquinas.Prima
