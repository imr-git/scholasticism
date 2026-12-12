import Scholasticism.Lombard.GrowthAndTemptationArguments
import Scholasticism.Aquinas.TheFirstTeacherTheNamingOfAnimalsAndTheStonesInTheRiver

namespace Aquinas.Prima

/-- ST I. 94.4, arg. 1 The timing of the transgression. -/
theorem the_order_of_seduction_and_the_outward_transgression_does_not_place_seduction_before_every_interior_fault
    (pride seduction deed : Nat)
    (stages : pride < seduction ∧ seduction < deed)
    : (pride < deed ∧ seduction < deed) ∧ ¬ seduction < pride := by
  exact ⟨⟨Nat.lt_trans stages.1 stages.2,stages.2⟩,Nat.not_lt_of_ge (Nat.le_of_lt stages.1)⟩

/-- ST I. 94.4, arg. 2 The proposed explanation for the woman’s composure. -/
theorem the_masters_account_of_what_eve_thought_and_his_account_of_the_speaker_do_not_identify_the_causes
    (Cause : Type)
    (createdPower tempter : Cause)
    (supposed actual : Cause → Prop)
    (expectation : supposed createdPower)
    (account : actual tempter)
    (distinct : createdPower ≠ tempter)
    (single : ∀ a b, actual a → actual b → a = b)
    : (supposed createdPower ∧ ¬ actual createdPower) ∧ ¬ (∀ c, supposed c → actual c) := by
  have h := Lombard.the_womans_belief_in_a_created_power_of_speech_does_not_identify_the_serpents_actual_speaker createdPower tempter supposed actual expectation account distinct single
  exact ⟨⟨expectation,h.1⟩,h.2⟩

/-- ST I. 94.4, arg. 3 Apparent size and judged size. -/
theorem the_change_of_apparent_size_with_distance_does_not_force_a_change_of_judgment_about_the_objects_size
    (nearView farView judgedSize : Nat)
    (distance : farView < nearView)
    : nearView ≠ farView ∧ ¬ (nearView = judgedSize ∧ farView = judgedSize) := by
  have n := (Nat.ne_of_lt distance).symm
  exact ⟨n,fun h => n (h.1.trans h.2.symm)⟩

/-- ST I. 94.4, arg. 4 A dreamer who knows he is dreaming. -/
theorem augustines_recognition_that_he_was_dreaming_can_coexist_with_his_mistake_about_the_friend_to_whom_he_seemed_to_speak
    (Content : Type)
    (bodilyScene imaginedFriend : Content)
    (appears recognizesImage mistakes : Content → Prop)
    (aware : appears bodilyScene ∧ recognizesImage bodilyScene ∧ ¬ mistakes bodilyScene)
    (conversation : appears imaginedFriend ∧ mistakes imaginedFriend)
    : (∃ x, appears x ∧ recognizesImage x ∧ ¬ mistakes x) ∧ (∃ x, appears x ∧ mistakes x) ∧ bodilyScene ≠ imaginedFriend := by
  exact ⟨⟨bodilyScene,aware⟩,⟨imaginedFriend,conversation⟩,fun e => aware.2.2 (e ▸ conversation.2)⟩

/-- ST I. 94.4, arg. 5 The missing step from hearing to belief. -/
theorem a_false_report_about_a_future_event_can_be_heard_without_the_hearer_knowing_either_the_event_or_the_truth_of_the_report
    (Report : Type)
    (prediction : Report)
    (hears independentlyKnows trueReport accepts : Report → Prop)
    (testimony : hears prediction ∧ ¬ independentlyKnows prediction ∧ ¬ trueReport prediction)
    (suspension : ¬ accepts prediction)
    : (hears prediction ∧ ¬ trueReport prediction) ∧ ¬ (∀ r, hears r → ¬ independentlyKnows r → accepts r) := by
  exact ⟨⟨testimony.1,testimony.2.2⟩,fun rule => suspension (rule _ testimony.1 testimony.2.1)⟩

/-- ST I. 94.4, s. c. The reversal in the quotation of Augustine. -/
theorem taking_the_true_for_false_and_taking_the_false_for_true_are_independent_directions_of_error_on_the_same_test_cases
    (Claim : Type)
    (truth falsehood : Claim)
    (trueOf affirmedByYesJudge affirmedByNoJudge : Claim → Prop)
    (cases : trueOf truth ∧ ¬ trueOf falsehood)
    (affirmative : ∀ p, affirmedByYesJudge p)
    (negative : ∀ p, ¬ affirmedByNoJudge p)
    : ((∀ p, trueOf p → affirmedByYesJudge p) ∧ ¬ (∀ p, affirmedByYesJudge p → trueOf p)) ∧ ((∀ p, affirmedByNoJudge p → trueOf p) ∧ ¬ (∀ p, trueOf p → affirmedByNoJudge p)) := by
  exact ⟨⟨fun p _ => affirmative p,fun h => cases.2 (h _ (affirmative _))⟩,⟨fun p h => (negative p h).elim,fun h => negative _ (h _ cases.1)⟩⟩

/-- ST I. 94.4, co. The earlier account of slight opinion. -/
theorem the_exclusion_of_every_intellectual_evil_in_the_state_of_rectitude_excludes_even_a_slight_adherence_to_falsehood
    (State : Type)
    (innocence : State)
    (hasIntellectualEvil assentsToFalse incompleteKnowledge lacksGlory : State → Prop)
    (integrity : ¬ hasIntellectualEvil innocence)
    (truthGood : ∀ s, assentsToFalse s → hasIntellectualEvil s)
    (limits : incompleteKnowledge innocence ∧ lacksGlory innocence)
    : (incompleteKnowledge innocence ∧ lacksGlory innocence ∧ ¬ assentsToFalse innocence) ∧ ¬ (∀ s, incompleteKnowledge s → assentsToFalse s) := by
  have n := fun h => integrity (truthGood _ h)
  exact ⟨⟨limits.1,limits.2,n⟩,fun all => n (all _ limits.1)⟩

/-- ST I. 94.4, co. Judgment and the order of powers. -/
theorem error_from_the_lower_powers_is_excluded_while_original_order_persists_without_making_every_object_present_to_the_intellect
    (State : Type)
    (innocence : State)
    (rectitude lowerInterference mistaken knowsAll : State → Prop)
    (ordered : rectitude innocence)
    (errorSource : ∀ x, mistaken x → lowerInterference x)
    (order : ∀ x, rectitude x → ¬ lowerInterference x)
    (limited : ¬ knowsAll innocence)
    : (¬ mistaken innocence ∧ ¬ knowsAll innocence) ∧ ¬ (∀ s, ¬ mistaken s → knowsAll s) := by
  have n := original_rectitude_excludes_error_from_a_disordered_lower_power State innocence mistaken lowerInterference rectitude ordered errorSource order
  exact ⟨⟨n,limited⟩,fun all => limited (all _ n)⟩

/-- ST I. 94.4, ad 1 The narrative order in Augustine. -/
theorem augustines_prior_love_of_ones_own_power_places_the_seduction_after_an_interior_fault_and_before_the_outward_act
    (pride deception deed : Nat)
    (recallsCommand : Nat → Prop)
    (prerequisite : pride < deception)
    (sequence : deception < deed)
    (memory : recallsCommand deception)
    : (recallsCommand deception ∧ pride < deed) ∧ ¬ (deception < pride) ∧ ¬ (deed ≤ deception) := by
  exact ⟨⟨memory,Nat.lt_trans prerequisite sequence⟩,Nat.not_lt_of_ge (Nat.le_of_lt prerequisite),Nat.not_le_of_lt sequence⟩

/-- ST I. 94.4, ad 2 Two readings of the serpent’s speech. -/
theorem an_extraordinary_operation_through_the_serpent_would_not_give_speech_to_the_serpent_by_nature
    (Subject : Type)
    (serpent : Subject)
    (speechOccurred naturalSpeaker usedByAnother : Subject → Prop)
    (voice : speechOccurred serpent)
    (distinction : usedByAnother serpent ∧ ¬ naturalSpeaker serpent)
    : (speechOccurred serpent ∧ usedByAnother serpent) ∧ ¬ (∀ s, speechOccurred s → naturalSpeaker s) := by
  exact ⟨⟨voice,distinction.1⟩,fun all => distinction.2 (all _ voice)⟩

/-- ST I. 94.4, ad 3 How reason judges appearances. -/
theorem a_rational_judgment_corrected_for_distance_can_match_the_object_although_the_visual_presentation_differs
    (appearance judged actualSize : Nat)
    (perspective : appearance < actualSize)
    (correction : judged = actualSize)
    : judged ≠ appearance ∧ ¬ (judged ≠ actualSize) := by
  exact ⟨fun equal => (Nat.ne_of_lt perspective) (equal.symm.trans correction),fun different => different correction⟩

/-- ST I. 94.4, ad 4 Imputation during sleep. -/
theorem a_dream_appearance_during_suspended_rational_use_need_not_be_an_imputable_waking_judgment
    (Episode : Type)
    (dream : Episode)
    (hasImages usesReason imputed : Episode → Prop)
    (sleep : hasImages dream ∧ ¬ usesReason dream)
    (criterion : ∀ x, imputed x → usesReason x)
    : (hasImages dream ∧ ¬ imputed dream) ∧ ¬ (∀ x, hasImages x → imputed x) := by
  have n := fun h => sleep.2 (criterion _ h)
  exact ⟨⟨sleep.1,n⟩,fun all => n (all _ sleep.1)⟩

/-- ST I. 94.4, ad 5 What an unverified prediction warrants. -/
theorem a_true_judgment_of_possibility_can_accompany_a_false_prediction_without_any_assent_to_its_actual_fulfillment
    (Event : Type)
    (reported : Event)
    (possible actual acceptsPossible acceptsActual : Event → Prop)
    (openCase : possible reported ∧ ¬ actual reported)
    (response : acceptsPossible reported ∧ ¬ acceptsActual reported)
    : (acceptsPossible reported ∧ possible reported) ∧ (¬ acceptsActual reported ∧ ¬ actual reported) ∧ ¬ (∀ e, acceptsPossible e → actual e) := by
  exact ⟨⟨response.1,openCase.1⟩,⟨response.2,openCase.2⟩,fun all => openCase.2 (all _ response.1)⟩

/-- ST I. 94.4, ad 5 The alternative appeal to divine aid. -/
theorem the_case_of_an_already_proud_will_that_did_not_seek_help_does_not_refute_the_alternative_of_divine_protection_during_integrity
    (Stage : Type)
    (innocent temptation : Stage)
    (intact sought receivesAid : Stage → Prop)
    (first : intact innocent ∧ sought innocent)
    (later : ¬ intact temptation ∧ ¬ sought temptation ∧ ¬ receivesAid temptation)
    (assistance : ∀ t, intact t → sought t → receivesAid t)
    : (receivesAid innocent ∧ ¬ receivesAid temptation) ∧ innocent ≠ temptation ∧ ¬ (∀ t, receivesAid t) := by
  have h := assistance _ first.1 first.2
  exact ⟨⟨h,later.2.2⟩,fun e => later.1 (e ▸ first.1),fun all => later.2.2 (all _)⟩

end Aquinas.Prima
