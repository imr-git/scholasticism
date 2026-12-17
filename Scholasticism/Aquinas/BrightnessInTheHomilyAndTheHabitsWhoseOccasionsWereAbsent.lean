import Scholasticism.Lombard.AvoidabilityAndOriginalVirtueArguments
import Scholasticism.Aquinas.LoveAndJoyWithoutFearAndTheRuleOfReasonOverThePassions

namespace Aquinas.Prima

/-- ST I. 95.3, arg. 1 Regulating a good movement. -/
theorem a_temperate_exercise_of_appetite_can_take_place_without_an_excess_that_needs_to_be_repressed
    (Act : Type)
    (desire : Act)
    (measured excessive governed : Act → Prop)
    (fitting : measured desire ∧ governed desire)
    (limit : ∀ a, measured a → ¬ excessive a)
    : (governed desire ∧ ¬ excessive desire) ∧ ¬ (∀ a, governed a → excessive a) := by
  have n := limit _ fitting.1
  exact ⟨⟨fitting.2,n⟩,fun h => n (h _ fitting.2)⟩

/-- ST I. 95.3, arg. 2 Several passions under one virtue. -/
theorem the_absence_of_fear_removes_one_occasion_for_fortitude_without_removing_hope_as_another
    (Passion : Type)
    (fear hope : Passion)
    (present governedByFortitude : Passion → Prop)
    (state : ¬ present fear ∧ present hope)
    (range : governedByFortitude fear ∧ governedByFortitude hope)
    : (∃ p, governedByFortitude p ∧ ¬ present p) ∧ (∃ p, governedByFortitude p ∧ present p) ∧ fear ≠ hope := by
  exact ⟨⟨fear,range.1,state.1⟩,⟨hope,range.2,state.2⟩,fun e => state.1 (e ▸ state.2)⟩

/-- ST I. 95.3, arg. 3 Why two acts cannot occur. -/
theorem the_absence_of_a_past_fault_or_of_anothers_misery_removes_the_immediate_occasion_for_penitence_or_mercy
    (State : Type)
    (first : State)
    (pastFault misery penitent mercifulSorrow : State → Prop)
    (absence : ¬ pastFault first ∧ ¬ misery first)
    (penance : ∀ s, penitent s → pastFault s)
    (mercy : ∀ s, mercifulSorrow s → misery s)
    : ¬ penitent first ∧ ¬ mercifulSorrow first := by
  exact ⟨fun h => absence.1 (penance _ h),fun h => absence.2 (mercy _ h)⟩

/-- ST I. 95.3, arg. 4 Two conditions named perseverance. -/
theorem the_later_fault_excludes_uninterrupted_perseverance_without_settling_whether_adam_previously_chose_to_persevere
    (Stage : Type)
    (first later : Stage)
    (inGood choosesToStay : Stage → Prop)
    (history : inGood first ∧ choosesToStay first ∧ ¬ inGood later)
    : (inGood first ∧ choosesToStay first) ∧ ¬ (∀ t, inGood t) ∧ first ≠ later := by
  exact ⟨⟨history.1,history.2.1⟩,fun all => history.2.2 (all _),fun e => history.2.2 (e ▸ history.1)⟩

/-- ST I. 95.3, arg. 5 The obscurity compatible with original rectitude. -/
theorem knowledge_through_a_created_effect_can_leave_room_for_faith_without_the_distraction_that_comes_after_the_fall
    (State : Type)
    (first : State)
    (mirror needsDemonstration limited distracted : State → Prop)
    (mode : mirror first ∧ ¬ needsDemonstration first)
    (original : limited first ∧ ¬ distracted first)
    : (mirror first ∧ limited first) ∧ ¬ (∀ t, limited t → distracted t) := by
  have h := the_absence_of_a_demonstrative_middle_does_not_eliminate_the_mirror_in_which_one_sees_or_the_finitude_of_the_effect State first mirror needsDemonstration limited distracted mode original
  exact ⟨h.1,h.2.2⟩

/-- ST I. 95.3, s. c. Two lists of qualities in one homily. -/
theorem the_printed_word_brightness_leaves_charity_out_of_the_summa_quotation_even_though_the_full_sermon_names_it
    (Quality : Type)
    (chastity temperance charity brightness : Quality)
    (master summa : Quality → Prop)
    (lword : ∀ x, master x ↔ (x = chastity ∨ x = temperance ∨ x = charity))
    (aword : ∀ x, summa x ↔ (x = chastity ∨ x = temperance ∨ x = brightness))
    (d1 : charity ≠ chastity)
    (d2 : charity ≠ temperance)
    (d3 : charity ≠ brightness)
    : (summa chastity ∧ summa temperance ∧ summa brightness) ∧ (master charity ∧ ¬ summa charity) ∧ ¬ (∀ x, master x → summa x) := by
  have h := Lombard.the_homily_as_quoted_in_the_two_scholastic_works_identifies_two_virtues_in_common_but_only_one_quotation_explicitly_names_charity chastity temperance charity brightness master summa lword aword d1 d2 d3
  exact ⟨⟨h.1.2.1,h.1.2.2.2,h.2.1.2.1⟩,⟨h.2.1.1,h.2.1.2.2⟩,h.2.2⟩

/-- ST I. 95.3, co. Rectitude and the acts it would govern. -/
theorem the_disposition_to_repent_and_to_relieve_misery_can_be_present_before_either_occasion_exists
    (State : Type)
    (first : State)
    (inclinedToRepent sin repents inclinedToHelp misery relieves : State → Prop)
    (dispositions : inclinedToRepent first ∧ inclinedToHelp first)
    (absence : ¬ sin first ∧ ¬ misery first)
    (contrition : ∀ s, repents s → sin s)
    (compassion : ∀ s, relieves s → misery s)
    : (inclinedToRepent first ∧ ¬ repents first) ∧ (inclinedToHelp first ∧ ¬ relieves first) := by
  have h := a_conditional_virtue_can_be_present_without_its_exercise State first inclinedToRepent sin repents dispositions.1 absence.1 contrition
  exact ⟨h,dispositions.2,fun r => absence.2 (compassion _ r)⟩

/-- ST I. 95.3, co. The analogy from shame. -/
theorem aristotles_conditional_shame_of_a_good_person_prescribes_a_response_without_requiring_a_disgraceful_deed
    (Situation : Type)
    (original hypothetical : Situation)
    (disgrace ashamed : Situation → Prop)
    (cases : ¬ disgrace original ∧ disgrace hypothetical)
    (sensitivity : ∀ s, disgrace s → ashamed s)
    (proper : ∀ s, ashamed s → disgrace s)
    : (¬ ashamed original ∧ ashamed hypothetical) ∧ original ≠ hypothetical ∧ (∀ s, disgrace s → ashamed s) := by
  exact ⟨⟨fun h => cases.1 (proper _ h),sensitivity _ cases.2⟩,fun e => cases.1 (e ▸ cases.2),sensitivity⟩

/-- ST I. 95.3, ad 1 The proper work of temperance and fortitude. -/
theorem the_proper_work_of_temperance_is_moderation_even_when_there_is_no_excess_to_correct
    (Passion : Type)
    (delight : Passion)
    (ordered excessive governed corrected : Passion → Prop)
    (delightful : ordered delight ∧ ¬ excessive delight)
    (measure : ∀ x, ordered x → governed x)
    (remedy : ∀ x, corrected x → excessive x)
    : (governed delight ∧ ¬ corrected delight) ∧ ¬ (∀ p, governed p → corrected p) := by
  have g := measure _ delightful.1
  have n := fun h => delightful.2 (remedy _ h)
  exact ⟨⟨g,n⟩,fun all => n (all _ g)⟩

/-- ST I. 95.3, ad 2 Whose evil is in view. -/
theorem one_can_oppose_the_demons_malice_without_undergoing_the_evil_of_sorrow_oneself
    (Person : Type)
    (adam demon : Person)
    (suffersMalice opposesMalice : Person → Prop)
    (agent : opposesMalice adam ∧ ¬ suffersMalice adam)
    (evil : suffersMalice demon)
    : (opposesMalice adam ∧ adam ≠ demon) ∧ ¬ (∀ x, opposesMalice x → suffersMalice x) := by
  exact ⟨⟨agent.1,fun e => agent.2 (e ▸ evil)⟩,fun h => agent.2 (h _ agent.1)⟩

/-- ST I. 95.3, ad 3 The reply by reference to the distinction. -/
theorem the_third_reply_inherits_the_habit_of_penitence_with_the_absence_of_its_actual_exercise
    (State : Type)
    (first : State)
    (inclined sin repents helps misery relieves : State → Prop)
    (dispositions : inclined first ∧ helps first)
    (absence : ¬ sin first ∧ ¬ misery first)
    (contrition : ∀ s, repents s → sin s)
    (compassion : ∀ s, relieves s → misery s)
    : ¬ (∀ s, inclined s → repents s) ∧ ¬ (∀ s, helps s → relieves s) := by
  have h := the_disposition_to_repent_and_to_relieve_misery_can_be_present_before_either_occasion_exists State first inclined sin repents helps misery relieves dispositions absence contrition compassion
  exact ⟨fun all => h.1.2 (all _ h.1.1),fun all => h.2.2 (all _ h.2.1)⟩

/-- ST I. 95.3, ad 4 Habit and circumstance. -/
theorem a_settled_choice_of_perseverance_and_the_complete_history_of_uninterrupted_goodness_have_distinct_truth_conditions
    (Stage : Type)
    (early late : Stage)
    (habitual inGood : Stage → Prop)
    (willCase : habitual early ∧ inGood early)
    (fall : ¬ inGood late)
    : (habitual early ∧ inGood early) ∧ (¬ (∀ t, inGood t)) ∧ early ≠ late := by
  exact ⟨willCase,fun all => fall (all _),fun e => fall (e ▸ willCase.2)⟩

/-- ST I. 95.3, ad 5 Faith and hope before final vision. -/
theorem the_absence_of_final_vision_leaves_the_object_of_faith_unseen_and_the_good_at_which_hope_aims_unpossessed
    (Person : Type)
    (adam : Person)
    (sees fixed falls possessesEnd faith hope : Person → Prop)
    (vision : ∀ x, sees x → fixed x)
    (steadfast : ∀ x, fixed x → ¬ falls x)
    (fall : falls adam)
    (future : ¬ possessesEnd adam)
    (endowments : (∀ x, ¬ sees x → x = adam → faith x) ∧ (∀ x, ¬ possessesEnd x → x = adam → hope x))
    : (¬ sees adam ∧ faith adam) ∧ (¬ possessesEnd adam ∧ hope adam) := by
  have n := the_original_possibility_of_falling_excludes_ordinary_beatific_vision Person adam sees fixed falls vision steadfast fall
  exact ⟨⟨n,endowments.1 _ n rfl⟩,future,endowments.2 _ future rfl⟩

/-- ST I. 95.3, s. c. The earlier commentary reasons from charity. -/
theorem the_loss_of_charity_in_the_homily_supplies_the_earlier_commentarys_argument_for_grace_before_the_fall
    (Phase Gift : Type)
    (first fallen : Phase)
    (chastity temperance charity immortality : Gift)
    (lost : Gift → Prop)
    (bears : Phase → Gift → Prop)
    (grace : Phase → Prop)
    (chaste : lost chastity)
    (temperate : lost temperance)
    (love : lost charity)
    (life : lost immortality)
    (deprivation : ∀ g, lost g → (bears first g ∧ ¬ bears fallen g))
    (divineGift : ∀ s, bears s charity → grace s)
    : (bears first charity ∧ grace first) ∧ ¬ bears fallen charity ∧ first ≠ fallen := by
  have h := Lombard.the_sermons_account_of_stripping_adam_distinguishes_original_possession_of_the_named_gifts_from_their_loss first fallen chastity temperance charity immortality lost bears chaste temperate love life deprivation
  exact ⟨⟨h.1.2.2.1,divineGift _ h.1.2.2.1⟩,h.2.1.2.2.1,h.2.2.1⟩

end Aquinas.Prima
