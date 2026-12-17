import Scholasticism.Lombard.InstitutionAndPrefigurationArguments
import Scholasticism.Aquinas.LikenessBeforeTheImageAndLikenessAsItsPerfection

namespace Aquinas.Prima

/-- ST I. 94.1, arg. 1 The sense of happiness in the two authorities. -/
theorem freedom_from_fear_and_sorrow_in_paradise_cannot_by_itself_establish_the_unlosable_happiness_of_final_vision
    (State : Type)
    (innocence : State)
    (fears grieves rejoices canLose finalVision : State → Prop)
    (paradise : ¬ fears innocence ∧ ¬ grieves innocence ∧ rejoices innocence)
    (mutable : canLose innocence)
    (finalCondition : ∀ s, finalVision s → ¬ canLose s)
    : (¬ fears innocence ∧ ¬ grieves innocence ∧ rejoices innocence) ∧ ¬ finalVision innocence ∧ ¬ (∀ s, ¬ fears s → ¬ grieves s → finalVision s) := by
  have no : ¬ finalVision innocence := fun h => finalCondition _ h mutable
  exact ⟨paradise,no,fun all => no (all _ paradise.1 paradise.2.1)⟩

/-- ST I. 94.1, arg. 2 The scope of a good will. -/
theorem the_general_promise_for_a_good_will_yields_the_vision_now_only_if_that_vision_is_a_fitting_object_of_the_will_now
    (Good : Type)
    (vision : Good)
    (fittingNow hasNow promised : Good → Prop)
    (sufficiency : ∀ x, fittingNow x → hasNow x)
    (prize : promised vision)
    (future : ¬ hasNow vision)
    : (promised vision ∧ ¬ fittingNow vision) ∧ ¬ (∀ x, promised x → hasNow x) := by
  exact ⟨⟨prize,fun h => future (sufficiency _ h)⟩,fun all => future (all _ prize)⟩

/-- ST I. 94.1, arg. 3 The Master’s without a medium. -/
theorem lombards_contrast_with_instruction_through_a_visible_sign_does_not_make_adams_inward_apprehension_the_final_mode_of_vision
    (State : Type)
    (present innocence finalState : State)
    (inward finalExcellence bySign prompted : State → Prop)
    (ordinary : ¬ inward present)
    (adam : inward innocence)
    (limited : ¬ finalExcellence innocence)
    (saints : finalExcellence finalState)
    (instruction : bySign present)
    (visible : ∀ s, bySign s → prompted s)
    : (bySign present ∧ prompted present) ∧ (inward innocence ∧ innocence ≠ finalState) ∧ ¬ (∀ s, inward s → finalExcellence s) := by
  have h := Lombard.sacramental_teaching_by_visible_things_presupposes_a_change_in_human_apprehension_without_equating_adams_sight_with_final_vision present innocence finalState inward finalExcellence bySign prompted ordinary adam limited saints instruction visible
  exact ⟨h.1,⟨adam,h.2.1.2⟩,h.2.2⟩

/-- ST I. 94.1, s. c. The order in 1 Corinthians. -/
theorem the_priority_of_animal_life_in_paul_excludes_the_later_spiritual_mode_from_the_first_stage_under_the_stated_order
    (Stage : Type)
    (first later : Stage)
    (finalSpiritual essentialVision : Stage → Prop)
    (order : ¬ finalSpiritual first ∧ finalSpiritual later)
    (belongs : ∀ s, essentialVision s → finalSpiritual s)
    : (first ≠ later ∧ ¬ essentialVision first) ∧ ¬ (∀ s, finalSpiritual later → essentialVision s) := by
  have no : ¬ essentialVision first := fun v => order.1 (belongs _ v)
  exact ⟨⟨fun e => order.1 (e ▸ order.2),no⟩,fun all => no (all _ order.2)⟩

/-- ST I. 94.1, co. The inference from the fall. -/
theorem adams_actual_fall_excludes_a_standing_state_of_essential_vision_while_leaving_a_proposed_rapture_separate
    (Person : Type)
    (adam : Person)
    (ordinary fixed falls : Person → Prop)
    (vision : ∀ x, ordinary x → fixed x)
    (steadfast : ∀ x, fixed x → ¬ falls x)
    (fall : falls adam)
    : ¬ ordinary adam ∧ (∃ exceptional : Bool, exceptional = true ∧ ¬ ordinary adam) ∧ (∃ exceptional : Bool, exceptional = false ∧ ¬ ordinary adam) := by
  have neg := the_original_possibility_of_falling_excludes_ordinary_beatific_vision Person adam ordinary fixed falls vision steadfast fall
  exact ⟨neg,⟨true,rfl,neg⟩,false,rfl,neg⟩

/-- ST I. 94.1, co. The intelligible effects as mirrors. -/
theorem the_rank_of_adams_apprehension_can_exceed_our_ordinary_inference_through_sensible_effects_and_fall_short_of_final_vision
    (Stage : Type)
    (present innocence endState : Stage)
    (inward finalMode : Stage → Prop)
    (clarity : Stage → Nat)
    (ordinary : ¬ inward present)
    (first : inward innocence)
    (bounded : ¬ finalMode innocence)
    (finalCase : finalMode endState)
    (mirrors : clarity present < clarity innocence ∧ clarity innocence < clarity endState)
    : (innocence ≠ present ∧ innocence ≠ endState) ∧ (clarity present < clarity endState) ∧ ¬ (∀ s, inward s → finalMode s) := by
  have h := Lombard.adams_inward_apprehension_of_the_creator_has_a_mode_distinct_from_hearing_alone_and_from_the_saints_final_vision present innocence endState inward finalMode ordinary first bounded finalCase
  exact ⟨h.1,Nat.lt_trans mirrors.1 mirrors.2,h.2⟩

/-- ST I. 94.1, co. The scope of Augustine’s conjecture. -/
theorem a_possible_illumination_before_the_fall_and_a_sign_after_it_do_not_settle_the_mode_of_every_earlier_divine_address
    (Occasion : Type)
    (inwardCase signCase evening : Occasion)
    (admissibleEarlier inward bySign later : Occasion → Prop)
    (alternatives : (admissibleEarlier inwardCase ∧ inward inwardCase) ∧ (admissibleEarlier signCase ∧ bySign signCase ∧ ¬ inward signCase))
    (narrative : later evening ∧ bySign evening)
    : (∃ e, admissibleEarlier e ∧ inward e) ∧ (∃ e, admissibleEarlier e ∧ bySign e) ∧ ¬ (∀ e, admissibleEarlier e → inward e) ∧ (later evening ∧ bySign evening) := by
  exact ⟨⟨inwardCase,alternatives.1⟩,⟨signCase,alternatives.2.1,alternatives.2.2.1⟩,fun all => alternatives.2.2.2 (all _ alternatives.2.1),narrative⟩

/-- ST I. 94.1, ad 1 The qualified happiness of paradise. -/
theorem original_rectitude_supports_a_qualified_happy_life_without_the_vision_that_would_complete_it
    (State : Type)
    (innocence : State)
    (integrity happyNow sees goal : State → Prop)
    (original : integrity innocence)
    (appropriate : ∀ s, integrity s → happyNow s)
    (future : ¬ sees innocence)
    (fulfillment : ∀ s, goal s → sees s)
    : (happyNow innocence ∧ ¬ goal innocence) ∧ ¬ (∀ s, happyNow s → goal s) := by
  have h := appropriate _ original
  have no := fun g => future (fulfillment _ g)
  exact ⟨⟨h,no⟩,fun all => no (all _ h)⟩

/-- ST I. 94.1, ad 2 The ordering of desire. -/
theorem to_will_a_reward_in_its_due_order_is_different_from_demanding_its_immediate_possession_while_still_meriting_it
    (Stage : Type)
    (merit reward : Stage)
    (prizeDue wantsInOrder : Stage → Prop)
    (time : ¬ prizeDue merit ∧ prizeDue reward)
    (order : ∀ s, wantsInOrder s → prizeDue s)
    (finalDesire : wantsInOrder reward)
    : (¬ wantsInOrder merit ∧ wantsInOrder reward) ∧ merit ≠ reward := by
  exact ⟨⟨fun w => time.1 (order _ w),finalDesire⟩,fun e => time.1 (e ▸ time.2)⟩

/-- ST I. 94.1, ad 3 The two media and the two obscurities. -/
theorem the_absence_of_a_demonstrative_middle_does_not_eliminate_the_mirror_in_which_one_sees_or_the_finitude_of_the_effect
    (State : Type)
    (innocence : State)
    (knowsInEffect needsDemonstration finiteLight distracted : State → Prop)
    (direct : knowsInEffect innocence ∧ ¬ needsDemonstration innocence)
    (condition : finiteLight innocence ∧ ¬ distracted innocence)
    : (knowsInEffect innocence ∧ finiteLight innocence) ∧ ¬ (∀ s, knowsInEffect s → needsDemonstration s) ∧ ¬ (∀ s, finiteLight s → distracted s) := by
  exact ⟨⟨direct.1,condition.1⟩,fun all => direct.2 (all _ direct.1),fun all => condition.2 (all _ condition.1)⟩

end Aquinas.Prima
