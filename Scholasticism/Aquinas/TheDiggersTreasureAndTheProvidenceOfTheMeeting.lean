import Scholasticism.Aquinas.TheInterruptionOfATendencyAndTheMeetingOfTwoCauses

namespace Aquinas.Prima

/-- ST I. 116.1, arg. 1 Gregory’s reason for refusing the word fate. -/
theorem the_star_coming_to_rest_over_the_child_cannot_be_used_as_if_the_child_had_followed_the_star_to_his_birth
    (Agent : Type)
    (star child : Agent)
    (follows : Agent → Agent → Prop)
    (matthew : follows star child)
    (direction : ∀ x y, follows x y → ¬ follows y x)
    : (follows star child ∧ ¬ follows child star ∧ star ≠ child) ∧ ¬ (∀ x y, follows x y → follows y x) := by
  have n := direction _ _ matthew
  exact ⟨⟨matthew,n,fun e => n (by simpa [e] using matthew)⟩,fun all => n (all _ _ matthew)⟩

/-- ST I. 116.1, arg. 2 What has been spoken beforehand. -/
theorem deriving_the_name_fate_from_what_has_been_spoken_before_only_excludes_chance_under_an_unqualified_sense_of_chance
    (Agent Event : Type)
    (arranger worker : Agent)
    (meeting : Event)
    (foresees announces : Agent → Event → Prop)
    (announcement : announces arranger meeting)
    (plan : ∀ a e, announces a e → foresees a e)
    (unaware : ¬ foresees worker meeting)
    : (foresees arranger meeting ∧ ¬ foresees worker meeting ∧ arranger ≠ worker) ∧ ¬ (∀ x y e, announces x e → foresees y e) := by
  have h := plan _ _ announcement
  exact ⟨⟨h,unaware,fun eq => unaware (eq ▸ h)⟩,fun all => unaware (all _ _ _ announcement)⟩

/-- ST I. 116.1, s. c. What makes the definition applicable?. -/
theorem boethiuss_definition_applies_to_an_existing_order_of_mobile_causes_when_such_an_order_has_been_given
    (Order : Type)
    (course : Order)
    (inMovables connects calledFate : Order → Prop)
    (actual : inMovables course ∧ connects course)
    (definitionOfFate : ∀ orderItem, calledFate orderItem ↔ inMovables orderItem ∧ connects orderItem)
    : (∃ orderItem, calledFate orderItem ∧ inMovables orderItem) ∧ ¬ (∀ orderItem, ¬ calledFate orderItem) := by
  have h := (definitionOfFate _).2 actual
  exact ⟨⟨course,h,actual.1⟩,fun all => all _ h⟩

/-- ST I. 116.1, co. The two servants. -/
theorem the_master_can_intend_the_meeting_in_structuring_two_errands_while_each_servant_intends_only_their_own_errand
    (Agent Event : Type)
    (master left right : Agent)
    (meeting : Event)
    (intends : Agent → Event → Prop)
    (arranges : Agent → Agent → Event → Prop)
    (dispatch : arranges master left meeting ∧ arranges master right meeting)
    (purpose : ∀ x y e, arranges x y e → intends x e)
    (incidental : ¬ intends left meeting ∧ ¬ intends right meeting)
    : (intends master meeting ∧ ¬ intends left meeting ∧ ¬ intends right meeting) ∧ master ≠ left ∧ master ≠ right := by
  have h := an_encounter_unintended_by_the_servants_can_be_intended_by_the_master Agent Event master left right meeting intends arranges dispatch purpose incidental
  exact ⟨h,fun e => h.2.1 (e ▸ h.1),fun e => h.2.2 (e ▸ h.1)⟩

/-- ST I. 116.1, co. The grave and the treasure. -/
theorem a_digger_can_find_an_unintended_treasure_where_an_informed_director_intended_the_intersection_of_two_descriptions
    (Agent End : Type)
    (director digger : Agent)
    (digging finding : End)
    (intends knows : Agent → End → Prop)
    (grave : intends digger digging ∧ ¬ intends digger finding)
    (design : knows director finding ∧ intends director finding)
    : (intends digger digging ∧ intends director finding ∧ director ≠ digger) ∧ digging ≠ finding ∧ ¬ (∀ a e, knows a e → intends digger e) := by
  exact ⟨⟨grave.1,design.2,fun eq => grave.2 (eq ▸ design.2)⟩,fun eq => grave.2 (eq ▸ grave.1),fun all => grave.2 (all _ _ design.1)⟩

/-- ST I. 116.1, co. Whether providence leaves room for the contingent. -/
theorem the_two_extreme_accounts_of_chance_and_birth_configurations_are_both_excluded_on_the_preceding_premises
    (Event : Type)
    (meeting choice : Event)
    (localChance provided voluntary starDetermined : Event → Prop)
    (meetingCase : localChance meeting ∧ provided meeting)
    (freeCase : voluntary choice ∧ ¬ starDetermined choice)
    : ¬ (∀ e, localChance e → ¬ provided e) ∧ ¬ (∀ e, voluntary e → starDetermined e) := by
  exact ⟨fun all => all _ meetingCase.1 meetingCase.2,fun all => freeCase.2 (all _ freeCase.1)⟩

/-- ST I. 116.1, ad 1 Gregory’s usage and Augustine’s advice. -/
theorem rejecting_the_astrological_sense_of_fate_is_compatible_with_recognizing_a_divinely_ordered_series_under_a_different_use_of_the_word
    (Sense : Type)
    (astrological providential : Sense)
    (affirmed misunderstanding : Sense → Prop)
    (judgment : ¬ affirmed astrological ∧ affirmed providential)
    (usage : misunderstanding astrological)
    : (affirmed providential ∧ misunderstanding astrological ∧ providential ≠ astrological) ∧ ¬ (∀ x y, affirmed x → affirmed y) := by
  exact ⟨⟨judgment.2,usage,fun eq => judgment.1 (eq ▸ judgment.2)⟩,fun all => judgment.1 (all _ _ judgment.2)⟩

/-- ST I. 116.1, ad 2 Relative to which cause?. -/
theorem being_unforeseen_by_the_immediate_agent_is_compatible_with_the_universal_providence_invoked_against_absolute_chance
    (Event : Type)
    (discovery : Event)
    (locallyExpected provided absolutelyChancy : Event → Prop)
    (unplanned : ¬ locallyExpected discovery)
    (comprehensive : ∀ e, provided e)
    (definitionOfChance : ∀ e, absolutelyChancy e → ¬ provided e)
    : (¬ locallyExpected discovery ∧ provided discovery ∧ ¬ absolutelyChancy discovery) ∧ ¬ (∀ e, provided e → locallyExpected e) := by
  have h := a_chance_event_for_the_particular_agent_can_still_belong_to_the_providence_under_which_augustine_denies_absolute_chance Event discovery locallyExpected provided absolutelyChancy unplanned comprehensive definitionOfChance
  exact ⟨h.1,fun all => unplanned (all _ h.1.2.1)⟩

end Aquinas.Prima
