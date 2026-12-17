import Scholasticism.Aquinas.AttentionAppearanceAndThePracticalRuleUnderPassion
import Scholasticism.Aquinas.FiveExecutingOrdersAndTheTwoReadingsOfDanielsThousands

namespace Aquinas.Prima

/-- ST I. 113.1, arg. 1 The two capacities attributed to the adult. -/
theorem success_in_one_case_of_self_government_does_not_secure_every_practical_application_of_a_known_rule
    (Case : Type)
    (ordinary hard : Case)
    (knowsRule avoidsWrong : Case → Prop)
    (principle : ∀ c, knowsRule c)
    (success : avoidsWrong ordinary)
    (failure : ¬ avoidsWrong hard)
    : ((∃ c, knowsRule c ∧ avoidsWrong c) ∧ (∃ c, knowsRule c ∧ ¬ avoidsWrong c)) ∧ ¬ (∀ c, knowsRule c → avoidsWrong c) := by
  exact ⟨⟨⟨ordinary,principle _,success⟩,⟨hard,principle _,failure⟩⟩,fun rule => failure (rule _ (principle _))⟩

/-- ST I. 113.1, arg. 2 The guard who never sleeps. -/
theorem the_keeper_of_israel_can_protect_a_person_at_every_time_while_using_an_appointed_minister_at_a_particular_time
    (Occasion : Type)
    (journey : Occasion)
    (watched assisted delegated : Occasion → Prop)
    (psalm : ∀ t, watched t)
    (commission : delegated journey)
    (ministry : ∀ t, delegated t → assisted t)
    : (watched journey ∧ assisted journey) ∧ ¬ (∀ t, watched t → ¬ assisted t) := by
  have helped := ministry _ commission
  exact ⟨⟨psalm _,helped⟩,fun r => r _ (psalm _) helped⟩

/-- ST I. 113.1, arg. 3 Ahab pronounces the sentence. -/
theorem a_penalty_for_losing_a_prisoner_depends_on_the_terms_of_that_charge_and_cannot_be_transferred_to_every_guardian
    (Case : Type)
    (prisoner ward : Case)
    (lost guaranteed warned fulfilled : Case → Prop)
    (contract : lost prisoner ∧ guaranteed prisoner)
    (sanction : ∀ c, guaranteed c → lost c → ¬ fulfilled c)
    (spiritual : lost ward ∧ warned ward)
    (duty : ∀ c, warned c → fulfilled c)
    : (¬ fulfilled prisoner ∧ fulfilled ward ∧ lost ward) ∧ ¬ (∀ c, lost c → ¬ fulfilled c) := by
  have ok := duty _ spiritual.2
  exact ⟨⟨sanction _ contract.2 contract.1,ok,spiritual.1⟩,fun r => r _ spiritual.1 ok⟩

/-- ST I. 113.1, s. c. Who receives the command in the psalm?. -/
theorem a_command_to_guard_the_traveler_on_his_ways_does_not_command_the_traveler_to_create_a_danger_to_test_that_protection
    (Person Act : Type)
    (traveler angel : Person)
    (guard leap : Act)
    (commissioned : Person → Act → Prop)
    (forbidden : Person → Act → Prop)
    (psalm : commissioned angel guard)
    (test : forbidden traveler leap)
    (consistency : ∀ x d, forbidden x d → ¬ commissioned x d)
    : (commissioned angel guard ∧ ¬ commissioned traveler leap) ∧ ¬ (commissioned angel guard → commissioned traveler leap) := by
  have n := consistency _ _ test
  exact ⟨⟨psalm,n⟩,fun r => n (r psalm)⟩

/-- ST I. 113.1, s. c. In the Psalm gloss and the Gospel. -/
theorem angelic_service_to_christ_can_be_for_the_good_of_his_members_without_making_the_messengers_his_superiors
    (Agent : Type)
    (christ messenger disciple : Agent)
    (helps higher directsAsGuardian : Agent → Agent → Prop)
    (benefits : Agent → Prop)
    (service : helps messenger christ ∧ benefits disciple)
    (lordship : higher christ messenger)
    (order : ∀ x y, higher x y → ¬ higher y x)
    (office : ∀ x y, directsAsGuardian x y → higher x y)
    : (helps messenger christ ∧ benefits disciple ∧ ¬ directsAsGuardian messenger christ) ∧ ¬ (∀ x y, helps x y → directsAsGuardian x y) := by
  have n := fun h => order _ _ lordship (office _ _ h)
  exact ⟨⟨service.1,service.2,n⟩,fun r => n (r _ _ service.1)⟩

/-- ST I. 113.1, co. From variable judgment to stable direction. -/
theorem instability_in_either_practical_judgment_or_desire_can_call_for_the_direction_of_a_guardian_under_the_providential_rule
    (Person : Type)
    (thinker lover : Person)
    (judgmentFails desireFails liable needs guarded : Person → Prop)
    (cases : judgmentFails thinker ∧ desireFails lover)
    (exposed : ∀ x, judgmentFails x ∨ desireFails x → liable x)
    (rule : ∀ x, liable x → needs x)
    (appointment : ∀ x, needs x → guarded x)
    : (guarded thinker ∧ guarded lover) ∧ (∀ x, judgmentFails x ∨ desireFails x → needs x) := by
  have applyGuard : ∀ x, judgmentFails x ∨ desireFails x → guarded x := fun x h => variable_practical_judgment_can_call_for_stable_guidance Person x liable needs guarded (exposed _ h) rule appointment
  exact ⟨⟨applyGuard _ (Or.inl cases.1),applyGuard _ (Or.inr cases.2)⟩,fun x h => rule _ (exposed _ h)⟩

/-- ST I. 113.1, ad 1 A universal habit and its particular exercise. -/
theorem retaining_a_general_rule_during_a_mistaken_particular_judgment_leaves_room_for_help_in_applying_it
    (Person : Type)
    (wayfarer : Person)
    (habitual activeRule mistaken advised : Person → Prop)
    (retention : habitual wayfarer)
    (mistake : mistaken wayfarer)
    (conflict : ∀ a, mistaken a → ¬ activeRule a)
    (counsel : advised wayfarer)
    : (habitual wayfarer ∧ ¬ activeRule wayfarer ∧ advised wayfarer) ∧ ¬ (∀ a, habitual a → activeRule a) := by
  have h := Aquinas.AttentionAppearanceAndThePracticalRuleUnderPassion.retaining_the_universal_habit_and_currently_judging_a_particular_falsely_does_not_require_two_conflicting_actual_judgments wayfarer habitual activeRule mistaken retention mistake conflict
  exact ⟨⟨h.1.1,h.1.2,counsel⟩,h.2⟩

/-- ST I. 113.1, ad 2 Inclination toward the end and judgment about the way. -/
theorem the_infusion_of_a_good_inclination_and_the_teaching_of_a_practical_means_can_contribute_to_a_single_good_act
    (Agent : Type)
    (god angel pupil : Agent)
    (infuses teaches : Agent → Agent → Prop)
    (inclined knowsWay goodAct : Agent → Prop)
    (grace : infuses god pupil)
    (teaching : teaches angel pupil)
    (first : ∀ a p, infuses a p → inclined p)
    (second : ∀ a p, teaches a p → knowsWay p)
    (act : ∀ p, inclined p → knowsWay p → goodAct p)
    (unique : ∀ a p, infuses a p → a = god)
    (created : angel ≠ god)
    : (inclined pupil ∧ knowsWay pupil ∧ goodAct pupil) ∧ ¬ infuses angel pupil ∧ ¬ (∀ a p, teaches a p → infuses a p) := by
  have i := first _ _ grace
  have k := second _ _ teaching
  have n : ¬ infuses angel pupil := fun h => created (unique _ _ h)
  exact ⟨⟨i,k,act _ i k⟩,n,fun r => n (r _ _ teaching)⟩

/-- ST I. 113.1, ad 3 When the charge goes wrong. -/
theorem the_rejection_of_a_guardians_faithful_warning_supplies_a_loss_whose_occurrence_alone_does_not_establish_negligence
    (Occasion : Type)
    (refused : Occasion)
    (warned accepts lost dutyFulfilled negligent : Occasion → Prop)
    (warning : warned refused)
    (refusal : ¬ accepts refused)
    (loss : lost refused)
    (duty : ∀ t, warned t → dutyFulfilled t)
    (blame : ∀ t, negligent t → ¬ dutyFulfilled t)
    : (dutyFulfilled refused ∧ ¬ accepts refused ∧ lost refused ∧ ¬ negligent refused) ∧ ¬ (∀ t, lost t → negligent t) := by
  have f := duty _ warning
  have n := fun h => blame _ h f
  exact ⟨⟨f,refusal,loss,n⟩,fun r => n (r _ loss)⟩

end Aquinas.Prima
