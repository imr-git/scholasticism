import Scholasticism.Aquinas.TheNaturalActWithinTheActOfBeatitude

namespace Aquinas.Prima

/-- ST I. 62.8, arg. 1 Does every retained nature retain every possibility?. -/
theorem preserving_a_created_nature_yields_the_present_possibility_of_sin_only_if_creation_entails_fallibility_under_every_added_perfection
    (Person : Type)
    (angel : Person)
    (glorious created fallible canSin : Person → Prop)
    (perfection : glorious angel)
    (retained : ∀ x, glorious x → created x)
    (fail : ∀ x, created x → fallible x)
    (moral : ∀ x, fallible x → canSin x)
    : created angel ∧ canSin angel := by
  have c := retained _ perfection
  exact ⟨c,moral _ (fail _ c)⟩

/-- ST I. 62.8, arg. 2 Medicine, and the scope of a rational power. -/
theorem the_power_of_one_art_to_produce_contrary_effects_does_not_by_itself_settle_the_moral_alternatives_of_another_rational_power
    (Person Kind : Type)
    (medicine will : Person)
    (health disease wrongdoing : Kind)
    (rational : Person → Prop)
    (canProduce : Person → Kind → Prop)
    (arts : rational medicine ∧ rational will)
    (outputs : canProduce medicine health ∧ canProduce medicine disease)
    (opposition : health ≠ disease)
    (scope : ¬ canProduce will wrongdoing)
    : (∃ x y, x ≠ y ∧ canProduce medicine x ∧ canProduce medicine y) ∧ ¬ (∀ p, rational p → canProduce p wrongdoing) := by
  exact ⟨⟨health,disease,opposition,outputs⟩,fun all => scope (all _ arts.2)⟩

/-- ST I. 62.8, arg. 3 Testing freedom by the two moral opposites. -/
theorem the_proposed_definition_of_free_choice_would_exclude_both_the_confirmed_and_the_hardened_cases_which_lombard_calls_free_in_distinct_respects
    (Person : Type)
    (confirmed hardened : Person)
    (free mayGood mayEvil : Person → Prop)
    (freeOnes : free confirmed ∧ free hardened)
    (stable : ¬ mayEvil confirmed)
    (hardenedCase : ¬ mayGood hardened)
    : (free confirmed ∧ ¬ mayEvil confirmed) ∧ ¬ (∀ a, free a → mayGood a ∧ mayEvil a) := by
  have h := Lombard.the_opposed_angelic_cases_refute_a_uniform_two_way_test_for_free_choice confirmed hardened free mayGood mayEvil freeOnes.1 freeOnes.2 stable hardenedCase
  exact ⟨⟨freeOnes.1,stable⟩,fun f => h.1 (fun a v => (f _ v).2)⟩

/-- ST I. 62.8, s. c. What Augustine says about the holy angels. -/
theorem the_absence_of_any_will_to_sin_at_the_actual_stage_and_the_inability_to_sin_over_all_admissible_choices_have_different_logical_scopes
    (Kind : Type)
    (present : Kind)
    (available wantsIllicit : Kind → Prop)
    (actual : available present ∧ ¬ wantsIllicit present)
    (stability : ∀ k, available k → (wantsIllicit k ↔ wantsIllicit present))
    : (available present ∧ ¬ wantsIllicit present) ∧ ¬ (∃ k, available k ∧ wantsIllicit k) := by
  exact ⟨actual,fun ⟨k,c,w⟩ => actual.2 ((stability _ c).mp w)⟩

/-- ST I. 62.8, s. c. Why the modal premise is needed. -/
theorem an_unrealized_illicit_choice_can_remain_available_if_the_premise_about_the_stability_of_the_will_is_removed
    (Kind : Type)
    (present alternative : Kind)
    (available wantsIllicit : Kind → Prop)
    (current : available present ∧ ¬ wantsIllicit present)
    (other : available alternative ∧ wantsIllicit alternative)
    : present ≠ alternative ∧ (∃ k, available k ∧ wantsIllicit k) ∧ ¬ (∀ k, available k → ¬ wantsIllicit k) := by
  exact ⟨fun e => current.2 (e ▸ other.2),⟨alternative,other⟩,fun f => f _ other.1 other.2⟩

/-- ST I. 62.8, co. The object that no act of will can set aside. -/
theorem the_will_of_the_angel_seeing_the_divine_good_cannot_select_an_act_that_departs_from_that_good_as_its_last_end
    (Person Kind : Type)
    (angel : Person)
    (blessed : Person → Prop)
    (chooses aimsAtGood attends sins : Kind → Person → Prop)
    (vision : blessed angel)
    (willing : ∀ a p, chooses a p → aimsAtGood a p)
    (identity : ∀ p a, blessed p → aimsAtGood a p → attends a p)
    (fault : ∀ a p, sins a p → chooses a p ∧ ¬ attends a p)
    : (∀ a, chooses a angel → attends a angel) ∧ ¬ (∃ a, sins a angel) := by
  have directed : ∀ p a, blessed p → chooses a p → attends a p := fun p a b c => identity _ _ b (willing _ _ c)
  have sinless := the_vision_of_goodness_excludes_sin Person Kind blessed chooses attends sins directed fault angel vision
  exact ⟨fun a c => directed _ _ vision c,fun ⟨a,s⟩ => sinless _ s⟩

/-- ST I. 62.8, ad 1 The creature under two conditions. -/
theorem defectibility_before_confirmation_and_inability_to_sin_in_the_confirmed_state_can_belong_to_one_created_angel
    (Person : Type)
    (angel : Person)
    (created originalCanSin nowCanSin free : Person → Prop)
    (creature : created angel)
    (before : originalCanSin angel)
    (union : ¬ nowCanSin angel)
    (choice : free angel)
    : (created angel ∧ free angel ∧ ¬ nowCanSin angel) ∧ ¬ (∀ p, ¬ nowCanSin p → ¬ originalCanSin p) := by
  have h := Lombard.permanent_good_choice_need_not_be_an_original_impossibility_of_sin angel originalCanSin nowCanSin free before union choice
  exact ⟨⟨creature,h.1,union⟩,h.2⟩

/-- ST I. 62.8, ad 2 Doing or omitting a particular work. -/
theorem two_opposed_choices_among_means_can_both_retain_the_same_last_end
    (Kind : Type)
    (undertake refrain : Kind)
    (canChoose holdsEnd sinful : Kind → Prop)
    (choices : canChoose undertake ∧ canChoose refrain)
    (opposition : undertake ≠ refrain)
    (fixedEnd : ∀ k, canChoose k → holdsEnd k)
    (fault : ∀ k, sinful k → ¬ holdsEnd k)
    : (undertake ≠ refrain ∧ canChoose undertake ∧ canChoose refrain) ∧ (¬ sinful undertake ∧ ¬ sinful refrain) := by
  exact ⟨⟨opposition,choices⟩,fun s => fault _ s (fixedEnd _ choices.1),fun s => fault _ s (fixedEnd _ choices.2)⟩

/-- ST I. 62.8, ad 3 An inference and a choice can both succeed in several ways. -/
theorem freedom_to_select_distinct_means_in_order_to_an_end_does_not_require_freedom_to_depart_from_the_end
    (Kind : Type)
    (first second : Kind)
    (openCourse respectsEnd faulty : Kind → Prop)
    (alternatives : openCourse first ∧ openCourse second)
    (different : first ≠ second)
    (order : ∀ k, openCourse k → respectsEnd k)
    (defect : ∀ k, faulty k → ¬ respectsEnd k)
    : (∃ a b, a ≠ b ∧ openCourse a ∧ openCourse b) ∧ ¬ (∃ k, openCourse k ∧ faulty k) := by
  exact ⟨⟨first,second,different,alternatives⟩,fun ⟨k,o,f⟩ => defect _ f (order _ o)⟩

end Aquinas.Prima
