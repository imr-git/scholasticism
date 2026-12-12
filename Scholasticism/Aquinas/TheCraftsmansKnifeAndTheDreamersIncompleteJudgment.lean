import Scholasticism.Aquinas.ThinkingWithAPhantasmAndThinkingAboutAnIncorporealObject

namespace Aquinas.Prima

/-- ST I. 84.8, arg. 1 The proposed rule from higher to lower. -/
theorem ranking_an_intellectual_power_above_sense_is_compatible_with_a_judgment_that_requires_a_sensible_standard
    (Faculty : Type)
    (intellect sense : Faculty)
    (rank : Faculty → Nat)
    (needs : Faculty → Faculty → Prop)
    (higher : rank sense < rank intellect)
    (ordinary : needs intellect sense)
    : intellect ≠ sense ∧ ¬ (∀ x y, rank y < rank x → ¬ needs x y) := by
  refine ⟨?_,fun all => all _ _ higher ordinary⟩
  intro e
  rw [e] at higher
  omega

/-- ST I. 84.8, arg. 2 A syllogism during sleep. -/
theorem a_valid_inference_in_a_dream_is_compatible_with_a_false_premise_about_the_subject_then_presented
    (Person : Type)
    (friend : Person)
    (present visits appearsPresent : Person → Prop)
    (major : ∀ x, present x → visits x)
    (dreamCase : appearsPresent friend ∧ ¬ present friend)
    (absent : ¬ visits friend)
    : (present friend → visits friend) ∧ ¬ (∀ x, appearsPresent x → present x) ∧ ¬ (∀ x, appearsPresent x → visits x) := by
  exact ⟨major _,fun all => dreamCase.2 (all _ dreamCase.1),fun all => absent (all _ dreamCase.1)⟩

/-- ST I. 84.8, s. c. Augustine on apparent consent. -/
theorem a_bodily_effect_of_a_dream_can_survive_the_absence_of_the_deliberate_consent_required_for_imputation
    (Event : Type)
    (dream awake : Event)
    (bodily agrees imputable : Event → Prop)
    (events : bodily dream ∧ bodily awake)
    (freedom : ¬ agrees dream ∧ agrees awake)
    (culpable : imputable awake)
    (necessary : ∀ e, imputable e → agrees e)
    : (bodily dream ∧ ¬ imputable dream) ∧ (bodily awake ∧ imputable awake) ∧ ¬ (∀ e, bodily e → imputable e) := by
  have n := fun h => freedom.1 (necessary _ h)
  exact ⟨⟨events.1,n⟩,⟨events.2,culpable⟩,fun all => n (all _ events.1)⟩

/-- ST I. 84.8, co. The criterion of the work. -/
theorem the_craftsmans_knowledge_of_a_design_is_incomplete_as_a_judgment_of_the_work_if_the_particular_knife_is_unknown
    (Inquiry : Type)
    (smith : Inquiry)
    (design knowsWork complete : Inquiry → Prop)
    (craft : design smith)
    (unfinished : ¬ knowsWork smith)
    (endRule : ∀ i, complete i → knowsWork i)
    : (design smith ∧ ¬ complete smith) ∧ ¬ (∀ i, design i → complete i) := by
  have n := fun h => unfinished (endRule _ h)
  exact ⟨⟨craft,n⟩,fun all => n (all _ craft)⟩

/-- ST I. 84.8, co. The natural philosopher’s standard. -/
theorem the_aim_of_explaining_a_sensible_effect_makes_comparison_with_it_necessary_for_a_complete_natural_judgment
    (Mind : Type)
    (sleeper : Mind)
    (full compares sensory : Mind → Prop)
    (standard : ∀ x, full x → compares x)
    (access : ∀ x, compares x → sensory x)
    (bound : ¬ sensory sleeper)
    : ¬ full sleeper ∧ ¬ (∃ x, full x ∧ ¬ sensory x) := by
  have h := suspension_of_sense_limits_complete_judgment Mind sleeper full compares sensory standard access bound
  refine ⟨h,?_⟩
  rintro ⟨x,f,n⟩
  exact n (access _ (standard _ f))

/-- ST I. 84.8, ad 1 Receiving what the lower faculty presents. -/
theorem the_order_of_dignity_can_run_opposite_to_the_order_of_presentation_to_a_judge
    (Faculty : Type)
    (sense intellect : Faculty)
    (rank : Faculty → Nat)
    (presents : Faculty → Faculty → Prop)
    (canJudge hasAccess : Faculty → Prop)
    (order : rank sense < rank intellect)
    (office : presents sense intellect)
    (dependence : ∀ x y, presents x y → canJudge y → hasAccess x)
    (bound : ¬ hasAccess sense)
    : (rank sense < rank intellect ∧ ¬ canJudge intellect) ∧ ¬ (∀ x y, rank x < rank y → canJudge y) := by
  have n := fun h => bound (dependence _ _ office h)
  exact ⟨⟨order,n⟩,fun all => n (all _ _ order)⟩

/-- ST I. 84.8, ad 2 Four degrees of sensory suspension. -/
theorem the_four_stages_of_the_sleep_account_differ_in_imagery_order_and_partial_discrimination
    (Stage : Type)
    (deep confused ordered lucid : Stage)
    (imagery coherent distinguishes errs : Stage → Prop)
    (firstCase : ¬ imagery deep)
    (secondCase : imagery confused ∧ ¬ coherent confused)
    (thirdCase : coherent ordered ∧ ¬ distinguishes ordered)
    (lastCase : distinguishes lucid ∧ errs lucid)
    (organization : ∀ t, coherent t → imagery t)
    (reflection : ∀ t, distinguishes t → coherent t)
    : (deep ≠ confused ∧ confused ≠ ordered ∧ ordered ≠ lucid) ∧ (imagery lucid ∧ errs lucid) ∧ ¬ (∀ t, distinguishes t → ¬ errs t) := by
  exact ⟨⟨fun e => firstCase (e.symm ▸ secondCase.1),fun e => secondCase.2 (e.symm ▸ thirdCase.1),fun e => thirdCase.2 (e.symm ▸ lastCase.1)⟩,⟨organization _ (reflection _ lastCase.1),lastCase.2⟩,fun all => all _ lastCase.1 lastCase.2⟩

/-- ST I. 84.8, ad 2 Augustine and the dreamed friend. -/
theorem recognizing_one_dream_image_while_addressing_another_as_real_gives_a_counterexample_to_complete_dream_discrimination
    (Appearance : Type)
    (body friend : Appearance)
    (dreamed recognizedAsImage : Appearance → Prop)
    (contents : dreamed body ∧ dreamed friend)
    (awareness : recognizedAsImage body ∧ ¬ recognizedAsImage friend)
    : (∃ x, dreamed x ∧ recognizedAsImage x) ∧ ¬ (∀ x, dreamed x → recognizedAsImage x) ∧ body ≠ friend := by
  exact ⟨⟨body,contents.1,awareness.1⟩,fun all => awareness.2 (all _ contents.2),fun e => awareness.2 (e ▸ awareness.1)⟩

end Aquinas.Prima
