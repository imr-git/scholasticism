import Scholasticism.Aquinas.TheCauseOfAnActAndTheAbsenceOfItsRule

namespace Aquinas.InternalPowersExternalInducementsAndConsent

/-- I-II.75.2, arg. 1. The objector joins the permanence of an interior principle to an unrestricted consequence from cause to effect. -/
theorem treating_a_permanent_inner_power_as_an_always_sufficient_cause_would_make_sin_continuous
    {T : Type}
    (sinful hasPower : T → Prop)
    (quiet : T)
    (faculty : ∀ t, hasPower t)
    (pause : ¬ sinful quiet) :
    ¬ (∀ t, hasPower t → sinful t) := fun all => pause (all _ (faculty quiet))

/-- I-II.75.2, ad 1. The permanent faculty and its occasional activation differ. A sensible object can attract the appetite, reason can cease attending to the rule and the will can produce the act. -/
theorem the_same_will_can_be_present_when_a_prior_movement_is_active_and_when_it_is_at_rest
    {T : Type}
    (active quiet : T)
    (hasWill movement completes : T → Prop)
    (faculty : ∀ t, hasWill t)
    (variation : movement active ∧ ¬ movement quiet)
    (choice : completes active)
    (condition : ∀ t, completes t → movement t) :
    (hasWill active ∧ completes active) ∧ (hasWill quiet ∧ ¬ completes quiet) ∧ ¬ (∀ t, hasWill t → completes t) := by
  have n := fun h => variation.2 (condition quiet h)
  exact ⟨⟨faculty _,choice⟩,⟨faculty _,n⟩,fun all => n (all _ (faculty _))⟩

/-- I-II.75.2, arg. 2. The objection assumes the identity of the inner movements and the fault. Its conclusion about all inner movements depends on that identification. -/
theorem a_movement_identical_with_the_fault_would_be_excluded_as_its_own_cause
    {A : Type}
    (fault : A)
    (inner : A → Prop)
    (causes : A → A → Prop)
    (identityPremise : ∀ a, inner a → a = fault)
    (irreflexive : ∀ a, ¬ causes a a) :
    ∀ a, inner a → ¬ causes a fault := by
  intro a h
  rw [identityPremise a h]
  exact irreflexive fault

/-- I-II.75.2, ad 2. Aquinas places some interior movements before and others after the sin which consists principally in the act of will. This answers the claim of self-causation. -/
theorem an_interior_antecedent_and_an_interior_consequence_are_each_distinct_from_the_voluntary_choice_between_them
    {A : Type}
    (attraction choice aftereffect : A)
    (inner : A → Prop)
    (earlier : A → A → Prop)
    (allInside : inner attraction ∧ inner choice ∧ inner aftereffect)
    (sequence : earlier attraction choice ∧ earlier choice aftereffect)
    (order : ∀ a, ¬ earlier a a) :
    (inner attraction ∧ attraction ≠ choice) ∧ (inner aftereffect ∧ aftereffect ≠ choice) ∧ ¬ (∀ a, inner a → a = choice) := by
  have n : attraction ≠ choice := fun eq => order choice (eq ▸ sequence.1)
  have m : aftereffect ≠ choice := fun eq => order choice (eq ▸ sequence.2)
  exact ⟨⟨allInside.1,n⟩,⟨allInside.2.2,m⟩,fun all => n (all _ allInside.1)⟩

/-- I-II.75.2, arg. 3. The objection divides the eligible inward principles into natural impulses and disordered voluntary movements. The latter already presuppose a sin. -/
theorem excluding_what_is_natural_and_what_is_already_disordered_exhausts_first_inner_causes_only_on_the_objectors_division
    {A : Type}
    (natural priorFault firstCause : A → Prop)
    (division : ∀ a, firstCause a → natural a ∨ priorFault a)
    (againstNature : ∀ a, natural a → ¬ firstCause a)
    (initial : ∀ a, priorFault a → ¬ firstCause a) :
    ¬ (∃ a, firstCause a) := by
  rintro ⟨a,h⟩
  exact (division _ h).elim (fun x => againstNature _ x h) (fun x => initial _ x h)

/-- I-II.75.2, ad 3. The capacity and appetite can be natural. The moral defect lies in the particular choice falling short of the natural rational rule. -/
theorem a_natural_appetite_for_food_can_be_common_to_a_measured_act_and_a_choice_that_fails_to_observe_its_due_rule
    {A : Type}
    (moderate immoderate : A)
    (hunger followsRule disorder : A → Prop)
    (appetite : hunger moderate ∧ hunger immoderate)
    (difference : followsRule moderate ∧ ¬ followsRule immoderate)
    (rule : ∀ a, disorder a ↔ ¬ followsRule a) :
    (hunger moderate ∧ ¬ disorder moderate) ∧ (hunger immoderate ∧ disorder immoderate) ∧ ¬ (∀ a, hunger a → disorder a) := by
  have n : ¬ disorder moderate := fun h => (rule _).mp h difference.1
  exact ⟨⟨appetite.1,n⟩,⟨appetite.2,(rule _).mpr difference.2⟩,fun all => n (all _ appetite.1)⟩

/-- I-II.75.2, s. c.. The citation supplies the will as cause. The middle premise is its interiority. This inference neither identifies every interior cause with will nor asserts that the will is always acting. -/
theorem augustines_attribution_of_causality_to_the_will_supplies_an_interior_cause
    {P A : Type}
    (will : P)
    (fault : A)
    (inner : P → Prop)
    (causes : P → A → Prop)
    (augustine : causes will fault)
    (interior : inner will) :
    ∃ p, inner p ∧ causes p fault := ⟨will,interior,augustine⟩

/-- I-II.75.2, co.. Aquinas gives the sensible appetite a remote role, reason the office of attending to the rule, and will the completion of an act. A still resisted attraction tests the distinction. -/
theorem an_imagined_good_can_attract_in_two_cases_while_only_the_choice_completed_without_its_rule_is_a_fault
    {A : Type}
    (chosen resisted : A)
    (good lacksRule elects attracts fault : A → Prop)
    (appearance : good chosen ∧ good resisted)
    (withoutRule : lacksRule chosen)
    (completed : elects chosen)
    (motive : ∀ a, good a → attracts a)
    (result : ∀ a, attracts a → lacksRule a → elects a → fault a)
    (refusal : ¬ elects resisted)
    (voluntary : ∀ a, fault a → elects a) :
    (attracts chosen ∧ fault chosen) ∧ (attracts resisted ∧ ¬ fault resisted) ∧ ¬ (∀ a, attracts a → fault a) := by
  have f := Aquinas.MoralSinCauses.an_apparent_good_needs_voluntary_completion good lacksRule elects attracts fault chosen appearance.1 withoutRule completed motive result
  have n : ¬ fault resisted := fun h => refusal (voluntary _ h)
  exact ⟨⟨motive _ appearance.1,f⟩,⟨motive _ appearance.2,n⟩,fun all => n (all _ (motive _ appearance.2))⟩

/-- I-II.75.3, arg. 1. The objection adds a premise extending the interiority of voluntary agency to every cause of its exercise. -/
theorem the_interiority_of_a_voluntary_act_excludes_external_input_only_if_every_cause_of_that_act_must_be_intrinsic
    {C A : Type}
    (deed : A)
    (voluntary : A → Prop)
    (inner : C → Prop)
    (contributes : C → A → Prop)
    (willed : voluntary deed)
    (exclusive : ∀ c a, voluntary a → contributes c a → inner c) :
    ¬ (∃ c, ¬ inner c ∧ contributes c deed) := fun ⟨c,n,h⟩ => n (exclusive c deed willed h)

/-- I-II.75.3, arg. 2. The objector takes its example of an interior developmental principle to show a defect has only internal causes, then transfers exhaustiveness from nature to will. -/
theorem an_interior_explanation_in_nature_excludes_exterior_influence_in_morals_only_under_an_exclusive_analogy
    {C : Type}
    (natureCause moralCause internal : C → Prop)
    (analogy : ∀ c, moralCause c → natureCause c)
    (exampleOfNature : ∀ c, natureCause c → internal c) :
    ∀ c, moralCause c → internal c := fun c h => exampleOfNature c (analogy c h)

/-- I-II.75.3, ad 2. Aquinas makes the interior cause an intermediary. This makes the two descriptions compatible. -/
theorem an_external_inducement_can_act_through_an_internal_principle_without_replacing_that_principle
    {C A : Type}
    (external internal : C)
    (act : A)
    (moves : C → C → Prop)
    (completes influences : C → A → Prop)
    (approach : moves external internal)
    (willing : completes internal act)
    (mediation : ∀ x y a, moves x y → completes y a → influences x a)
    (distinct : external ≠ internal) :
    (influences external act ∧ completes internal act) ∧ external ≠ internal := ⟨⟨mediation _ _ _ approach willing,willing⟩,distinct⟩

/-- I-II.75.3, arg. 3. The objection compares more external inducements with less culpability, then concludes they do not cause the offense. It treats imputability as the measure of this cause’s effect. -/
theorem the_objection_about_increased_external_pressure_requires_causal_strength_and_personal_imputability_to_increase_together
    {A : Type}
    (more less : A)
    (externalCause : Prop)
    (liability : A → Nat)
    (comparison : liability more < liability less)
    (transfer : externalCause → liability less ≤ liability more) :
    ¬ externalCause := fun h => Nat.not_le_of_gt comparison (transfer h)

/-- I-II.75.3, ad 3. The reply distinguishes a count of acts or persons moved from the culpability of an action. The two comparisons concern different magnitudes. -/
theorem a_higher_frequency_of_actions_under_greater_pressure_can_accompany_lower_imputability_for_a_particular_agent
    {A : Type}
    (greater lesser : A)
    (acts blame : A → Nat)
    (frequency : acts lesser < acts greater)
    (imputation : blame greater < blame lesser) :
    (acts lesser < acts greater ∧ blame greater < blame lesser) ∧ ¬ (∀ x y, acts x < acts y → blame x ≤ blame y) := ⟨⟨frequency,imputation⟩,fun all => Nat.not_le_of_gt imputation (all _ _ frequency)⟩

/-- I-II.75.3, s. c.. Numbers 31:16 attributes a role to persons other than those who transgressed at Peor. The existential inference concerns inducement and leaves their ability to resist open. -/
theorem the_attribution_to_an_outside_party_in_numbers_supplies_an_external_inducement_to_israels_breach_at_peor
    {P A : Type}
    (outside israel : P)
    (breach : A)
    (influences performs : P → A → Prop)
    (attribution : influences outside breach ∧ performs israel breach)
    (distinct : outside ≠ israel) :
    ∃ p, p ≠ israel ∧ influences p breach ∧ performs israel breach := ⟨outside,distinct,attribution⟩

/-- I-II.75.3, co.. The external person can move practical reason through persuasion, and perceived things can stir appetite. Neither route by itself supplies the will’s consent in every case. -/
theorem refusal_under_persuasion_and_consent_under_persuasion_distinguish_inducing_a_choice_from_completing_it
    {A : Type}
    (refused accepted : A)
    (suggested consent fault : A → Prop)
    (twoSuggestions : suggested refused ∧ suggested accepted)
    (refusal : ¬ consent refused)
    (voluntary : ∀ a, fault a → consent a)
    (acceptance : consent accepted ∧ fault accepted) :
    (¬ (∀ a, suggested a → fault a) ∧ ¬ fault refused) ∧ (suggested accepted ∧ consent accepted ∧ fault accepted) := by
  have n := Aquinas.MoralSinCauses.external_suggestion_is_insufficient_without_consent suggested consent fault refused twoSuggestions.1 refusal voluntary
  exact ⟨⟨n,fun h => refusal (voluntary _ h)⟩,twoSuggestions.2,acceptance⟩

/-- I-II.75.3, ad 1. The reply uses the insufficiency of the suggestion to preserve open alternatives. The two cases model what giving and refusing consent would produce. -/
theorem contrary_responses_to_a_suggestion_preserve_the_distinction_between_external_inducement_and_what_remains_in_our_power
    {A : Type}
    (accepting declining : A)
    (suggestion consents fault : A → Prop)
    (alternatives : suggestion accepting ∧ suggestion declining)
    (accepts : consents accepting ∧ fault accepting)
    (refuses : ¬ consents declining)
    (voluntary : ∀ a, fault a → consents a) :
    (∃ a, suggestion a ∧ fault a) ∧ (∃ a, suggestion a ∧ ¬ fault a) := ⟨⟨accepting,alternatives.1,accepts.2⟩,⟨declining,alternatives.2,fun h => refuses (voluntary _ h)⟩⟩

end Aquinas.InternalPowersExternalInducementsAndConsent
