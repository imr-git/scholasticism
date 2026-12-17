import Scholasticism.Aquinas.TheExteriorDeedAsObjectAsEffectAndAsFruit
import Scholasticism.Aquinas.DesireAttentionAndIgnorance
import Scholasticism.Aquinas.TheCircumstanceThatSuppliesANewMoralObject

namespace Aquinas.AdditionSubtractionAndDeliberateChoice

/-- I-II.88.6, arg. 1. The objection moves from the same distance in either direction to reversibility. -/
theorem symmetric_separation_between_two_grades_gives_a_reverse_transition_only_if_transitions_are_also_symmetric
    {K : Type}
    (lesser greater : K)
    (distance : K → K → Nat)
    (develops : K → K → Prop)
    (symmetry : distance lesser greater = distance greater lesser)
    (growth : develops lesser greater)
    (bridge : ∀ a b, develops a b → distance a b = distance b a → develops b a) :
    develops greater lesser := bridge _ _ growth symmetry

/-- I-II.88.6, ad 1. Aquinas gives growth to maturity as a counterexample to the objector’s general rule. Use numerical ages with an explicit before relation. -/
theorem the_equal_distance_between_child_and_adult_does_not_reverse_the_order_of_development
    (childAge adultAge : Nat)
    (development : childAge < adultAge) :
    childAge < adultAge ∧ ¬ adultAge < childAge := ⟨development,Nat.not_lt_of_ge (Nat.le_of_lt development)⟩

/-- I-II.88.6, arg. 2. The objector imagines one prepared to forgo the act for love of God if its opposition were recognized. This supplies a counterfactual response conditional on recognition. -/
theorem a_willingness_to_abstain_if_informed_does_not_itself_settle_the_kind_of_ignorance_in_the_present_choice
    {P : Type}
    (agent : P)
    (wouldAbstain recognizes abstainsNow : P → Prop)
    (counterfactual : wouldAbstain agent)
    (condition : ∀ p, wouldAbstain p → recognizes p → abstainsNow p)
    (unaware : ¬ recognizes agent) :
    (recognizes agent → abstainsNow agent) ∧ ¬ recognizes agent := ⟨condition _ counterfactual,unaware⟩

/-- I-II.88.6, ad 2. Aquinas contrasts a case of wholly excusing incapacity with failure to learn an obligation within one’s power. Apply the earlier account of an imputable omission. -/
theorem the_possibility_and_duty_of_learning_distinguish_the_negligent_case_from_an_ignorance_that_completely_excuses
    {P : Type}
    (negligent incapable : P)
    (due possible learns attributable fullExcuse : P → Prop)
    (office : due negligent)
    (able : possible negligent)
    (omission : ¬ learns negligent)
    (rule : ∀ p, due p → possible p → ¬ learns p → attributable p)
    (limit : ∀ p, attributable p → ¬ fullExcuse p)
    (incapacity : fullExcuse incapable) :
    (attributable negligent ∧ ¬ fullExcuse negligent) ∧ (fullExcuse incapable ∧ incapable ≠ negligent) := by
  have n := Aquinas.DesireAttentionAndIgnorance.ignorance_of_a_binding_norm_can_be_voluntary_through_failure_to_learn negligent due possible learns attributable fullExcuse office able omission rule limit
  exact ⟨n,incapacity,fun eq => n.2 (eq ▸ incapacity)⟩

/-- I-II.88.6, arg. 3. The proposed analogy depends on what is included in the description of the deed. A common outward description can cover two morally different examples. -/
theorem the_objection_assigns_two_moral_descriptions_to_one_material_kind_of_outward_event
    {A K : Type}
    (judicial wrongful : A)
    (material : A → K)
    (just : A → Prop)
    (external : material judicial = material wrongful)
    (assessments : just judicial ∧ ¬ just wrongful) :
    (material judicial = material wrongful ∧ judicial ≠ wrongful) ∧ ¬ (∀ a b, material a = material b → (just a ↔ just b)) := ⟨⟨external,fun eq => assessments.2 (eq ▸ assessments.1)⟩,fun h => assessments.2 ((h _ _ external).mp assessments.1)⟩

/-- I-II.88.6, ad 3. The two Augustinian texts do different work. Against Lying supplies the end and means distinction. Evodius and Augustine distinguish a physical description from the name of a moral offense. -/
theorem a_good_end_cannot_make_intrinsically_wrong_means_right_and_a_shared_outward_description_does_not_settle_the_specific_wrong
    {A : Type}
    (theft judicial : A)
    (worthy permitted right wrongByObject sameOutward : A → Prop)
    (alms : worthy theft)
    (wrong : ¬ permitted theft)
    (norm : ∀ a, right a → permitted a ∧ worthy a)
    (description : sameOutward judicial)
    (formal : ¬ wrongByObject judicial) :
    (worthy theft ∧ ¬ right theft) ∧ (sameOutward judicial ∧ ¬ wrongByObject judicial) ∧ ¬ (∀ a, worthy a → right a) := by
  have n := Aquinas.TheExteriorDeedAsObjectAsEffectAndAsFruit.augustines_case_of_theft_for_alms_preserves_the_difference_between_a_good_end_and_permissible_means theft worthy permitted right alms wrong norm
  exact ⟨⟨alms,n.2⟩,⟨description,formal⟩,n.1.2⟩

/-- I-II.88.6, s. c.. The counterargument keeps the debt fixed while comparing the two definitions. -/
theorem one_and_the_same_debt_cannot_be_classified_as_both_eternal_and_temporal_in_the_same_respect
    {D : Type}
    (d : D)
    (temporal enduring lightDebt : D → Prop)
    (unchanged : enduring d)
    (exclusive : ∀ x, enduring x → ¬ temporal x)
    (light : ∀ x, lightDebt x → temporal x) :
    ¬ lightDebt d := fun h => exclusive _ unchanged (light _ h)

/-- I-II.88.6, co.. Adding a lesser end to a deliberate choice does not take away its existing disorder. Absence of deliberation in a sudden movement is a different operation. -/
theorem adding_a_lesser_wrong_keeps_an_existing_grave_object_while_lack_of_deliberation_can_limit_imputation_of_a_different_instance
    {A : Type}
    (deliberateCase suddenCase : A)
    (graveKind deliberate fullyMortal lesserAdded originalDisorder : A → Prop)
    (first : originalDisorder deliberateCase ∧ lesserAdded deliberateCase)
    (added : ∀ a, originalDisorder a → lesserAdded a → graveKind a)
    (second : graveKind suddenCase)
    (sudden : ¬ deliberate suddenCase)
    (act : ∀ a, fullyMortal a → deliberate a) :
    (graveKind deliberateCase ∧ originalDisorder deliberateCase) ∧ (graveKind suddenCase ∧ ¬ fullyMortal suddenCase) ∧ ¬ (∀ a, graveKind a → fullyMortal a) := by
  have n := Aquinas.MoralVenialMortal.lack_of_deliberation_prevents_full_mortal_imputation graveKind deliberate fullyMortal suddenCase second sudden act
  exact ⟨⟨added _ first.1 first.2,first.1⟩,n,fun h => n.2 (h _ n.1)⟩

end Aquinas.AdditionSubtractionAndDeliberateChoice
