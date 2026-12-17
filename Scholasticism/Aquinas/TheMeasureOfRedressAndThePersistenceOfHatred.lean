import Scholasticism.Aquinas.TheRedressAndThePersonHeldResponsible
import Scholasticism.Aquinas.WhyTheTwoObjectsOfAngerMustMatter
import Scholasticism.Aquinas.ConsentToInjusticeAndTheRelativeGravityOfAngerDisputed

namespace Aquinas.TheMeasureOfRedressAndThePersistenceOfHatred

/-- Same outward harm, different formal grounds. The possibility of rationally ordered redress is conditional on its actually meeting the norm. -/
theorem unqualified_ill_will_and_apparently_just_redress_can_differ_in_eligibility_for_justice
    {A E : Type} (anger hatred : A) (loss : E) (aims : A → E → Prop)
    (asHarm asJust unconditional measured eligible : A → Prop)
    (same : aims anger loss ∧ aims hatred loss) (ill : asHarm hatred) (redress : asJust anger)
    (bare : ∀ a, asHarm a → unconditional a) (qualified : ∀ a, asJust a → ¬ unconditional a)
    (justice : ∀ a, asJust a → measured a → eligible a) (limit : ∀ a, eligible a → ¬ unconditional a) :
    anger ≠ hatred ∧ (measured anger → eligible anger) ∧ ¬ eligible hatred ∧
      ¬ (∀ a b, aims a loss → aims b loss → (unconditional a ↔ unconditional b)) := by
  have formal := TheRedressAndThePersonHeldResponsible.agreement_in_the_effect_sought_leaves_the_formal_reasons_of_anger_and_hatred_distinct
    anger hatred loss aims asHarm asJust unconditional same ill redress bare qualified
  exact ⟨formal.1, justice anger redress, fun h => limit hatred h (bare hatred ill), formal.2⟩

/-- The maximum here is what the angry person regards as due. The mathematical contrast is between a limiting proportion and a desire admitting a greater object beyond each suggested stopping point. -/
theorem judged_recompense_has_a_limit_that_unqualified_pursuit_of_harm_need_not_have (due : Nat) :
    let asRedress := fun n : Nat => n ≤ due
    let asHarm := fun _ : Nat => True
    asRedress due ∧ ¬ asRedress (due + 1) ∧
    (∀ n, due < n → ¬ asRedress n) ∧ (∀ proposed, ∃ greater, proposed < greater ∧ asHarm greater) := by
  exact ⟨Nat.le_refl _, Nat.not_succ_le_self _, fun _ h => Nat.not_le_of_gt h,
    fun n => ⟨n+1, Nat.lt_succ_self _, trivial⟩⟩

/-- Proverbs describes the impetus. The comparison of the ends of hatred and anger can run in the opposite direction even where grave harm occurs. -/
theorem gravity_by_the_end_sought_and_intensity_at_the_first_impulse_can_give_opposite_rankings
    {P E : Type} (hatred envy anger : P) (loss : E) (canYield : P → E → Prop)
    (worseEnd strongerImpulse : P → P → Prop) (shared : canYield hatred loss ∧ canYield anger loss)
    (first : worseEnd hatred envy) (second : worseEnd envy anger)
    (order : ∀ x y z, worseEnd x y → worseEnd y z → worseEnd x z)
    (rush : strongerImpulse anger hatred) (asymmetry : ∀ a b, strongerImpulse a b → ¬ strongerImpulse b a) :
    (canYield hatred loss ∧ canYield anger loss) ∧ (worseEnd hatred anger ∧ strongerImpulse anger hatred) ∧
    ¬ (∀ a b, worseEnd a b → strongerImpulse a b) := by
  have objects := ConsentToInjusticeAndTheRelativeGravityOfAngerDisputed.the_same_serious_harm_is_compatible_with_different_intended_ends_and_a_distinct_ranking_by_object
    canYield worseEnd hatred envy anger loss shared first second order
  exact ⟨shared, ⟨objects.2.2, rush⟩, fun all => asymmetry anger hatred rush (all hatred anger objects.2.2)⟩

/-- Recognition of the earlier fault matters to an agent who wants the recipient to understand a response as punishment. Pain alone cannot deliver that message. -/
theorem the_recipient_can_experience_an_unwelcome_pain_without_recognizing_its_reason
    {E : Type} (unwelcome painful imposedForFault perceives recognizes : E → Prop)
    (explained unexplained : E)
    (a : unwelcome explained ∧ painful explained ∧ imposedForFault explained ∧ perceives explained ∧ recognizes explained)
    (b : unwelcome unexplained ∧ painful unexplained ∧ imposedForFault unexplained ∧ perceives unexplained ∧ ¬ recognizes unexplained) :
    (recognizes explained ∧ ¬ recognizes unexplained) ∧ explained ≠ unexplained ∧
    ¬ (∀ e, unwelcome e ∧ painful e ∧ imposedForFault e ∧ perceives e → recognizes e) := by
  have yes := a.2.2.2.2
  have no := b.2.2.2.2
  exact ⟨⟨yes, no⟩, fun eq => no (eq ▸ yes), fun all => no (all unexplained ⟨b.1, b.2.1, b.2.2.1, b.2.2.2.1⟩)⟩

/-- Injustice and imprudence may be accepted voluntarily. The absence of distress at either is consistent with its being an evil. -/
theorem voluntary_injustice_and_imprudence_break_the_inference_from_absence_of_sorrow_to_absence_of_evil
    {E : Type} (injustice imprudence : E) (bad embraced grieves : E → Prop)
    (wrong : bad injustice ∧ bad imprudence) (chosen : embraced injustice ∧ embraced imprudence)
    (inTheseCases : ∀ e, embraced e → ¬ grieves e) :
    (bad injustice ∧ ¬ grieves injustice) ∧ (bad imprudence ∧ ¬ grieves imprudence) ∧
    ¬ (∀ e, ¬ grieves e → ¬ bad e) := by
  have neither := And.intro (inTheseCases injustice chosen.1) (inTheseCases imprudence chosen.2)
  exact ⟨⟨wrong.1, neither.1⟩, ⟨wrong.2, neither.2⟩, fun all => all injustice neither.1 wrong.1⟩

/-- A momentary injury can gather three passions, yet a single settled appraisal of hostility can last longer. The counterexample keeps causal number and persistence independent. -/
theorem the_number_of_concurrent_causes_does_not_bound_the_duration_of_a_settled_hostility
    (agitationEnds dispositionEnds : Nat) (longer : agitationEnds < dispositionEnds) :
    (ThePassionsThatMeetInAnger.contributesToAnger .sorrow ∧ ThePassionsThatMeetInAnger.contributesToAnger .desire ∧
     ThePassionsThatMeetInAnger.contributesToAnger .hope) ∧
    ([MoralPassions.Passion.sorrow, .desire, .hope].length > [dispositionEnds].length) ∧
    (∃ t, ¬ t ≤ agitationEnds ∧ t ≤ dispositionEnds) := by
  have concurrence := ThePassionsThatMeetInAnger.opposed_valences_within_angers_causes_can_coexist_with_no_external_partner
  exact ⟨⟨concurrence.2.1.1, Or.inr (Or.inl rfl), concurrence.1.1⟩, by change 1 < 3; decide,
    ⟨dispositionEnds, Nat.not_le_of_gt longer, Nat.le_refl _⟩⟩

/-- Augustine's image in the Rule names the worse outcome of a quarrel allowed to grow into hatred. The earlier reading of the warning supplies a reconciled case as well. -/
theorem the_beam_in_augustines_warning_is_a_possible_outcome_of_a_quarrel :
    ∃ initial hatred : Bool → Prop, (∃ p, initial p ∧ hatred p) ∧ (∃ p, initial p ∧ ¬ hatred p) ∧
    ¬ (∀ p, initial p → hatred p) := by
  obtain ⟨initial, _, hatred, _, all, _, reconciliation, growth, _⟩ :=
    WhyTheTwoObjectsOfAngerMustMatter.the_rules_johannine_warning_about_hatred_allows_an_initial_anger_that_is_reconciled
  exact ⟨initial, hatred, ⟨false, all _, growth.1⟩, ⟨true, all _, reconciliation.2.1⟩,
    fun inevitable => reconciliation.2.1 (inevitable true (all _))⟩

/-- Cajetan's example of wishing a person to lose a particular office. A report specifying that finite loss is compatible with two grounds: redress and aversion to holding the office. -/
theorem stating_one_specific_loss_does_not_establish_that_its_ground_is_redress :
    ∃ seeksLoss asRedress rejectsOffice : Bool → Prop,
    (∀ e, seeksLoss e) ∧ (asRedress true ∧ ¬ rejectsOffice true) ∧
    (rejectsOffice false ∧ ¬ asRedress false) ∧ ¬ (∀ e, seeksLoss e → asRedress e) := by
  refine ⟨fun _ => True, fun e => e = true, fun e => e = false, ?_⟩
  decide

end Aquinas.TheMeasureOfRedressAndThePersistenceOfHatred

