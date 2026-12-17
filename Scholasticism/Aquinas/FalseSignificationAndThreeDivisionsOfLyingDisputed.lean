import Scholasticism.Aquinas.TrustTestimonyAndModestDisclosureDisputed
import Scholasticism.Aquinas.LyingAndSignification

namespace Aquinas.FalseSignificationAndThreeDivisionsOfLyingDisputed

/-- II-II.110.1, arg. 1. The counterexample Augustine supplies attacks an opposition to factual truth taken without qualification. The proof obtains the appropriate witness from the article’s distinction between material and formal falsehood. -/
theorem a_statement_can_be_factually_true_even_when_its_deliberate_assertion_conflicts_with_belief :
    ∃ a, Aquinas.LyingAndSignification.formallyFalse a ∧ ¬ Aquinas.LyingAndSignification.materiallyFalse a :=
  Aquinas.LyingAndSignification.material_and_formal_falsehood_can_each_occur_without_the_other.2

/-- II-II.110.1, arg. 2. The objection cites Aristotle for expression in life as well as speech. A deed expressing something without an utterance exposes the gap in a strictly vocal definition. -/
theorem a_nonverbal_sign_falls_outside_the_objectors_definition_limited_to_vocal_signs
    {A : Type}
    (significant vocal : A → Prop)
    (deed : A)
    (expressive : significant deed)
    (silent : ¬ vocal deed) :
    ¬ (∀ a, significant a → vocal a) := fun h => silent (h deed expressive)

/-- II-II.110.1, arg. 3. The objection treats the desire for a deceptive effect as decisive for classification. Its inference also presupposes that an offense against benevolence or justice cannot have another direct opposition. -/
theorem placing_the_desire_to_deceive_under_injustice_does_not_settle_the_genus_of_the_sign_itself
    {A : Type}
    (seeksDeception opposedToJustice opposedToTruth : A → Prop)
    (act : A)
    (intention : seeksDeception act)
    (justice : ∀ a, seeksDeception a → opposedToJustice a)
    (exclusive : ∀ a, opposedToJustice a → ¬ opposedToTruth a) :
    ¬ opposedToTruth act := exclusive act (justice act intention)

/-- II-II.110.1, s. c.. The contrary cites Augustine’s uncontroversial case. When an assertion conflicts with what its speaker believes and is ordered to deception, the speaker already meets the formal criterion. Aquinas later distinguishes this sufficient conjunction from a necessary condition. -/
theorem augustines_case_unites_a_false_content_a_contrary_belief_and_an_intention_to_deceive
    {A : Type}
    (contraryToBelief intendsDeception classifiedAsLie : A → Prop)
    (assertion : A)
    (contrary : contraryToBelief assertion)
    (aim : intendsDeception assertion)
    (formalCriterion : ∀ a, contraryToBelief a → classifiedAsLie a) :
    classifiedAsLie assertion ∧ intendsDeception assertion := ⟨formalCriterion assertion contrary, aim⟩

/-- II-II.110.1, ad 1. Aquinas compares the two crossed cases. The checked result rules out both proposed universal implications between being in factual error and deliberately speaking against one’s mind. -/
theorem the_honest_error_and_the_accidentally_true_lie_defeat_both_substitutions_of_fact_for_form :
    ¬ (∀ a, Aquinas.LyingAndSignification.materiallyFalse a → Aquinas.LyingAndSignification.formallyFalse a) ∧
    ¬ (∀ b, Aquinas.LyingAndSignification.formallyFalse b → Aquinas.LyingAndSignification.materiallyFalse b) := by
  obtain ⟨⟨a, material, honest⟩, ⟨b, formal, accurate⟩⟩ :=
    Aquinas.LyingAndSignification.material_and_formal_falsehood_can_each_occur_without_the_other
  exact ⟨fun h => honest (h a material), fun h => accurate (h b formal)⟩

/-- II-II.110.1, ad 2. Augustine gives the voice priority among signs. Aquinas interprets voice in the definition as standing for signs more generally. Deliberate expression against one’s mind therefore falls under the same criterion across media. -/
theorem the_signification_criterion_applies_to_deliberate_nonverbal_expression
    {S M : Type}
    (medium : S → M)
    (vocal : M)
    (deliberate contraryToBelief lie : S → Prop)
    (gesture : S)
    (nonverbal : medium gesture ≠ vocal)
    (intendedSign : deliberate gesture)
    (mismatch : contraryToBelief gesture)
    (criterion : ∀ s, deliberate s → contraryToBelief s → lie s) :
    ∃ s, lie s ∧ medium s ≠ vocal := ⟨gesture,criterion gesture intendedSign mismatch,nonverbal⟩

/-- II-II.110.1, ad 3. The reply distinguishes intending the further effect from the specification of the act. A case with formal falsehood and without the further intention refutes its proposed necessity. -/
theorem an_effect_can_be_absent_even_when_the_formal_ground_of_the_act_is_present
    {A : Type}
    (contraryToBelief lie furtherAim : A → Prop)
    (act : A)
    (form : contraryToBelief act)
    (noFurtherAim : ¬ furtherAim act)
    (specification : ∀ a, contraryToBelief a → lie a) :
    ¬ (∀ a, lie a → furtherAim a) := fun h => noFurtherAim (h act (specification act form))

/-- II-II.110.2, arg. 1. The objector invokes the Metaphysics on divisions by what belongs per se. One act can have consequences distinct from the intended end, so a classification by consequences would require a separate restriction. -/
theorem indefinitely_many_unintended_effects_do_not_supply_a_division_by_intended_end
    {A E : Type}
    (purpose : A → E)
    (follows : A → E → Prop)
    (act : A)
    (effect : E)
    (consequence : follows act effect)
    (unintended : effect ≠ purpose act) :
    ¬ (∀ a e, follows a e → e = purpose a) := fun h => unintended (h act effect consequence)

inductive AugustinianCase where
  | religiousTeaching | harmAlone | mixedHarmAndBenefit | delightInLying
  | pleasing | property | life | integrity
  deriving DecidableEq

inductive EffectOnGuilt where
  | aggravates | unmodified | lessensThroughPleasure | lessensThroughBenefit
  deriving DecidableEq

def effectOnGuilt : AugustinianCase → EffectOnGuilt
  | .religiousTeaching | .harmAlone | .mixedHarmAndBenefit => .aggravates
  | .delightInLying => .unmodified
  | .pleasing => .lessensThroughPleasure
  | .property | .life | .integrity => .lessensThroughBenefit

/-- II-II.110.2, arg. 2. The objector cites Augustine’s eightfold division. In Aquinas’s reconciliation the fourth case has the unmodified gravity of lying. The final three have different beneficial ends and share their mitigating character. -/
theorem augustines_eight_cases_include_a_fourth_case_with_the_baseline_gravity_and_distinct_helpful_ends (c : AugustinianCase) :
    (effectOnGuilt c = .unmodified ↔ c = .delightInLying) ∧
    (effectOnGuilt c = .lessensThroughBenefit ↔ c = .property ∨ c = .life ∨ c = .integrity) := by
  cases c <;> decide

/-- II-II.110.2, arg. 3. The objection cites Aristotle’s excess and defect. Two assertions can differ in direction while sharing a purpose, so equality of purpose does not settle the Aristotelian division. -/
theorem excess_or_defect_in_what_is_asserted_and_the_purpose_of_asserting_are_different_coordinates
    {A D E : Type}
    (direction : A → D)
    (purpose : A → E)
    (first second : A)
    (oppositeDirections : direction first ≠ direction second)
    (sameEnd : purpose first = purpose second) :
    ¬ (∀ a b, purpose a = purpose b → direction a = direction b) := fun h => oppositeDirections (h first second sameEnd)

/-- II-II.110.2, s. c.. The Gloss on the Psalm distinguishes injury, pleasure and assistance by the end. Aquinas groups the first three of Augustine’s eight cases under aggravation and distinguishes the fifth as intending pleasure. -/
theorem the_gloss_classification_by_aggravating_and_mitigating_ends_groups_the_first_three_cases_together (c : AugustinianCase) :
    (effectOnGuilt c = .aggravates ↔ c = .religiousTeaching ∨ c = .harmAlone ∨ c = .mixedHarmAndBenefit) ∧
    (effectOnGuilt c = .lessensThroughPleasure ↔ c = .pleasing) := by
  cases c <;> decide

end Aquinas.FalseSignificationAndThreeDivisionsOfLyingDisputed
