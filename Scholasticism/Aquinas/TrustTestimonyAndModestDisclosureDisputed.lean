import Scholasticism.Aquinas.TruthAsAMeasureAndTruthfulnessAsAVirtueDisputed

namespace Aquinas.TrustTestimonyAndModestDisclosureDisputed

/-- II-II.109.3, arg. 1. The objector proceeds from justice rendering what is due to another. Aquinas questions whether the absence of strict legal obligation suffices to exclude every debt. -/
theorem the_debt_objection_requires_excluding_every_kind_of_debt_from_truthful_disclosure
    {A : Type}
    (associated due : A → Prop)
    (truthfulAct : A)
    (justiceCondition : ∀ a, associated a → due a)
    (allegedAbsence : ¬ due truthfulAct) :
    ¬ associated truthfulAct := fun h => allegedAbsence (justiceCondition truthfulAct h)

/-- II-II.109.3, arg. 2. The objection locates truth in intellect and justice in will. Its conclusion requires that the role of one power exclude the role of the other in the relevant act. -/
theorem the_objection_from_the_intellect_assumes_an_exclusive_locus_for_the_act_it_classifies
    {A : Type}
    (intellectual willed partOfJustice : A → Prop)
    (manifestation : A)
    (judgment : intellectual manifestation)
    (exclusivity : ∀ a, intellectual a → ¬ willed a)
    (justice : ∀ a, partOfJustice a → willed a) :
    ¬ partOfJustice manifestation := fun h => exclusivity manifestation judgment (justice manifestation h)

/-- II-II.109.3, arg. 3. The objector takes truth of life, of justice and of teaching as an exhaustive division and excludes each on a different ground. The reply distinguishes further senses of the latter two. -/
theorem jeromes_three_descriptions_exclude_truthfulness_from_justice_only_given_an_exhaustive_division
    {A : Type}
    (truthOfLife truthOfJustice truthOfTeaching attached : A → Prop)
    (truthfulness : A)
    (division : truthOfLife truthfulness ∨ truthOfJustice truthfulness ∨ truthOfTeaching truthfulness)
    (lifeCase : truthOfLife truthfulness → ¬ attached truthfulness)
    (justiceCase : truthOfJustice truthfulness → ¬ attached truthfulness)
    (teachingCase : truthOfTeaching truthfulness → ¬ attached truthfulness) :
    ¬ attached truthfulness := division.elim lifeCase (fun h => h.elim justiceCase teachingCase)

/-- II-II.109.3, s. c.. The contrary cites Cicero’s enumeration. The passage establishes the attribution. The account of another person, equality and the kind of debt is given in the answer. -/
theorem ciceros_enumeration_supports_the_inclusion_of_truthfulness_among_virtues_attached_to_justice
    {V : Type}
    (listed attachedInCicero : V → Prop)
    (truthfulness : V)
    (entry : listed truthfulness)
    (classification : ∀ v, listed v → attachedInCicero v) :
    attachedInCicero truthfulness := classification truthfulness entry

/-- II-II.109.3, ad 1. Aquinas argues that common life requires trust and that trust requires credible manifestation of the truth. What is necessary to common life is owed in the appropriate moral sense. The article’s earlier distinction then allows an instance lacking a strict legal debt. -/
theorem dependence_of_common_life_on_mutual_trust_gives_an_argument_for_a_debt_of_honesty
    {A : Type}
    (sustainsTrust necessaryToCommonLife morallyDue legallyDue towardAnother : A → Prop)
    (speech : A)
    (trust : sustainsTrust speech)
    (socialDependence : ∀ a, sustainsTrust a → necessaryToCommonLife a)
    (naturalDebt : ∀ a, necessaryToCommonLife a → morallyDue a)
    (recipient : towardAnother speech)
    (ordinary : ¬ legallyDue speech) :
    ∃ a, towardAnother a ∧ morallyDue a ∧ ¬ legallyDue a := Aquinas.TruthAndManifestation.a_debt_of_truth_can_be_moral_without_being_a_strict_legal_debt towardAnother morallyDue legallyDue speech recipient (naturalDebt speech (socialDependence speech trust)) ordinary

/-- II-II.109.3, ad 2. The distinction concerns knowing and producing an outward sign. Knowing a truth belongs to intellect. The will can command the utterance by which one expresses it. -/
theorem intellectual_knowledge_and_willed_expression_can_concur_in_a_single_manifestation
    {A : Type}
    (known expressedByCommand actOfWill : A → Prop)
    (speech : A)
    (intellectual : known speech)
    (outward : expressedByCommand speech)
    (voluntary : ∀ a, expressedByCommand a → actOfWill a) :
    ∃ a, known a ∧ actOfWill a := ⟨speech,intellectual,voluntary speech outward⟩

/-- II-II.109.3, ad 3. Aquinas distinguishes a judge’s observance of law, a witness’s obligation to another, and a teacher’s disclosure of what the teacher knows. The model isolates the last two under their stated principal ends. -/
theorem teaching_as_manifesting_ones_knowledge_and_testimony_as_rendering_anothers_due_exhibit_different_principal_ends
    {A G : Type}
    (aim : A → G)
    (teaching testimony : A)
    (expressingKnowledge renderingDue : G)
    (teacher : aim teaching = expressingKnowledge)
    (witness : aim testimony = renderingDue)
    (distinct : expressingKnowledge ≠ renderingDue) :
    aim teaching ≠ aim testimony := fun h => distinct (teacher.symm.trans (h.trans witness))

/-- II-II.109.4, arg. 1. The two errors about four have the same magnitude. -/
theorem four_is_neither_three_nor_five_and_the_two_numerical_errors_are_equal_in_size :
    (4 : Nat) ≠ 3 ∧ (4 : Nat) ≠ 5 ∧ (4 : Nat) - 3 = 5 - 4 := by decide

/-- II-II.109.4, arg. 2. Unlike the proposed analogy with courage and daring, the objector takes quantitative truth to occupy an exact point. Equidistant excess and defect thus supply no reason to prefer one side in that measure. -/
theorem equal_numeric_displacement_on_either_side_leaves_no_nearer_extreme_in_the_objectors_measure
    {X : Type}
    (dist : X → X → Nat)
    (center low high : X)
    (equalDistances : dist center low = dist center high) :
    ¬ (dist center low < dist center high) := by rw [equalDistances]; exact Nat.lt_irrefl _

/-- II-II.109.4, arg. 3. The third objection compares negation of a truth with assertion of an additional compatible truth. The argument applies when the additional claim is itself true. -/
theorem adding_a_further_truth_is_compatible_with_the_first_while_denying_it_is_inconsistent_with_it
    (P Q : Prop)
    (first : P)
    (further : Q) :
    (P ∧ Q) ∧ ¬ (P ∧ ¬ P) := ⟨⟨first, further⟩, fun h => h.2 h.1⟩

/-- II-II.109.4, s. c.. Aristotle is cited for understatement. In the affirmative sense distinguished in the answer, one genuinely possesses both excellences and mentions the lesser. This supplies an example maintaining accuracy. -/
theorem aristotles_preference_for_modesty_admits_an_example_in_which_every_excellence_affirmed_is_genuine
    {G : Type}
    (possessed disclosed : G → Prop)
    (lesser greater : G)
    (minor : possessed lesser ∧ disclosed lesser)
    (major : possessed greater ∧ ¬ disclosed greater)
    (truthful : ∀ g, disclosed g → possessed g) :
    (∀ g, disclosed g → possessed g) ∧ (∃ g, disclosed g) ∧ (∃ g, possessed g ∧ ¬ disclosed g) := Aquinas.TruthAndManifestation.modest_disclosure_can_be_true_without_disclosing_every_excellence possessed disclosed lesser greater minor major truthful

end Aquinas.TrustTestimonyAndModestDisclosureDisputed
