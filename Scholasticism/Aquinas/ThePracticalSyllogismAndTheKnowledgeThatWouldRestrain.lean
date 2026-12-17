import Scholasticism.Aquinas.MoralIgnorance
import Scholasticism.Aquinas.TheFourCausesAndTheMiddleFaultInGregory

namespace Aquinas.ThePracticalSyllogismAndTheKnowledgeThatWouldRestrain

/-- I-II.76.1, arg. 1. The objection understands a privation as nonbeing and denies causation without distinguishing a per se cause from removal of a restraint. -/
theorem treating_every_cause_as_a_positive_being_rules_out_the_causality_of_ignorance
    {C : Type}
    (ignorance : C)
    (positive causes : C → Prop)
    (absence : ¬ positive ignorance)
    (restriction : ∀ c, causes c → positive c) :
    ¬ causes ignorance := fun h => absence (restriction _ h)

/-- I-II.76.1, ad 1. The reply invokes the distinction in Physics VIII between directly producing movement and the removal of what prevents movement. -/
theorem a_lack_of_knowledge_can_remove_a_restraint_without_itself_being_a_positive_moving_power
    {A : Type}
    (episode : A)
    (lacksKnowledge losesRestraint directlyProduces incidental : A → Prop)
    (absence : lacksKnowledge episode ∧ ¬ directlyProduces episode)
    (knowledgeWouldRestrain : ∀ a, lacksKnowledge a → losesRestraint a)
    (account : ∀ a, losesRestraint a → incidental a) :
    (incidental episode ∧ ¬ directlyProduces episode) ∧ ¬ (∀ a, incidental a → directlyProduces a) := by
  have i := account _ (knowledgeWouldRestrain _ absence.1)
  exact ⟨⟨i,absence.2⟩,fun all => absence.2 (all _ i)⟩

/-- I-II.76.1, arg. 2. The objector places ignorance with aversion from the rule and causal contribution with conversion to an object. -/
theorem placing_every_cause_on_the_side_of_turning_to_an_object_excludes_ignorance_only_if_ignorance_concerns_aversion_exclusively
    {C : Type}
    (ignorance : C)
    (concernsTurning concernsAversion cause : C → Prop)
    (averted : concernsAversion ignorance)
    (exclusive : ∀ c, concernsAversion c → ¬ concernsTurning c)
    (active : ∀ c, cause c → concernsTurning c) :
    ¬ cause ignorance := fun h => exclusive _ averted (active _ h)

/-- I-II.76.1, ad 2. The knowledge that is missing would have restrained the agent from pursuing the object. Its absence can therefore concern conversion as well as aversion. -/
theorem removing_the_judgment_that_would_block_pursuit_of_an_object_can_explain_the_turning_to_that_object
    {A : Type}
    (choice : A)
    (knowledgeWouldPrevent ignorancePresent removesRestraint concernsPursuit : A → Prop)
    (conditions : knowledgeWouldPrevent choice ∧ ignorancePresent choice)
    (removal : ∀ a, knowledgeWouldPrevent a → ignorancePresent a → removesRestraint a)
    (effect : ∀ a, removesRestraint a → concernsPursuit a) :
    (removesRestraint choice ∧ concernsPursuit choice) ∧ ¬ (∀ a, ignorancePresent a → ¬ concernsPursuit a) := by
  have r := removal _ conditions.1 conditions.2
  have p := effect _ r
  exact ⟨⟨r,p⟩,fun all => all _ conditions.2 p⟩

/-- I-II.76.1, arg. 3. The third objection takes the known good as the object of the will. Its valid starting point concerns total ignorance of the object. -/
theorem the_wills_need_for_an_apprehended_object_excludes_a_wholly_unknown_object_of_choice
    {O R : Type}
    (item : O)
    (knows : O → R → Prop)
    (wants : O → Prop)
    (whollyUnknown : ∀ r, ¬ knows item r)
    (apprehension : ∀ x, wants x → ∃ r, knows x r) :
    ¬ wants item := by
  intro h
  obtain ⟨r,k⟩ := apprehension _ h
  exact whollyUnknown r k

/-- I-II.76.1, ad 3. Aquinas offers two descriptions of one object. Knowing the chosen act as pleasant can attract will even if its moral aspect is unknown. -/
theorem knowing_an_object_as_pleasant_and_failing_to_recognize_its_wrongfulness_can_coexist_in_one_choice
    {O R : Type}
    (deed : O)
    (pleasure wrongdoing : R)
    (known : O → R → Prop)
    (wanted : O → Prop)
    (descriptions : known deed pleasure ∧ ¬ known deed wrongdoing)
    (attraction : ∀ x, known x pleasure → wanted x) :
    (wanted deed ∧ pleasure ≠ wrongdoing) ∧ ¬ (∀ x r, wanted x → known x r) := by
  have w := attraction _ descriptions.1
  exact ⟨⟨w,fun eq => descriptions.2 (eq ▸ descriptions.1)⟩,fun all => descriptions.2 (all _ _ w)⟩

/-- I-II.76.1, s. c.. Augustine, Nature and Grace 67.80–81, restores the passage following the one Pelagius cited. He retains cases of blame and correction in which ignorance makes a difference. -/
theorem augustines_correction_of_the_excerpt_from_free_choice_admits_human_faults_to_which_ignorance_contributes
    {A : Type}
    (episode : A)
    (throughIgnorance properlyBlamed faulty : A → Prop)
    (testimony : throughIgnorance episode ∧ properlyBlamed episode)
    (blame : ∀ a, properlyBlamed a → faulty a) :
    (∃ a, throughIgnorance a ∧ faulty a) ∧ ¬ (∀ a, throughIgnorance a → ¬ faulty a) := by
  have f := blame _ testimony.2
  exact ⟨⟨episode,testimony.1,f⟩,fun all => all _ testimony.1 f⟩

/-- I-II.76.1, co.. Aquinas’s example requires a general prohibition and the singular premise that this person is the agent’s father. A determined agent who would proceed even after recognition distinguishes concomitant ignorance. -/
theorem the_practical_syllogism_needs_both_the_universal_rule_and_recognition_of_the_person_but_ignorance_is_causal_only_if_recognition_would_have_restrained_this_agent
    {A : Type}
    (careful determined : A)
    (ruleKnown fatherRecognized applies stillActsIfKnows recognitionWouldPrevent ignoranceCauses : A → Prop)
    (majorAndMinor : ruleKnown careful ∧ fatherRecognized careful)
    (practical : ∀ a, ruleKnown a → fatherRecognized a → applies a)
    (ignorance : ¬ fatherRecognized determined)
    (persistence : stillActsIfKnows determined)
    (contrast : ∀ a, stillActsIfKnows a → ¬ recognitionWouldPrevent a)
    (causalTest : ∀ a, ignoranceCauses a → recognitionWouldPrevent a) :
    (applies careful ∧ ¬ fatherRecognized determined ∧ ¬ ignoranceCauses determined) ∧ ¬ (∀ a, ¬ fatherRecognized a → ignoranceCauses a) := by
  have n := Aquinas.MoralIgnorance.concomitant_ignorance_does_not_explain_the_choice stillActsIfKnows recognitionWouldPrevent ignoranceCauses determined persistence contrast causalTest
  exact ⟨⟨practical _ majorAndMinor.1 majorAndMinor.2,ignorance,n⟩,fun all => n (all _ ignorance)⟩

end Aquinas.ThePracticalSyllogismAndTheKnowledgeThatWouldRestrain
