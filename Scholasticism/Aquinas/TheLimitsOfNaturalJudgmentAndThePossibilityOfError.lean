import Scholasticism.Aquinas.TheTruthOfPredicationAndTheActThatGraspsIt

namespace Aquinas.Prima

/-- ST I. 58.5, arg. 1 The unruly imagination. -/
theorem an_obstinate_judgment_can_support_the_existence_of_an_error_without_making_every_judgment_of_its_author_false
    (Kind : Type)
    (rash sound : Kind)
    (judged obstinate falseJudgment : Kind → Prop)
    (examples : judged rash ∧ obstinate rash ∧ judged sound ∧ ¬ falseJudgment sound)
    (tendency : ∀ x, obstinate x → falseJudgment x)
    : (∃ x, judged x ∧ falseJudgment x) ∧ ¬ (∀ x, judged x → falseJudgment x) := by
  exact ⟨⟨rash,examples.1,tendency _ examples.2.1⟩,fun all => examples.2.2.2 (all _ examples.2.2.1)⟩

/-- ST I. 58.5, arg. 2 An illumination that removes ignorance. -/
theorem acquiring_knowledge_of_a_hitherto_unknown_truth_does_not_establish_that_its_contrary_was_previously_believed
    (Kind : Type)
    (mystery : Kind)
    (knewBefore learnedLater affirmedContrary : Kind → Prop)
    (stages : ¬ knewBefore mystery ∧ learnedLater mystery)
    (suspension : ¬ affirmedContrary mystery)
    : (∃ x, ¬ knewBefore x ∧ learnedLater x) ∧ ¬ (∀ x, ¬ knewBefore x → affirmedContrary x) := by
  exact ⟨⟨mystery,stages⟩,fun all => suspension (all _ stages.1)⟩

/-- ST I. 58.5, arg. 3 The two respects in Divine Names VII. -/
theorem the_loss_of_right_direction_toward_wisdom_is_compatible_with_the_retention_of_a_natural_intellectual_power
    (Person Kind : Type)
    (fallen : Person)
    (fact : Kind)
    (naturalTruth : Kind → Prop)
    (knows : Person → Kind → Prop)
    (rightlyDirected : Person → Prop)
    (capacity : naturalTruth fact ∧ knows fallen fact)
    (loss : ¬ rightlyDirected fallen)
    : (∃ p, naturalTruth p ∧ knows fallen p) ∧ ¬ (∀ a, (∃ p, naturalTruth p ∧ knows a p) → rightlyDirected a) := by
  exact ⟨⟨fact,capacity⟩,fun all => loss (all _ ⟨fact,capacity⟩)⟩

/-- ST I. 58.5, s. c. Augustine’s distinction between understanding and belief. -/
theorem factivity_of_understanding_excludes_understanding_a_false_claim_and_leaves_open_believing_one
    (Kind : Type)
    (item : Kind)
    (understands believes trueOf : Kind → Prop)
    (factive : ∀ x, understands x → trueOf x)
    (belief : believes item ∧ ¬ trueOf item)
    : ¬ understands item ∧ ¬ (∀ x, believes x → understands x) := by
  have n := fun h => belief.2 (factive _ h)
  exact ⟨n,fun all => n (all _ belief.1)⟩

/-- ST I. 58.5, co. Two failures of a human definition. -/
theorem a_definition_can_fail_by_being_applied_to_another_subject_or_by_having_no_joint_instance
    (Kind : Type)
    (correctSubject wrongSubject : Kind)
    (account fourFooted flying : Kind → Prop)
    (application : account correctSubject ∧ ¬ account wrongSubject)
    (incompatible : ∀ x, fourFooted x → ¬ flying x)
    : (∃ x, account x) ∧ (¬ account wrongSubject ∧ correctSubject ≠ wrongSubject) ∧ ¬ (∃ x, fourFooted x ∧ flying x) := by
  refine ⟨⟨correctSubject,application.1⟩,⟨application.2,fun e => application.2 (e ▸ application.1)⟩,?_⟩
  rintro ⟨x,f,w⟩
  exact incompatible x f w

/-- ST I. 58.5, co. Aristotle on simple objects. -/
theorem a_simple_object_that_is_either_grasped_as_it_is_or_wholly_missed_has_no_third_case_of_false_apprehension
    (Kind : Type)
    (simple grasped correct : Kind → Prop)
    (alternatives : ∀ x, simple x → (grasped x ∧ correct x) ∨ ¬ grasped x)
    : ∀ x, simple x → ¬ (grasped x ∧ ¬ correct x) := by
  intro x s h
  rcases alternatives x s with right | miss
  · exact h.2 right.2
  · exact miss h.1

/-- ST I. 58.5, co. The dead human and the humanity of Christ. -/
theorem two_possible_divine_dispositions_with_the_same_natural_description_cannot_be_decided_by_a_rule_using_only_that_description
    (Person Kind : Type)
    (ordinary extraordinary : Person)
    (naturalData : Person → Kind)
    (disposition : Person → Prop)
    (indistinguishable : naturalData ordinary = naturalData extraordinary)
    (difference : ¬ disposition ordinary ∧ disposition extraordinary)
    : ¬ (∃ criterion : Kind → Prop, ∀ x, criterion (naturalData x) ↔ disposition x) := by
  rintro ⟨f,decides⟩
  have yes := (decides extraordinary).mpr difference.2
  rw [← indistinguishable] at yes
  exact difference.1 ((decides ordinary).mp yes)

/-- ST I. 58.5, co. Two revealed counterexamples. -/
theorem the_resurrection_and_the_divinity_of_christ_refute_unconditional_denials_that_outstrip_the_natural_evidence
    (Kind : Type)
    (deceased christ : Kind)
    (dead human willRise isGod : Kind → Prop)
    (natural : dead deceased ∧ human christ)
    (revealed : willRise deceased ∧ isGod christ)
    : (¬ (∀ x, dead x → ¬ willRise x) ∧ ¬ (∀ x, human x → ¬ isGod x)) ∧ (dead deceased ∧ human christ) := by
  exact ⟨⟨fun no => no _ natural.1 revealed.1,fun no => no _ natural.2 revealed.2⟩,natural⟩

/-- ST I. 58.5, ad 1 One reply to the arguments on both sides. -/
theorem the_single_reply_distinguishes_a_defective_use_of_will_a_lack_of_revelation_and_a_fault_in_attributing_what_a_nature_does_not_determine
    (Kind : Type)
    (undisclosed : Kind)
    (natural warranted extraordinary known wronglyAffirmed : Kind → Prop)
    (scope : ∀ p, warranted p → natural p)
    (beyond : ∀ p, extraordinary p → ¬ natural p)
    (specialCase : extraordinary undisclosed)
    (reserve : ¬ wronglyAffirmed undisclosed)
    (competence : ∀ p, natural p → known p)
    : ¬ warranted undisclosed ∧ ¬ wronglyAffirmed undisclosed ∧ (∀ p, natural p → known p) := by
  have n := natural_competence_does_not_warrant_a_supernatural_denial Kind natural warranted extraordinary scope beyond undisclosed specialCase
  exact ⟨n,reserve,competence⟩

end Aquinas.Prima
