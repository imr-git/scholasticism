import Scholasticism.Aquinas.TheLastAbstractionAndTheAngelsKnownThroughSigns

namespace Aquinas.Prima

/-- ST I. 88.3, arg. 1 Augustine’s example of the judge. -/
theorem a_judge_can_assess_the_case_according_to_a_rule_without_treating_the_rule_itself_as_the_case_under_judgment
    (Item : Type)
    (statute caseItem : Item)
    (usedToJudge underJudgment : Item → Prop)
    (norm : usedToJudge statute ∧ ¬ underJudgment statute)
    (business : underJudgment caseItem)
    : statute ≠ caseItem ∧ ¬ (∀ x, usedToJudge x → underJudgment x) := by
  have r := the_means_by_which_one_knows_and_the_object_one_considers_can_have_different_referents_in_a_single_act Item statute caseItem usedToJudge underJudgment norm business
  exact ⟨r.1,r.2.2⟩

/-- ST I. 88.3, arg. 2 The true light and the world’s failure to know it. -/
theorem johns_true_light_can_illuminate_the_person_who_has_yet_to_recognize_its_source
    (Human : Type)
    (hearer : Human)
    (receivesLight recognizesWord : Human → Prop)
    (illumination : ∀ h, receivesLight h)
    (failure : ¬ recognizesWord hearer)
    : (∃ h, receivesLight h ∧ ¬ recognizesWord h) ∧ ¬ (∀ h, receivesLight h → recognizesWord h) := by
  exact ⟨⟨hearer,illumination _,failure⟩,fun law => failure (law _ (illumination _))⟩

/-- ST I. 88.3, arg. 3 The mind as an image. -/
theorem an_image_can_be_recognized_as_a_mental_operation_before_its_original_is_identified
    (Stage : Type)
    (early late : Stage)
    (recognizesImage identifiesExemplar : Stage → Prop)
    (earlyCase : recognizesImage early ∧ ¬ identifiesExemplar early)
    (laterCase : identifiesExemplar late)
    : early ≠ late ∧ ¬ (∀ s, recognizesImage s → identifiesExemplar s) := by
  exact ⟨fun eq => earlyCase.2 (eq.symm ▸ laterCase),fun law => earlyCase.2 (law _ earlyCase.1)⟩

/-- ST I. 88.3, s. c. The close of John’s prologue. -/
theorem johns_contrast_between_unseen_god_and_the_sons_declaration_allows_a_genuine_report_without_direct_sight
    (Person : Type)
    (hearer : Person)
    (hasSeen receivesDeclaration knowsByReport : Person → Prop)
    (scope : ∀ h, ¬ hasSeen h)
    (hearing : receivesDeclaration hearer)
    (teaching : ∀ h, receivesDeclaration h → knowsByReport h)
    : (knowsByReport hearer ∧ ¬ hasSeen hearer) ∧ ¬ (∀ h, knowsByReport h → hasSeen h) := by
  have known := teaching _ hearing
  exact ⟨⟨known,scope _⟩,fun all => scope _ (all _ known)⟩

/-- ST I. 88.3, co. The passage from an angel to God. -/
theorem excluding_direct_access_to_a_created_separate_essence_excludes_access_to_the_uncreated_essence_on_aquinas_s_a_fortiori_premise
    (Object : Type)
    (angel god : Object)
    (directlyGrasped abstractable separate : Object → Prop)
    (naturalRoute : ∀ x, directlyGrasped x → abstractable x)
    (creature : separate angel)
    (imageless : ∀ x, separate x → ¬ abstractable x)
    (degree : directlyGrasped god → directlyGrasped angel)
    : ¬ directlyGrasped angel ∧ ¬ directlyGrasped god := by
  have limited := present_natural_cognition_does_not_grasp_a_separate_essence_directly Object angel directlyGrasped abstractable separate naturalRoute creature imageless
  exact ⟨limited,fun yes => limited (degree yes)⟩

/-- ST I. 88.3, co. Paul’s route from the things made. -/
theorem the_things_made_can_mediate_knowledge_of_their_maker_only_after_the_created_object_is_apprehended
    (Object : Type)
    (creature god : Object)
    (through before : Object → Object → Prop)
    (firstKnown : Object → Prop)
    (paul : through god creature)
    (order : ∀ x y, through x y → before y x)
    (earliest : ∀ x, firstKnown x → (∀ y, ¬ before y x))
    : (through god creature ∧ before creature god) ∧ ¬ firstKnown god := by
  exact ⟨⟨paul,order _ _ paul⟩,knowledge_from_creatures_is_later_than_knowledge_of_the_effect Object creature god through before firstKnown paul order earliest⟩

/-- ST I. 88.3, ad 1 The impression of first truth. -/
theorem both_natural_and_gratuitous_light_can_serve_as_the_means_by_which_a_different_object_is_apprehended
    (Item : Type)
    (natural gracious stone : Item)
    (used attended : Item → Prop)
    (naturalCase : used natural ∧ ¬ attended natural)
    (grantedCase : used gracious ∧ ¬ attended gracious)
    (objectCase : attended stone)
    : (natural ≠ stone ∧ gracious ≠ stone) ∧ ¬ (∀ x, used x → attended x) := by
  have one := the_means_by_which_one_knows_and_the_object_one_considers_can_have_different_referents_in_a_single_act Item natural stone used attended naturalCase objectCase
  have two := the_means_by_which_one_knows_and_the_object_one_considers_can_have_different_referents_in_a_single_act Item gracious stone used attended grantedCase objectCase
  exact ⟨⟨one.1,two.1⟩,one.2.2⟩

/-- ST I. 88.3, ad 2 Priority inside one order. -/
theorem priority_in_causing_a_knowers_power_can_coexist_with_posteriority_among_the_objects_that_knower_discovers
    (Item : Type)
    (god work : Item)
    (causeOrder discoveryOrder : Item → Item → Prop)
    (cause : causeOrder god work)
    (discovery : discoveryOrder work god)
    (asymmetric : ∀ x y, discoveryOrder x y → ¬ discoveryOrder y x)
    : (causeOrder god work ∧ ¬ discoveryOrder god work) ∧ ¬ (∀ x y, causeOrder x y → discoveryOrder x y) := by
  have opposite := asymmetric _ _ discovery
  exact ⟨⟨cause,opposite⟩,fun law => opposite (law _ _ cause)⟩

/-- ST I. 88.3, ad 3 Two degrees of image and the strength of a conditional. -/
theorem the_conclusion_about_immediate_knowledge_requires_perfection_of_the_image_used_in_the_inference
    (Bearer : Type)
    (son human : Bearer)
    (image perfect : Bearer → Prop)
    (persons : image son ∧ perfect son)
    (creature : image human ∧ ¬ perfect human)
    : (image human ∧ ¬ perfect human) ∧ (∃ immediate : Bearer → Prop, (∀ x, perfect x → immediate x) ∧ immediate son ∧ ¬ immediate human) := by
  exact ⟨creature,perfect,(fun _ h => h),persons.2,creature.2⟩

end Aquinas.Prima
