import Scholasticism.Aquinas.TheRealRelationOfTheCreatedSubject

namespace Aquinas.Prima

/-- ST I. 45.4, arg. 1 The first of created things. -/
theorem making_the_act_of_being_the_independently_created_subject_conflicts_with_its_nonsubsistence_in_the_creature
    (Kind : Type)
    (actOfBeing : Kind)
    (calledFirst createdSubject subsists : Kind → Prop)
    (saying : calledFirst actOfBeing)
    (interpretation : ∀ x, calledFirst x → createdSubject x)
    (received : ¬ subsists actOfBeing)
    : (createdSubject actOfBeing ∧ ¬ subsists actOfBeing) ∧ ¬ (∀ x, createdSubject x → subsists x) := by
  have subject := interpretation _ saying
  exact ⟨⟨subject,received⟩,fun all => received (all _ subject)⟩

/-- ST I. 45.4, arg. 2 The composite and its components. -/
theorem a_whole_requires_preexisting_material_for_its_creation_only_if_its_constituents_must_precede_the_whole
    (Kind Person : Type)
    (whole : Kind)
    (constituents preexisting : Person → Kind → Prop)
    (created : Kind → Prop)
    (parts : ∃ p, constituents p whole)
    (inference : ∀ p w, constituents p w → preexisting p w)
    (nothing : ∀ w p, created w → ¬ preexisting p w)
    : (∃ p, preexisting p whole) ∧ ¬ created whole := by
  obtain ⟨p,h⟩ := parts
  have prior := inference _ _ h
  exact ⟨⟨p,prior⟩,fun c => nothing _ _ c prior⟩

/-- ST I. 45.4, arg. 3 What generation presupposes. -/
theorem the_material_needed_for_a_later_generation_is_the_only_created_thing_only_if_that_later_need_exhausts_the_earlier_production
    (Kind : Type)
    (matter composite : Kind)
    (presupposedByGeneration producedFirst : Kind → Prop)
    (substrate : presupposedByGeneration matter ∧ ¬ presupposedByGeneration composite)
    (earlier : ∀ x, presupposedByGeneration x → producedFirst x)
    : producedFirst matter ∧ ((∀ x, producedFirst x → presupposedByGeneration x) → ¬ producedFirst composite) := ⟨earlier _ substrate.1,fun converse c => substrate.2 (converse _ c)⟩

/-- ST I. 45.4, s. c. What Genesis names. -/
theorem heaven_and_earth_supply_examples_of_subsisting_composites_named_in_the_creation_narrative
    (Kind : Type)
    (heaven earth : Kind)
    (created subsists composite : Kind → Prop)
    (narrative : created heaven ∧ created earth)
    (classification : (subsists heaven ∧ composite heaven) ∧ (subsists earth ∧ composite earth))
    : (∃ w, created w ∧ subsists w ∧ composite w) ∧ (created earth ∧ composite earth) := ⟨⟨heaven,narrative.1,classification.1⟩,narrative.2,classification.2.2⟩

/-- ST I. 45.4, co. The bearer and the form by which it is qualified. -/
theorem a_subsistent_material_thing_can_be_properly_created_while_its_inherent_form_is_concreated
    (Kind : Type)
    (thing whiteness : Kind)
    (subsists properlyCreated inherent concreated : Kind → Prop)
    (whole : properlyCreated thing)
    (accessory : inherent whiteness)
    (properBeing : ∀ x, properlyCreated x → subsists x)
    (inSubject : ∀ x, inherent x → ¬ subsists x)
    (accompanies : ∀ x, inherent x → concreated x)
    : (properlyCreated thing ∧ subsists thing) ∧ (concreated whiteness ∧ ¬ properlyCreated whiteness) ∧ thing ≠ whiteness := by
  have contrast := what_is_created_properly_and_what_is_concreated Kind subsists properlyCreated inherent properBeing inSubject whiteness accessory
  exact ⟨⟨whole,properBeing _ whole⟩,⟨accompanies _ accessory,contrast⟩,fun eq => contrast (eq ▸ whole)⟩

/-- ST I. 45.4, ad 1 Color and the colored thing. -/
theorem the_respect_under_which_a_thing_is_visible_need_not_be_the_subsistent_thing_that_is_seen
    (Kind Person : Type)
    (body : Person)
    (color : Kind)
    (qualificationOf : Person → Kind)
    (seen : Person → Prop)
    (subsistentQuality : Kind → Prop)
    (caseData : seen body ∧ qualificationOf body = color)
    (inherent : ¬ subsistentQuality color)
    : (seen body ∧ qualificationOf body = color) ∧ ¬ (∀ p, seen p → subsistentQuality (qualificationOf p)) := ⟨caseData,fun law => inherent (caseData.2 ▸ law body caseData.1)⟩

/-- ST I. 45.4, ad 1 How Aquinas reads the Book of Causes in his commentary. -/
theorem a_universal_account_of_what_creation_reaches_and_being_participated_in_the_first_grade_have_different_extensions
    (Person : Type)
    (mind body : Person)
    (creature highestGrade reachesBeing inFirstOrder : Person → Prop)
    (levels : (creature mind ∧ highestGrade mind) ∧ (creature body ∧ ¬ highestGrade body))
    (formalObject : ∀ x, creature x → reachesBeing x)
    (commentary : ∀ x, inFirstOrder x ↔ creature x ∧ highestGrade x)
    : (reachesBeing mind ∧ inFirstOrder mind) ∧ (reachesBeing body ∧ ¬ inFirstOrder body) ∧ ¬ (∀ x, reachesBeing x → inFirstOrder x) := by
  have no := fun h => levels.2.2 ((commentary _).1 h).2
  have material := formalObject _ levels.2.1
  exact ⟨⟨formalObject _ levels.1.1,(commentary _).2 levels.1⟩,⟨material,no⟩,fun law => no (law _ material)⟩

/-- ST I. 45.4, ad 2 Creation of the composite together with its principles. -/
theorem the_whole_and_each_of_its_constituents_can_begin_together_without_a_preexisting_ingredient
    (Kind Person : Type)
    (body : Person)
    (beginsWhole : Person → Nat)
    (beginsPart : Kind → Nat)
    (belongs : Kind → Person → Prop)
    (constituents : ∃ p, belongs p body)
    (together : ∀ p, belongs p body → beginsPart p = beginsWhole body)
    : (∃ p, belongs p body ∧ beginsPart p = beginsWhole body) ∧ ¬ (∃ p, belongs p body ∧ beginsPart p < beginsWhole body) := by
  obtain ⟨p,h⟩ := constituents
  exact ⟨⟨p,h,together _ h⟩,fun ⟨q,k,earlier⟩ => (Nat.ne_of_lt earlier) (together _ k)⟩

/-- ST I. 45.4, ad 3 Which term falls under only. -/
theorem the_only_source_of_matter_and_the_only_product_of_that_source_are_different_claims
    (Kind Person : Type)
    (creation : Person)
    (matter whole : Kind)
    (producedBy : Kind → Person → Prop)
    (origin : producedBy matter creation)
    (restriction : ∀ s, producedBy matter s → s = creation)
    (composite : producedBy whole creation)
    (distinct : whole ≠ matter)
    : (∀ s, producedBy matter s → s = creation) ∧ (producedBy matter creation ∧ ¬ (∀ x, producedBy x creation → x = matter)) := ⟨restriction,origin,fun converse => distinct (converse _ composite)⟩

end Aquinas.Prima
