import Scholasticism.Aquinas.WhatFirstConstitutesDistinctPersonalSubjects

namespace Aquinas.Prima

/-- ST I. 40.3, arg. 1 The proposed analogy with rational animal. -/
theorem treating_the_personal_property_as_a_superadded_difference_would_leave_a_prior_hypostasis
    (Kind : Type)
    (rational personalMark : Kind)
    (superadded removable baseRemains : Kind → Prop)
    (humanCase : superadded rational)
    (analogy : superadded personalMark)
    (subtraction : ∀ x, superadded x → removable x)
    (survival : ∀ x, removable x → baseRemains x)
    : baseRemains rational ∧ baseRemains personalMark := ⟨survival _ (subtraction _ humanCase),survival _ (subtraction _ analogy)⟩

/-- ST I. 40.3, arg. 2 Someone who is not the Father. -/
theorem the_sons_being_someone_excludes_paternity_as_a_universal_ground_of_personhood
    (Person : Type)
    (father son : Person)
    (paternal someone : Person → Prop)
    (first : paternal father ∧ someone father)
    (other : someone son ∧ ¬ paternal son)
    : (∃ p, someone p ∧ ¬ paternal p) ∧ ¬ (∀ p, someone p → paternal p) ∧ someone father := ⟨⟨son,other⟩,fun all => other.2 (all _ other.1),first.2⟩

/-- ST I. 40.3, arg. 3 Augustine’s counterfactual in context. -/
theorem the_discussion_of_an_unbegotten_nonfather_separates_the_two_notions_in_both_directions
    (Person : Type)
    (hypothetical human : Person)
    (begets born : Person → Prop)
    (caseOne : ¬ born hypothetical ∧ ¬ begets hypothetical)
    (parent : begets human)
    (birth : born human)
    : ¬ (∀ p, ¬ born p → begets p) ∧ ¬ (∀ p, begets p → ¬ born p) := ⟨fun all => caseOne.2 (all _ caseOne.1),Lombard.a_begotten_human_begetter_separates_paternity_from_innascibility human begets born parent birth⟩

/-- ST I. 40.3, s. c. Hilary on what the Son has by birth. -/
theorem removing_filiation_removes_the_son_as_son_without_generating_the_essential_perfection_he_receives
    (Kind : Type)
    (abstractView nature : Kind)
    (conceivedSon filiation : Kind → Prop)
    (received born : Kind → Prop)
    (omitted : ¬ filiation abstractView)
    (grounding : ∀ v, conceivedSon v → filiation v)
    (birth : received nature)
    (oneNature : ¬ born nature)
    : ¬ conceivedSon abstractView ∧ ¬ (∀ x, received x → born x) := ⟨fun h => omitted (grounding _ h),Lombard.received_in_birth_does_not_mean_itself_born nature received born birth oneNature⟩

/-- ST I. 40.3, co. Two senses of abstraction. -/
theorem removing_rationality_preserves_the_animal_concept_whereas_separating_circle_and_bronze_preserves_both_concepts
    (Kind : Type)
    (generic separated : Kind)
    (animal rational human circle bronze : Kind → Prop)
    (residue : animal generic ∧ ¬ rational generic)
    (definition : ∀ v, human v → animal v ∧ rational v)
    (formAndMatter : circle separated ∧ bronze separated)
    : (animal generic ∧ ¬ human generic) ∧ circle separated ∧ bronze separated := ⟨⟨residue.1,fun h => residue.2 ((definition _ h).2)⟩,formAndMatter⟩

/-- ST I. 40.3, co. The analogue of universal abstraction. -/
theorem abstracting_what_is_common_retains_the_essence_without_recovering_the_distinct_personal_mark
    (Person Kind : Type)
    (father son : Person)
    (nature mark : Person → Kind)
    (shared : nature father = nature son)
    (opposed : mark father ≠ mark son)
    : (father ≠ son ∧ nature father = nature son) ∧ ¬ (∀ x y, nature x = nature y → mark x = mark y) := by
  have h := a_personal_property_can_determine_the_person_without_factoring_through_the_common_essence Person Kind father son nature mark shared opposed
  exact ⟨h.1,fun restore => opposed (restore _ _ shared)⟩

/-- ST I. 40.3, co. The analogue of abstraction of form. -/
theorem abstracting_innascibility_or_spiration_and_abstracting_paternity_have_different_effects_on_the_paternal_hypostasis
    (Kind : Type)
    (omitNegative omitSpiration omitPaternity : Kind)
    (paternity unborn spirates paternalSubject : Kind → Prop)
    (first : paternity omitNegative ∧ ¬ unborn omitNegative)
    (second : paternity omitSpiration ∧ ¬ spirates omitSpiration)
    (third : ¬ paternity omitPaternity)
    (constitution : ∀ v, paternalSubject v ↔ paternity v)
    : (paternalSubject omitNegative ∧ ¬ unborn omitNegative) ∧ (paternalSubject omitSpiration ∧ ¬ spirates omitSpiration) ∧ ¬ paternalSubject omitPaternity := ⟨⟨(constitution _).2 first.1,first.2⟩,⟨(constitution _).2 second.1,second.2⟩,fun h => third ((constitution _).1 h)⟩

/-- ST I. 40.3, co. The view that only personalities disappear. -/
theorem a_surviving_hypostasis_without_personality_would_require_removing_rational_nature_or_rejecting_boethiuss_definition
    (Kind : Type)
    (v : Kind)
    (mark hypostasis rational person : Kind → Prop)
    (absent : ¬ mark v)
    (remainsRational : rational v)
    (constitutes : ∀ x, hypostasis x → mark x)
    (boethius : ∀ x, hypostasis x → rational x → person x)
    : ¬ hypostasis v ∧ ¬ (hypostasis v ∧ ¬ person v) ∧ (∀ x, hypostasis x → ¬ person x → ¬ rational x) := ⟨fun h => absent (constitutes _ h),fun q => q.2 (boethius _ q.1 remainsRational),fun x h n r => n (boethius x h r)⟩

/-- ST I. 40.3, ad 1 The one difference relevant to dignity. -/
theorem distinct_individuality_is_required_by_both_terms_while_rational_nature_distinguishes_person_from_hypostasis_in_general
    (Kind : Type)
    (noMark nonrational : Kind)
    (distinguished rational hypostasis person : Kind → Prop)
    (first : ¬ distinguished noMark)
    (second : hypostasis nonrational ∧ ¬ rational nonrational)
    (individuality : ∀ x, hypostasis x → distinguished x)
    (definition : ∀ x, person x ↔ hypostasis x ∧ rational x)
    : (¬ hypostasis noMark ∧ ¬ person noMark) ∧ hypostasis nonrational ∧ ¬ person nonrational := by
  have none : ¬ hypostasis noMark := fun h => first (individuality _ h)
  exact ⟨⟨none,fun p => none (((definition _).1 p).1)⟩,second.1,fun p => second.2 (((definition _).1 p).2)⟩

/-- ST I. 40.3, ad 2 The Son is someone by filiation. -/
theorem different_constitutive_marks_can_ground_the_same_common_predicate_someone
    (Person Kind : Type)
    (father son : Person)
    (paternity filiation : Kind)
    (constitutes : Kind → Person → Prop)
    (someone : Person → Prop)
    (paternal : constitutes paternity father)
    (filial : constitutes filiation son ∧ ¬ constitutes paternity son)
    (individual : ∀ r p, constitutes r p → someone p)
    : (someone father ∧ someone son) ∧ ¬ (∀ p, someone p → constitutes paternity p) := by
  have s := individual _ _ filial.1
  exact ⟨⟨individual _ _ paternal,s⟩,fun r => filial.2 (r _ s)⟩

/-- ST I. 40.3, ad 3 A negation does not supply the proper positive relation. -/
theorem a_negative_birth_description_can_set_god_apart_from_created_things_without_recovering_the_fathers_distinction_from_the_other_persons
    (Person : Type)
    (father spirit creature : Person)
    (born divine : Person → Prop)
    (negative : ¬ born father ∧ ¬ born spirit)
    (distinct : spirit ≠ father)
    (confession : divine father ∧ divine spirit ∧ ¬ divine creature)
    : (divine father ∧ ¬ divine creature) ∧ (∃ p, divine p ∧ ¬ born p ∧ p ≠ father) ∧ ¬ (∀ p, divine p → ¬ born p → p = father) := ⟨⟨confession.1,confession.2.2⟩,⟨spirit,confession.2.1,negative.2,distinct⟩,fun only => distinct (only _ confession.2.1 negative.2)⟩

end Aquinas.Prima
