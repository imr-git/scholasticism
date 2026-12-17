import Scholasticism.Aquinas.AbstractNamesAndTheSubjectOfGeneration

namespace Aquinas.Prima

/-- ST I. 39.6, arg. 1 The objector’s two instances. -/
theorem no_single_person_exhausts_the_three_just_as_no_single_human_is_every_human
    (Person : Type)
    (father son : Person)
    (singledOut : Person → Prop)
    (different : father ≠ son)
    (reading : ∀ p, singledOut p → p = father ∧ p = son)
    : ¬ (∃ p, singledOut p) ∧ ¬ (∃ p, father = p ∧ son = p) := by
  exact ⟨fun ⟨p,h⟩ => different (((reading _ h).1).symm.trans (reading _ h).2),fun ⟨_,f,s⟩ => different (f.trans s.symm)⟩

/-- ST I. 39.6, arg. 2 The animal that happens to be a man. -/
theorem reading_the_common_term_as_a_genus_requires_an_extra_step_before_the_predication_counts_as_accidental
    (Kind : Type)
    (deity human : Kind)
    (speciesReading commonName accidental : Kind → Prop)
    (animalCase : speciesReading human)
    (analogy : commonName deity)
    (transfer : ∀ x, commonName x → speciesReading x)
    (genusRule : ∀ x, speciesReading x → accidental x)
    : accidental human ∧ accidental deity := ⟨genusRule _ animalCase,genusRule _ (transfer _ analogy)⟩

/-- ST I. 39.6, s. c. A profession of the one divine name. -/
theorem the_single_divine_name_in_the_creed_is_compatible_with_the_negations_distinguishing_its_three_personal_referents
    (Person Kind : Type)
    (father son spirit : Person)
    (nature : Person → Kind)
    (one : Kind)
    (names : ∀ p, p = father ∨ p = son ∨ p = spirit)
    (f : nature father = one)
    (s : nature son = one)
    (h : nature spirit = one)
    (distinct : father ≠ son ∧ spirit ≠ father ∧ spirit ≠ son)
    : (∀ p, nature p = one ↔ p = father ∨ p = son ∨ p = spirit) ∧ ¬ (∃ n, (∀ p, nature p = one → p = n)) := by
  have three := Lombard.one_god_collectively_names_the_three father son spirit nature one names f s h
  exact ⟨three,fun ⟨_,only⟩ => distinct.1 ((only _ f).trans (only _ s).symm)⟩

/-- ST I. 39.6, co. Predicating one, two and three. -/
theorem one_two_and_three_personal_subjects_can_each_be_exhibited_under_the_same_essential_predication
    (Person Kind : Type)
    (father son spirit : Person)
    (nature : Person → Kind)
    (one : Kind)
    (names : ∀ p, p = father ∨ p = son ∨ p = spirit)
    (f : nature father = one)
    (s : nature son = one)
    (h : nature spirit = one)
    (persons : father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit)
    : (∃ p, nature p = one) ∧ (∃ p q, p ≠ q ∧ nature p = one ∧ nature q = one) ∧ (∃ p q r, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ nature p = one ∧ nature q = one ∧ nature r = one) ∧ (∀ p, nature p = one ↔ p = father ∨ p = son ∨ p = spirit) := ⟨⟨father,f⟩,⟨father,son,persons.1,f,s⟩,⟨father,son,spirit,persons.1,persons.2.1,persons.2.2,f,s,h⟩,Lombard.one_god_collectively_names_the_three father son spirit nature one names f s h⟩

/-- ST I. 39.6, ad 1 The denial attributed to Gilbert. -/
theorem a_shared_essential_subject_can_satisfy_the_trinitarian_predicate_even_when_no_person_taken_alone_does
    (Person Kind : Type)
    (father son spirit : Person)
    (nature : Person → Kind)
    (one : Kind)
    (trinitarian : Kind → Prop)
    (aWholeTrinity : Person → Prop)
    (allShare : nature father = one ∧ nature son = one ∧ nature spirit = one)
    (collective : ∀ n, (nature father = n ∧ nature son = n ∧ nature spirit = n) → trinitarian n)
    (personal : ∀ p, aWholeTrinity p → p = father ∧ p = son)
    (different : father ≠ son)
    : trinitarian one ∧ ¬ (∃ p, aWholeTrinity p) ∧ ¬ (trinitarian one → (∃ p, aWholeTrinity p)) := by
  have scope := collective _ allShare
  have none : ¬ (∃ p, aWholeTrinity p) := fun ⟨p,h⟩ => different ((personal p h).1.symm.trans (personal p h).2)
  exact ⟨scope,none,fun transfer => none (transfer scope)⟩

/-- ST I. 39.6, ad 2 What grounds the converse. -/
theorem essential_identity_predication_is_reversible_without_the_contingency_of_a_species_in_a_genus
    (Kind Person : Type)
    (father god : Kind)
    (refers : Kind → Person)
    (identityPred accidental : Kind → Kind → Prop)
    (same : refers father = refers god)
    (rule : ∀ x y, identityPred x y ↔ refers x = refers y)
    (alternative : ∀ x y, accidental x y → ¬ identityPred x y)
    : (identityPred father god ∧ identityPred god father) ∧ ¬ accidental god father := by
  have converse := (rule god father).2 same.symm
  exact ⟨⟨(rule _ _).2 same,converse⟩,fun h => alternative _ _ h converse⟩

end Aquinas.Prima
