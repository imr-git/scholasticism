import Scholasticism.Aquinas.AnotherPersonAndAnotherNature

namespace Aquinas.Prima

/-- ST I. 31.3, arg. 1 The force of God with the saints. -/
theorem the_presence_of_a_saint_defeats_an_absolute_absence_of_company_even_if_divinity_is_exclusive
    (Kind : Type)
    (god saint : Kind)
    (divine : Kind → Prop)
    (presentWith : Kind → Kind → Prop)
    (unique : ∀ x, divine x → x = god)
    (presence : presentWith saint god)
    (distinct : saint ≠ god)
    : (∃ x, presentWith x god ∧ ¬ divine x) ∧ ¬ (∀ x, presentWith x god → x = god) := ⟨Lombard.the_trinity_can_be_the_only_god_while_accompanied_by_a_saint god saint divine presentWith unique presence distinct,fun h => distinct (h _ presence)⟩

/-- ST I. 31.3, arg. 2 Why the example of wise is disputed. -/
theorem the_distributive_test_for_wise_god_fails_for_an_expression_requiring_one_exclusive_bearer
    (Kind : Type)
    (father son : Kind)
    (divine wise : Kind → Prop)
    (both : divine father ∧ divine son)
    (wisdom : ∀ x, divine x → wise x)
    (distinct : son ≠ father)
    : (wise father ∧ wise son) ∧ ¬ (∀ x, divine x → x = father) := ⟨⟨wisdom _ both.1,wisdom _ both.2⟩,father_alone_excludes_the_divine_son Kind son father divine both.2 distinct⟩

/-- ST I. 31.3, arg. 3 Two proposed predicates. -/
theorem human_fatherhood_and_the_sons_creative_action_test_the_two_exclusions_in_the_dilemma
    (Kind : Type)
    (man son father : Kind)
    (paternal divine creates : Kind → Prop)
    (human : paternal man ∧ ¬ divine man)
    (divineAct : creates son ∧ son ≠ father)
    : ¬ (∀ x, paternal x → divine x) ∧ ¬ (∀ x, creates x → x = father) := ⟨fun h => human.2 (h _ human.1),fun h => divineAct.2 (h _ divineAct.1)⟩

/-- ST I. 31.3, s. c. The doxology in First Timothy. -/
theorem the_doxology_in_first_timothy_associates_honor_and_glory_with_the_invisible_and_only_god
    (Kind : Type)
    (king creature : Kind)
    (divine invisible receivesHonor : Kind → Prop)
    (doxology : divine king ∧ invisible king ∧ receivesHonor king)
    (restriction : ∀ p, divine p → p = king)
    (creaturelyHonor : receivesHonor creature ∧ creature ≠ king)
    : (∃ p, divine p ∧ invisible p ∧ receivesHonor p) ∧ ¬ (∀ p, receivesHonor p → divine p) := ⟨⟨king,doxology⟩,fun r => creaturelyHonor.2 (restriction _ (r _ creaturelyHonor.1))⟩

/-- ST I. 31.3, co. Socrates among people who do not write. -/
theorem the_only_writer_can_have_company_because_the_exclusion_ranges_over_writing
    (Kind : Type)
    (socrates companion : Kind)
    (writes : Kind → Prop)
    (withSubject : Kind → Kind → Prop)
    (author : writes socrates)
    (exclusion : ∀ x, writes x → x = socrates)
    (company : withSubject companion socrates ∧ companion ≠ socrates)
    : (writes socrates ∧ (∀ x, x ≠ socrates → ¬ writes x)) ∧ (∃ x, withSubject x socrates ∧ x ≠ socrates ∧ ¬ writes x) := by
  have alone (x : Kind) (e : x ≠ socrates) : ¬ writes x := fun t => e (exclusion _ t)
  exact ⟨⟨author,alone⟩,⟨companion,company.1,company.2,alone _ company.2⟩⟩

/-- ST I. 31.3, co. God alone is eternal. -/
theorem excluding_creatures_from_eternity_allows_divine_eternity_together_with_nondivine_company
    (Kind : Type)
    (god angel : Kind)
    (divine eternal : Kind → Prop)
    (withSubject : Kind → Kind → Prop)
    (restriction : ∀ x, eternal x → divine x)
    (godEternal : eternal god)
    (company : withSubject angel god ∧ ¬ divine angel)
    : (eternal god ∧ (∀ x, ¬ divine x → ¬ eternal x)) ∧ (∃ x, withSubject x god ∧ ¬ eternal x) := by
  have h := alone_can_exclude_nondivine_subjects Kind god divine eternal restriction godEternal
  exact ⟨h,⟨angel,company.1,h.2 _ company.2⟩⟩

/-- ST I. 31.3, ad 1 A person in the garden. -/
theorem a_garden_companion_of_another_kind_does_not_resolve_solitude_with_respect_to_ones_own_kind
    (Person Kind : Type)
    (subject companion : Person)
    (nature : Person → Kind)
    (presentWith : Person → Person → Prop)
    (present : presentWith companion subject ∧ companion ≠ subject)
    (foreignNature : nature companion ≠ nature subject)
    (noOtherOfKind : ∀ q, presentWith q subject → nature q = nature subject → q = subject)
    : (∃ q, presentWith q subject ∧ nature q ≠ nature subject) ∧ ¬ (∃ q, presentWith q subject ∧ q ≠ subject ∧ nature q = nature subject) := ⟨⟨companion,present.1,foreignNature⟩,by rintro ⟨q,h,d,n⟩; exact d (noOtherOfKind _ h n)⟩

/-- ST I. 31.3, ad 2 Where only takes its scope. -/
theorem only_socrates_runs_and_socrates_only_runs_can_have_different_truth_values
    (Person Kind : Type)
    (socrates : Person)
    (run write : Kind)
    (acts : Person → Kind → Prop)
    (running : acts socrates run)
    (uniqueRunner : ∀ p, acts p run → p = socrates)
    (writing : acts socrates write ∧ write ≠ run)
    : (acts socrates run ∧ (∀ p, acts p run → p = socrates)) ∧ ¬ (∀ k, acts socrates k → k = run) := ⟨⟨running,uniqueRunner⟩,fun t => writing.2 (t _ writing.1)⟩

/-- ST I. 31.3, ad 2 Augustine’s expository use. -/
theorem reading_the_relative_clause_of_only_god_of_the_essential_predicate_differs_from_restricting_it_to_the_father
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (godhead : Kind)
    (divine : Person → Prop)
    (persons : divine father ∧ divine son ∧ son ≠ father)
    (common : ∀ p, divine p → nature p = godhead)
    : (nature father = godhead ∧ (∀ k, (∃ p, divine p ∧ nature p = k) → k = godhead)) ∧ ¬ (∀ p, divine p → p = father) := by
  refine ⟨⟨common _ persons.1,?_⟩,fun h => persons.2.2 (h _ persons.2.1)⟩
  rintro k ⟨p,d,h⟩
  exact h.symm.trans (common _ d)

/-- ST I. 31.3, ad 3 The two senses of father. -/
theorem the_person_of_the_father_and_the_relation_of_paternity_give_different_restrictions
    (Kind : Type)
    (father man : Kind)
    (divine paternal : Kind → Prop)
    (divinePerson : divine father)
    (humanFather : paternal man ∧ ¬ divine man)
    : (∀ p, p = father → divine p) ∧ ¬ (∀ p, paternal p → divine p) := ⟨fun _ e => e ▸ divinePerson,fun r => humanFather.2 (r _ humanFather.1)⟩

/-- ST I. 31.3, ad 3 Why descent under only fails. -/
theorem restriction_of_creators_to_divinity_does_not_descend_under_only_to_one_person
    (Kind : Type)
    (father son : Kind)
    (divine creates : Kind → Prop)
    (exclusive : ∀ p, creates p → divine p)
    (participants : creates father ∧ creates son ∧ son ≠ father)
    : (divine father ∧ divine son) ∧ ¬ (∀ p, creates p → p = father) := ⟨⟨exclusive _ participants.1,exclusive _ participants.2.1⟩,fun t => participants.2.2 (t _ participants.2.1)⟩

end Aquinas.Prima
