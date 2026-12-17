import Scholasticism.Aquinas.PrayerAsAMeansWithinProvidence

namespace Aquinas.Prima

/-- ST I. 24.1, arg. 1 The book in Sirach. -/
theorem identifying_a_normative_book_with_the_bare_eternal_election_fails_when_one_contains_commands
    (Kind : Type)
    (law election command : Kind)
    (recordsAction : Kind → Kind → Prop)
    (scripturalRule : recordsAction law command)
    (selectionOfPersons : ¬ recordsAction election command)
    : law ≠ election := fun same => selectionOfPersons (same ▸ scripturalRule)

/-- ST I. 24.1, arg. 2 The judicial book in Augustine. -/
theorem a_judicial_record_recalling_the_deeds_of_everyone_cannot_be_the_same_list_as_a_roll_with_selective_membership
    (Kind : Type)
    (person : Kind)
    (judged recalls entered : Kind → Prop)
    (summoned : judged person)
    (conscience : ∀ x, judged x → recalls x)
    (limit : ¬ entered person)
    : recalls person ∧ ¬ (∀ x, recalls x ↔ entered x) := ⟨conscience _ summoned,fun all => limit ((all _).mp (conscience _ summoned))⟩

/-- ST I. 24.1, arg. 3 What symmetry of names would require. -/
theorem a_book_of_death_follows_from_an_opposition_of_acts_only_if_the_naming_preserves_opposites
    (Kind : Type)
    (election rejection : Kind)
    (rollOfLife rollOfDeath : Kind → Prop)
    (opposite : Kind → Kind → Prop)
    (contrast : opposite election rejection)
    (transfer : ∀ x y, opposite x y → rollOfLife x → rollOfDeath y)
    (convention : ¬ rollOfDeath rejection)
    : ¬ rollOfLife election := fun h => convention (transfer _ _ contrast h)

/-- ST I. 24.1, s. c. The gloss on Psalm 68:29. -/
theorem a_person_known_as_chosen_for_life_falls_within_the_glosss_explanation_of_the_living_roll
    (Kind : Type)
    (chosenPerson mistaken : Kind)
    (elected knownAsChosen appearsToSelf enrolled : Kind → Prop)
    (choice : elected chosenPerson)
    (knowledge : ∀ x, elected x ↔ knownAsChosen x)
    (book : ∀ x, enrolled x ↔ knownAsChosen x)
    (belief : appearsToSelf mistaken)
    (error : ¬ elected mistaken)
    : enrolled chosenPerson ∧ ¬ (∀ x, appearsToSelf x → enrolled x) := by
  have h := enrollment_as_knowledge_of_those_elected Kind elected knownAsChosen enrolled knowledge book
  exact ⟨(h _).mpr choice,fun r => error ((h _).mp (r _ belief))⟩

/-- ST I. 24.1, co. Why the metaphor applies. -/
theorem the_analogy_of_a_conscript_roll_applies_to_remembered_selection_without_requiring_a_written_artifact
    (Kind : Type)
    (person : Kind)
    (predestined chosen retained enrolled physicalInk : Kind → Prop)
    (decree : predestined person)
    (preference : ∀ x, predestined x → chosen x)
    (memory : ∀ x, chosen x → retained x)
    (figure : ∀ x, retained x → enrolled x)
    (immaterial : ¬ physicalInk person)
    : enrolled person ∧ ¬ (∀ x, enrolled x → physicalInk x) := by
  have h := figure _ (memory _ (preference _ decree))
  exact ⟨h,fun r => immaterial (r _ h)⟩

/-- ST I. 24.1, ad 1 Roster, instructions, and history. -/
theorem a_single_book_name_can_apply_to_rules_deeds_and_persons_without_confusing_their_entries
    (Person Kind : Type)
    (person : Person)
    (act : Kind)
    (member : Person → Prop)
    (prescribed completed : Person → Kind → Prop)
    (office : member person)
    (norm : prescribed person act)
    (omission : ¬ completed person act)
    : member person ∧ prescribed person act ∧ ¬ (∀ x a, prescribed x a → completed x a) := ⟨office,norm,fun all => omission (all _ _ norm)⟩

/-- ST I. 24.1, ad 3 How the convention of enrollment works. -/
theorem a_register_of_accepted_candidates_can_exclude_rejected_candidates_without_registering_them_under_an_opposed_title
    (Kind : Type)
    (candidate : Kind)
    (chosen acceptedRecords rejectedRecords : Kind → Prop)
    (rejected : ¬ chosen candidate)
    (acceptance : ∀ x, acceptedRecords x → chosen x)
    (singleConvention : ∀ x, rejectedRecords x → acceptedRecords x)
    : ¬ acceptedRecords candidate ∧ ¬ rejectedRecords candidate := by
  have n : ¬ acceptedRecords candidate := fun h => rejected (acceptance _ h)
  exact ⟨n,fun h => n (singleConvention _ h)⟩

/-- ST I. 24.1, ad 4 A fourth reply to the contrary authority. -/
theorem one_divine_reality_can_be_considered_as_election_and_as_knowledge_of_that_election
    (Person Kind : Type)
    (election knownElection : Person)
    (divineReality : Kind)
    (designates : Person → Kind)
    (mentionsKnowledge : Person → Prop)
    (selection : designates election = divineReality)
    (knowing : designates knownElection = divineReality)
    (conceptOfBook : mentionsKnowledge knownElection)
    (conceptOfChoice : ¬ mentionsKnowledge election)
    : designates election = designates knownElection ∧ election ≠ knownElection := ⟨selection.trans knowing.symm,fun same => conceptOfChoice (same ▸ conceptOfBook)⟩

end Aquinas.Prima
