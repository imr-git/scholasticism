import Scholasticism.Aquinas.MoralHatred

namespace Aquinas.TruthThatRevealsAFault

/-- I-II.29.5 arg. 1, s.c., co. The very same individual can count as
true and good among things, yet be unwelcome as a disclosure. The predicate
of repugnance concerns the disclosure and what it frustrates. -/
theorem a_disclosure_can_be_unwelcome_even_when_truth_and_goodness_range_over_the_same_things
    {P T : Type} (p : P) (report : T) (truth good : T → Prop)
    (obstructs repels : P → T → Prop) (convertible : ∀ t, truth t ↔ good t)
    (accurate : truth report) (cost : obstructs p report)
    (response : ∀ x t, obstructs x t → repels x t) :
    (∃ t, good t ∧ truth t ∧ repels p t) ∧ ¬ (∀ t, truth t → ¬ repels p t) := by
  obtain ⟨t, trueOf, opposed⟩ := Aquinas.MoralHatred.particular_truth_can_be_repugnant
    truth obstructs repels p report accurate cost response
  exact ⟨⟨t, (convertible t).mp trueOf, trueOf, opposed⟩, fun all => all t trueOf opposed⟩

/-- I-II.29.5 co. Compare the three wishes by their conditions of
fulfilment. Factivity entails that erasing the fact would exclude both
pieces of knowledge. Either person can remain ignorant while the other knows. -/
theorem wishing_the_fact_absent_and_wishing_either_knower_ignorant_have_different_conditions :
    (∀ actual own other : Prop, (own → actual) → (other → actual) →
      ¬ actual → ¬ own ∧ ¬ other) ∧
    (∃ actual own other : Prop, (own → actual) ∧ (other → actual) ∧ actual ∧ ¬ own ∧ other) ∧
    (∃ actual own other : Prop, (own → actual) ∧ (other → actual) ∧ actual ∧ own ∧ ¬ other) := by
  exact ⟨fun _ _ _ first second noFact => ⟨fun h => noFact (first h), fun h => noFact (second h)⟩,
    ⟨True, False, True, False.elim, id, trivial, id, trivial⟩,
    ⟨True, True, False, id, False.elim, trivial, trivial, id⟩⟩

/-- I-II.29.5 arg. 2, ad 2. A lasting natural inclination to knowledge
is compatible at every time with an incidental aversion to a disclosure
at a particular time. The illicit step distributes the inclination over
every fact under every circumstance. -/
theorem a_persistent_desire_to_know_can_coexist_with_resistance_to_a_particular_disclosure :
    ∃ (inclined : Nat → Prop) (welcomes : Nat → Bool → Prop),
      (∀ t, inclined t ∧ ∃ subject, welcomes t subject) ∧
      welcomes 0 false ∧ ¬ welcomes 1 false ∧ ¬ (∀ t subject, welcomes t subject) := by
  refine ⟨fun _ => True, fun t subject => t = 0 ∨ subject = true, ?_, Or.inl rfl, ?_, ?_⟩
  · exact fun _ => ⟨trivial, true, Or.inr rfl⟩
  · decide
  · intro h
    have impossible := h 1 false
    cases impossible <;> contradiction

/-- I-II.29.5 arg. 3, ad 3. Frankness indicates a willingness to disclose
what really happened. A preference for a candid informant on that score
can coexist with a wish that a particular disclosure never reach a witness. -/
theorem preferring_a_candid_speaker_does_not_entail_welcoming_every_disclosure :
    ∃ (candid preferred : Bool → Prop) (welcomes : Bool → Bool → Prop),
      (∃ s, candid s) ∧ (∀ s, candid s → preferred s) ∧
      (∃ s fact, candid s ∧ welcomes s fact) ∧
      (∃ s fact, preferred s ∧ candid s ∧ ¬ welcomes s fact) := by
  exact ⟨fun s => s = true, fun s => s = true, fun _ fact => fact = true,
    ⟨true, rfl⟩, fun _ h => h, ⟨true, true, rfl, rfl⟩, true, false, rfl, rfl, by decide⟩

/-- I-II.29.5 arg. 3, Leonine VI p. 206. Its modal conclusion and the
apparatus's indicative alternative differ even when the actual situation
is admitted among the possible ones. -/
theorem absence_of_hatred_in_the_actual_case_does_not_make_hatred_impossible :
    (∀ (hates : Bool → Prop), (¬ ∃ w, hates w) → ¬ hates false) ∧
    (∃ hates : Bool → Prop, ¬ hates false ∧ ∃ w, hates w) := by
  exact ⟨fun _ noCase actual => noCase ⟨false, actual⟩,
    fun w => w = true, by decide, true, rfl⟩

end Aquinas.TruthThatRevealsAFault
