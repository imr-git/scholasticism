import Scholasticism.Aquinas.ConcretePredication

namespace Aquinas.TheAuthorityForCallingChristCreated

/-- III.16.8 arg. 1 and ad 1. Understanding the Christmas preacher's
elliptical statement in the humanity preserves its affirmation. This
reading grants no warrant to read the same predicate of the deity. -/
theorem a_preachers_understood_qualification_can_be_true_while_a_second_reading_is_false
    {Respect : Type} (human divine : Respect) (created possible intended : Respect → Prop)
    (born : created human) (eternal : ¬ created divine) (alternative : possible divine)
    (implied : intended human) (context : ∀ r, intended r → r = human) :
    (∃ r, intended r ∧ created r) ∧ (∀ r, intended r → created r) ∧
    ¬ (∀ r, possible r → created r) := by
  have readings := Aquinas.ConcretePredication.qualification_removes_a_false_reading
    human divine possible created alternative born eternal
  exact ⟨⟨human, implied, readings.1⟩, fun r h => context r h ▸ born, readings.2⟩

/-- III.16.8 arg. 2, ad 2. The same bearer grounds the predicates of
both natures. The existential ground of personal predication does not
transfer either exclusive predicate into the other nature. -/
theorem a_single_person_can_bear_created_and_creator_through_distinct_natures
    {Person Nature : Type} (son : Person) (human divine : Nature)
    (created creator : Nature → Prop) (groundMade groundMaker : Person → Nature → Prop)
    (assumed : groundMade son human) (creative : groundMaker son divine)
    (createdOnly : ∀ n, created n → n = human) (creatorOnly : ∀ n, creator n → n = divine)
    (apart : divine ≠ human) :
    ((∃ n, groundMade son n) ∧ ¬ created divine) ∧
    ((∃ n, groundMaker son n) ∧ ¬ creator human) :=
  ⟨Aquinas.ConcretePredication.an_exclusive_property_does_not_pass_between_abstract_natures
    son human divine created groundMade assumed createdOnly apart,
   Aquinas.ConcretePredication.an_exclusive_property_does_not_pass_between_abstract_natures
    son divine human creator groundMaker creative creatorOnly (Ne.symm apart)⟩

/-- III.16.8 s.c. Ambrose treats the Son as the Word by whom creatures
are made. Making him an effect of his own creating word requires
self-production. Treating the divinity as partly creature would also
violate divine simplicity under the additional premise about composition. -/
theorem the_word_through_whom_creatures_are_made_cannot_undergo_his_own_making
    {Being : Type} (word : Being) (creature includesCreatedElement composite : Being → Prop)
    (makes : Being → Being → Prop) (agency : ∀ x, creature x → makes word x)
    (noSelfProduction : ∀ x, ¬ makes x x)
    (mixture : ∀ x, includesCreatedElement x → composite x) (simple : ¬ composite word) :
    ¬ creature word ∧ ¬ includesCreatedElement word :=
  ⟨fun h => noSelfProduction word (agency word h), fun h => simple (mixture word h)⟩

/-- III.16.8 arg. 3 and ad 3. Even when the soul ranks above the body,
the birth predicate can admit a unique understood respect and the creation
predicate can admit a second false reading. Rank does not decide that question. -/
theorem the_priority_of_soul_does_not_give_creation_the_same_scope_as_birth
    (bodyRank soulRank : Nat) (priority : bodyRank < soulRank) :
    ∃ (live born created : Bool → Prop),
      bodyRank < soulRank ∧ (∃ r, born r) ∧ (∀ r, born r → r = true) ∧
      created true ∧ ¬ (∀ r, live r → created r) := by
  exact ⟨fun _ => True, fun r => r = true, fun r => r = true,
    priority, ⟨true, rfl⟩, fun _ => id, rfl,
    fun all => Bool.noConfusion (all false trivial)⟩

end Aquinas.TheAuthorityForCallingChristCreated
