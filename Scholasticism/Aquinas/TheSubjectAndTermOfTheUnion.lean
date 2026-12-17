import Scholasticism.Aquinas.PersonalUnion
import Scholasticism.Aquinas.Names

namespace Aquinas.SubjectAndTerm

/-- III.2.7 arg.1, co., ad 1 explicitly refer back to the First Part on
    temporal names. In the model the divine state can stay one and the
    same while a true predicate of God has acquired a new correlative. -/
theorem a_new_attribution_of_union_does_not_entail_a_new_divine_state
    {Time : Type} (before after : Time) (creatureUnited godCalledUnited : Time → Prop)
    (divineState : Time → Time) (earlier : ¬ creatureUnited before)
    (later : creatureUnited after) (naming : ∀ t, godCalledUnited t ↔ creatureUnited t)
    (immutable : divineState before = divineState after) :
    ¬ (∀ x y, ¬ godCalledUnited x → godCalledUnited y → divineState x ≠ divineState y) := by
  obtain ⟨oldName, newName, oneState⟩ := Prima.temporal_predication_from_a_changed_correlative
    Time before after creatureUnited godCalledUnited divineState earlier later naming immutable
  exact fun every => every before after oldName newName oneState

/-- III.2.7 s.c. The argument from temporal inception is independent of
    the analysis of relations. Its universal theological premise applies
    to the union which begins, without giving the divine person a beginning. -/
theorem a_temporally_begun_union_and_an_uncreated_terminus_are_distinct
    {Entity : Type} (union son : Entity) (begins created : Entity → Prop)
    (inTime : begins union) (creation : ∀ x, begins x → created x)
    (eternal : ¬ created son) :
    created union ∧ union ≠ son := by
  have newBeing := creation union inTime
  exact ⟨newBeing, fun same => eternal (same ▸ newBeing)⟩

/-- III.2.7 arg.2 and ad 2. The real subject grounds created existence.
    In this application the terminus is the divine person, so being
    created does not pass to the terminus from the union or vice versa. -/
theorem the_uncreated_terminus_does_not_determine_the_created_status_of_its_relation
    {Side Relation : Type} (human divine : Side) (union : Relation)
    (changes createdSide : Side → Prop) (realOn : Relation → Side → Prop)
    (created : Relation → Prop) (term : Relation → Side) (endPoint : term union = divine)
    (humanChange : changes human) (immutable : ¬ changes divine)
    (ground : ∀ s, realOn union s ↔ changes s) (creature : createdSide human)
    (depends : ∀ r s, realOn r s → createdSide s → created r) (uncreated : ¬ createdSide divine) :
    created union ∧ ¬ (∀ r, created r ↔ createdSide (term r)) := by
  obtain ⟨_, _, actual⟩ := PersonalUnion.created_reality_of_the_union
    human divine union changes realOn createdSide created humanChange immutable ground creature depends
  exact ⟨actual, fun transfers => uncreated (endPoint ▸ (transfers union).mp actual)⟩

/-- III.2.7 arg.3 and ad 3. The union accounts for predicating Creator of
    the man insofar as the concrete title signifies the Word. Treating
    every ground of a predication as another instance of its predicate
    would make the union uncreated, against its real created existence. -/
theorem what_licenses_naming_the_man_creator_need_not_itself_be_a_creator
    {Entity : Type} (man union : Entity) (subjectOf : Entity → Entity)
    (isCreator created : Entity → Prop) (grounds : Entity → Entity → Prop)
    (named : isCreator (subjectOf man)) (ground : grounds union man)
    (unionCreated : created union) (incompatible : ∀ x, created x → ¬ isCreator x) :
    ¬ (∀ r x, grounds r x → isCreator (subjectOf x) → isCreator r) := by
  intro transfer
  exact incompatible union unionCreated (transfer union man ground named)

end Aquinas.SubjectAndTerm
