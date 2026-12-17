import Scholasticism.Aquinas.ContemplationAndItsActs

namespace Aquinas.TheActiveLife

/-- II-II.181.1, co.. Aquinas assigns the external operations of moral virtue to practical life by their end. -/
theorem virtues_ordering_outward_deeds_belong_to_active_life_in_their_own_work
    {A : Type}
    (orderedByMoralVirtue outwardWork belongsToActiveLife : A → Prop)
    (duty : A)
    (virtue : orderedByMoralVirtue duty)
    (effect : ∀ a, orderedByMoralVirtue a → outwardWork a)
    (classification : ∀ a, outwardWork a → belongsToActiveLife a) :
    belongsToActiveLife duty := classification duty (effect duty virtue)

/-- II-II.181.2, co.. Prudence belongs to cognition but directs an outward action, which distinguishes its operation from consideration resting in truth. -/
theorem right_practical_counsel_takes_its_classification_from_the_action_it_directs
    {C A : Type}
    (directs : C → A → Prop)
    (outward : A → Prop)
    (practical : C → Prop)
    (counsel : C)
    (deed : A)
    (direction : directs counsel deed)
    (actOfLife : outward deed)
    (endRule : ∀ c a, directs c a → outward a → practical c) :
    practical counsel := endRule counsel deed direction actOfLife

/-- II-II.181.3, co.. Aquinas distinguishes the truth contemplated by a teacher from the outward act of communicating it to a learner. -/
theorem teaching_can_have_a_contemplative_subject_and_an_active_addressee
    {S T H : Type}
    (expresses : S → T → Prop)
    (addresses : S → H → Prop)
    (contemplativeTruth : T → Prop)
    (teaching : S)
    (truth : T)
    (learner : H)
    (content : expresses teaching truth)
    (objectOfStudy : contemplativeTruth truth)
    (communicativeAct : addresses teaching learner) :
    (∃ t, expresses teaching t ∧ contemplativeTruth t) ∧ ∃ h, addresses teaching h := ⟨⟨truth, content, objectOfStudy⟩, learner, communicativeAct⟩

/-- II-II.181.4, co.. Aquinas’s eschatological argument applies to acts of service essentially presupposing unrelieved need. -/
theorem ministry_to_a_remediable_need_ceases_where_that_need_has_ceased
    {T : Type}
    (unrelievedNeed relievesNeed : T → Prop)
    (fulfilled : T)
    (completion : ¬ unrelievedNeed fulfilled)
    (presupposition : ∀ t, relievesNeed t → unrelievedNeed t) :
    ¬ relievesNeed fulfilled := fun h => completion (presupposition fulfilled h)

end Aquinas.TheActiveLife
