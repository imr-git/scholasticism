import Scholasticism.Aquinas.KnowledgeInChrist
import Scholasticism.Lombard.FullnessAndScopeOfWisdomArguments

namespace Aquinas.InfusedAndAcquiredKnowledge

/-- III.12.2 co., ad 1. Lombard III.13 distinguishes a teacher's initial
    possession of wisdom from its later manifestation and the progress of
    the hearers (SCTA pl-l3d13c1-d1e163, pl-l3d13c1-d1e166). Aquinas also
    assigns a proper operation to the agent intellect, as in III.9.4.
    The same object can consequently be known from the beginning by
    infusion, later disclosed, and newly acquired by natural abstraction.
    The early and later stages compare this one object across both habits. -/
theorem later_disclosure_and_new_abstraction_can_concern_an_object_already_known_by_infusion
    {Time Object Agent : Type} (early later : Time) (object : Object)
    (acquired infused disclosed : Time → Object → Prop)
    (firstInfusedLater potential understood : Object → Prop)
    (abstracts : Agent → Object → Prop) (agentPower : Agent → Prop)
    (hearersGain movedToPraise : Time → Prop)
    (fullInfusion : ∀ t x, infused t x)
    (newInfusion : ∀ x, firstInfusedLater x → ¬ infused early x)
    (earlierSilence : ¬ disclosed early object) (laterTeaching : disclosed later object)
    (fruit : ∀ t, disclosed t object → hearersGain t)
    (praise : ∀ t, hearersGain t → movedToPraise t)
    (retained : ∀ x, acquired early x → acquired later x)
    (novel : ¬ acquired early object) (sensible : potential object)
    (laterUnderstanding : understood object)
    (actualization : ∀ x, potential x → understood x → ∃ a, abstracts a x)
    (operation : ∀ a x, abstracts a x → agentPower a)
    (reception : ∀ a x, abstracts a x → acquired later x) :
    (∃ a, agentPower a ∧ abstracts a object) ∧
    ((∀ x, acquired early x → acquired later x) ∧
      ¬ acquired early object ∧ acquired later object) ∧
    (infused early object ∧ infused later object ∧ ¬ firstInfusedLater object) ∧
    (¬ disclosed early object ∧ disclosed later object ∧ hearersGain later ∧ movedToPraise later) ∧
    ¬ (∀ x, acquired later x → ¬ acquired early x → ¬ infused early x) := by
  obtain ⟨agent, power, acts, received⟩ :=
    Aquinas.KnowledgeInChrist.abstraction_supplies_an_acquired_intelligible
      object potential understood (acquired later) abstracts agentPower
      sensible laterUnderstanding actualization operation reception
  have disclosure :=
    Lombard.the_later_disclosure_of_wisdom_can_enrich_the_hearers_and_move_them_to_praise_without_first_enriching_the_teacher
      object early later (infused early) (disclosed later) firstInfusedLater
      (fun t => disclosed t object) hearersGain movedToPraise
      (fullInfusion early object) laterTeaching newInfusion earlierSilence laterTeaching fruit praise
  have initial := fullInfusion early object
  exact ⟨⟨agent, power, acts⟩, ⟨retained, novel, received⟩,
    ⟨initial, fullInfusion later object, disclosure.1.2⟩,
    ⟨disclosure.2.1.1, disclosure.2.1.2, disclosure.2.2⟩,
    fun rule => rule object received novel initial⟩

end Aquinas.InfusedAndAcquiredKnowledge
