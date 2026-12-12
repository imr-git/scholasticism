import Scholasticism.Aquinas.KnowledgeDisputed
import Scholasticism.Lombard.WisdomAndConnectedVirtuesArguments

namespace Aquinas.TheCommonGiftOfKnowledgeAndTheCharismOfTeachingDisputed

/-- II-II.9.1 ad 2, with Sent. III.35 c.1. Augustine distinguishes the
learner's discernment from the joint competence of instruction and defense.
Aquinas then identifies the latter capacity with a grace distributed to some. -/
theorem the_common_gift_can_be_present_without_the_joint_teaching_and_defense_competence_of_the_special_charism
    {Person : Type} (believer teacher : Person)
    (saint strongFaith discerns teachingScience canInstruct canDefend publicCharism : Person → Prop)
    (sanctity : saint believer)
    (faith : strongFaith believer)
    (common : ∀ p, saint p → discerns p)
    (distribution : ¬ teachingScience believer)
    (expertise : ∀ p, teachingScience p ↔ canInstruct p ∧ canDefend p)
    (charismsCompetence : ∀ p, publicCharism p → teachingScience p)
    (entrusted : publicCharism teacher) :
    (discerns believer ∧ ¬ (canInstruct believer ∧ canDefend believer)) ∧
    ¬ (∀ p, saint p → publicCharism p) ∧
    (publicCharism teacher ∧ canInstruct teacher ∧ canDefend teacher) := by
  have distinction := Lombard.a_believer_may_know_what_to_believe_without_mastering_its_explanation_and_defense
    believer strongFaith discerns teachingScience canInstruct canDefend faith
    (common believer sanctity) distribution expertise
  have lacks : ¬ publicCharism believer := fun charism =>
    distinction.1.2.2 ((expertise believer).mp (charismsCompetence believer charism))
  have partialDistribution := Aquinas.KnowledgeDisputed.a_believer_without_augustines_science_would_refute_a_universal_gift_if_the_senses_coincided
    saint publicCharism believer sanctity lacks
  exact ⟨⟨distinction.1.2.1, distinction.1.2.2⟩, partialDistribution,
    entrusted, (expertise teacher).mp (charismsCompetence teacher entrusted)⟩

end Aquinas.TheCommonGiftOfKnowledgeAndTheCharismOfTeachingDisputed
