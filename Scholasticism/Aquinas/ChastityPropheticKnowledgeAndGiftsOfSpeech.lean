import Scholasticism.Aquinas.ContinenceObedienceTheVowAndTheWholeOfferingDisputed
import Scholasticism.Aquinas.ClemencyAndMeekness
import Scholasticism.Aquinas.NatureOfProphecy
import Scholasticism.Aquinas.HonorTransmittedVirtueNamesAndTheScopeOfTemperance

namespace Aquinas.ChastityPropheticKnowledgeAndGiftsOfSpeech

/-- II-II.151, prologue. The prologue puts virginity under chastity. The example of Abraham in II–II.186.4 supplies a case of actual marital chastity with readiness for continence. Given that virginity requires actual abstinence, chastity cannot be restricted to virgins. -/
theorem the_inclusion_of_virginity_under_chastity_leaves_room_for_abrahams_conjugal_chastity
    {P : Type}
    (conjugal ready abstains chaste virgin : P → Prop)
    (abraham : P)
    (marriage : conjugal abraham)
    (habit : ready abraham)
    (life : ¬ abstains abraham)
    (marriedChastity : ∀ p, conjugal p → chaste p)
    (part : ∀ p, virgin p → chaste p)
    (bodily : ∀ p, virgin p → abstains p) :
    (∀ p, virgin p → chaste p) ∧ (chaste abraham ∧ ready abraham) ∧ ¬ (∀ p, chaste p → virgin p) := by
  have prior := Aquinas.ContinenceObedienceTheVowAndTheWholeOfferingDisputed.abrahams_conjugal_chastity_in_act_is_compatible_with_his_readiness_for_continence conjugal ready abstains abraham marriage habit life
  have chastity := marriedChastity _ prior.1
  exact ⟨part,⟨chastity,prior.2.1⟩,fun all => life (bodily _ (all _ chastity))⟩

/-- II-II.158, prologue. Anger stands opposite meekness and cruelty opposite clemency. The preceding article distinguished the passion within the person from the penalty imposed. A single moderated response may express both virtues while the named contrary for each remains distinguishable. -/
theorem different_vices_correspond_to_meekness_and_clemency_even_when_the_virtues_contribute_to_one_outcome
    {V O E F : Type}
    (object : V → O)
    (contributes : V → E → Prop)
    (meek clement : V)
    (result : E)
    (opposedVirtue : F → V)
    (angry cruel : F)
    (objects : object meek ≠ object clement)
    (compatible : contributes meek result ∧ contributes clement result)
    (first : opposedVirtue angry = meek)
    (second : opposedVirtue cruel = clement) :
    (∃ e, contributes meek e ∧ contributes clement e) ∧ angry ≠ cruel := by
  obtain ⟨e,hm,hc,unequal⟩ := Aquinas.ClemencyAndMeekness.meekness_and_clemency_can_contribute_to_a_common_outcome_by_different_routes object contributes meek clement result objects compatible
  exact ⟨⟨e,hm,hc⟩,fun eq => unequal (first.symm.trans ((congrArg opposedVirtue eq).trans second))⟩

/-- II-II.171, prologue. The prologue includes within the scope of prophetic light mysteries of faith and wisdom, discernment of spirits, and the direction of human acts. A spiritual influence now present can be open to divine light, and a course of conduct can be disclosed for guidance. The argument about time in article 3 excludes a restriction of all such disclosures to future events. -/
theorem the_prophetic_reach_of_discernment_and_guidance_exceeds_the_foretelling_of_future_events
    {P : Type}
    (present accessible revealed future discernment guidance : P → Prop)
    (influence counsel : P)
    (now : present influence)
    (times : ∀ p, present p → ¬ future p)
    (spiritual : discernment influence)
    (practical : guidance counsel)
    (scope : ∀ p, discernment p ∨ guidance p → accessible p)
    (light : ∀ p, accessible p → revealed p) :
    (revealed influence ∧ revealed counsel) ∧ ¬ (∀ p, revealed p → future p) := by
  have seen := scope influence (Or.inl spiritual)
  have direction := scope counsel (Or.inr practical)
  exact ⟨⟨light _ seen,light _ direction⟩,Aquinas.NatureOfProphecy.a_hidden_present_truth_can_fall_under_prophetic_disclosure present accessible revealed future influence now times seen light⟩

/-- II-II.176, prologue. Aquinas introduces the gift of tongues and the word of wisdom or knowledge under speech. A model of the distinction assigns a gift that communicates wisdom to the second branch and distinguishes it from tongues. It follows that the common heading alone cannot determine which gift a person is using. -/
theorem a_gift_of_communicating_wisdom_can_belong_to_speech_without_amounting_to_the_gift_of_tongues
    {G : Type}
    (tongues instruction speaking : G → Prop)
    (translation teaching : G)
    (languages : tongues translation)
    (doctrine : instruction teaching ∧ ¬ tongues teaching)
    (division : ∀ g, speaking g ↔ tongues g ∨ instruction g) :
    speaking translation ∧ speaking teaching ∧ ¬ (∀ g, speaking g → tongues g) := by
  have taught := (division teaching).2 (Or.inr doctrine.1)
  exact ⟨(division translation).2 (Or.inl languages),taught,fun all => doctrine.2 (all _ taught)⟩

/-- II-II.177, prologue. Paul distinguishes the word of wisdom from the word of knowledge. Placing both under instruction connects this verse with the preceding division. Their common exercise through speech leaves open whether a particular speaker also has the gift of tongues. -/
theorem pauls_word_of_science_and_word_of_wisdom_belong_to_teaching_speech_with_no_universal_inference_to_tongues
    {G : Type}
    (tongues instruction speaking : G → Prop)
    (language wisdom knowledge : G)
    (languages : tongues language)
    (words : instruction wisdom ∧ ¬ tongues wisdom)
    (science : instruction knowledge)
    (division : ∀ g, speaking g ↔ tongues g ∨ instruction g) :
    (speaking wisdom ∧ speaking knowledge) ∧ ¬ (∀ g, speaking g → tongues g) := by
  have previous := a_gift_of_communicating_wisdom_can_belong_to_speech_without_amounting_to_the_gift_of_tongues tongues instruction speaking language wisdom languages words division
  exact ⟨⟨previous.2.1,(division knowledge).2 (Or.inr science)⟩,previous.2.2⟩

end Aquinas.ChastityPropheticKnowledgeAndGiftsOfSpeech
