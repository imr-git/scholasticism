import Scholasticism.Aquinas.SourcesOfProphecy

namespace Aquinas.ModesOfPropheticKnowledge

/-- II-II.173.1, co.. Aquinas interprets the mirror of eternity as a received likeness through which a prophet can know something without beatific vision. -/
theorem a_representation_of_divine_knowledge_is_distinct_from_vision_of_the_divine_essence
    {P : Type}
    (receivesLikeness knowsThroughImage seesEssence : P → Prop)
    (prophet : P)
    (reception : receivesLikeness prophet)
    (awareness : ∀ p, receivesLikeness p → knowsThroughImage p)
    (distance : ¬ seesEssence prophet) :
    ∃ p, knowsThroughImage p ∧ ¬ seesEssence p := ⟨prophet, awareness prophet reception, distance⟩

/-- II-II.173.2, co.. The interpreter can receive light to judge an already available representation, as Joseph interprets Pharaoh’s dream. -/
theorem prophetic_judgment_can_interpret_an_image_received_by_another_person
    {P I : Type}
    (saw interprets : P → I → Prop)
    (receivedFreshImage : P → Prop)
    (dreamer interpreter : P)
    (dream : I)
    (imageReceived : saw dreamer dream)
    (interpretation : interprets interpreter dream)
    (noNewImage : ¬ receivedFreshImage interpreter) :
    saw dreamer dream ∧ ¬ (∀ p, interprets p dream → receivedFreshImage p) := ⟨imageReceived, fun h => noNewImage (h interpreter interpretation)⟩

/-- II-II.173.3, co.. Aquinas distinguishes the appearance of a visible sign perceived outwardly from absorption in an internal image. -/
theorem revelation_through_a_visible_sign_is_compatible_with_using_the_senses
    {E : Type}
    (externalSign sensed revelation : E → Prop)
    (vision : E)
    (appearance : externalSign vision)
    (manifestation : revelation vision)
    (outward : ∀ e, externalSign e → sensed e) :
    ¬ (∀ e, revelation e → ¬ sensed e) := fun h => h vision manifestation (outward vision appearance)

/-- II-II.173.4, co.. Under Aquinas’s instrumental account, one person may speak a sentence whose further divine intention the speaker does not grasp. -/
theorem uttering_a_significant_sentence_can_exceed_the_speakers_understanding
    {P S : Type}
    (utters grasps : P → S → Prop)
    (intendedMeaning : S → Prop)
    (speaker : P)
    (saying : S)
    (words : utters speaker saying)
    (deeperSense : intendedMeaning saying)
    (limitation : ¬ grasps speaker saying) :
    ¬ (∀ s, utters speaker s → intendedMeaning s → grasps speaker s) := fun h => limitation (h saying words deeperSense)

end Aquinas.ModesOfPropheticKnowledge
