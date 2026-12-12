import Scholasticism.Aquinas.MoralAngerEffects
import Scholasticism.Aquinas.WhatIntensifiesAngerAndHowItIsExpressed

namespace Aquinas.TheGuardedTongueAndTheFailureOfSpeech

/-- The subject who governs his tongue may still desire a disorderly revenge.
The second silent subject lacks the power to speak. Silence measures neither
the success of ruling desire nor the intactness of outward movement. -/
theorem restraining_the_tongue_and_losing_the_power_of_speech_can_have_the_same_visible_result
    {E : Type} (restrains disabled silent unruly : E → Prop) (guarded overwhelmed : E)
    (judgment : restrains guarded) (disturbance : disabled overwhelmed)
    (reason : ∀ e, restrains e → silent e) (organ : ∀ e, disabled e → silent e)
    (able : ¬ disabled guarded) (desire : unruly guarded) :
    (silent guarded ∧ silent overwhelmed ∧ guarded ≠ overwhelmed) ∧
    ¬ (∀ e, silent e → ¬ unruly e) ∧ ¬ (∀ e, silent e → disabled e) := by
  have pair := MoralAngerEffects.two_routes_to_silence restrains disabled silent guarded overwhelmed
    judgment disturbance reason organ able
  exact ⟨pair, fun h => h guarded pair.1 desire, fun h => able (h guarded pair.1)⟩

/-- The Matthean progression concerns instances where speech can take place.
An expression actually uttered implies an outward stage; the reverse universal
fails even in the presence of inward anger. -/
theorem matthews_progression_to_an_uttered_insult_leaves_room_for_an_unspoken_anger
    {E : Type} (silent finished : E) (inward expressive insult speechWorks : E → Prop)
    (source : ∀ x, expressive x → inward x) (utterance : ∀ x, insult x → expressive x)
    (unspoken : inward silent ∧ ¬ expressive silent) (completed : insult finished)
    (needs : ∀ x, expressive x → speechWorks x) (inhibited : ¬ speechWorks silent) :
    (speechWorks finished ∧ inward finished) ∧ (inward silent ∧ ¬ insult silent) ∧
    ¬ (∀ x, inward x → speechWorks x) := by
  have stages := WhatIntensifiesAngerAndHowItIsExpressed.the_completed_insult_includes_two_earlier_stages_without_making_every_inward_anger_an_insult
    silent finished inward expressive insult source utterance unspoken completed
  exact ⟨⟨needs finished stages.1.2.1, stages.1.1⟩, stages.2.1, fun h => inhibited (h silent unspoken.1)⟩

/-- Proverbs' missing guard supplies one premise. Executing an outburst requires
the further ability to speak. The second subject lacks the guard and that ability. -/
theorem the_absence_of_rational_restraint_is_insufficient_for_an_unruly_utterance
    {E : Type} (unguarded canSpeak outburst : E → Prop) (vocal mute : E)
    (loose : unguarded vocal ∧ canSpeak vocal) (bound : unguarded mute ∧ ¬ canSpeak mute)
    (flow : ∀ e, unguarded e → canSpeak e → outburst e)
    (organ : ∀ e, outburst e → canSpeak e) :
    outburst vocal ∧ ¬ outburst mute ∧ ¬ (∀ e, unguarded e → outburst e) := by
  have hushed := fun h => bound.2 (organ mute h)
  exact ⟨flow vocal loose.1 loose.2, hushed, fun h => hushed (h mute bound.1)⟩

/-- Increasing disturbance need not increase speech monotonically. This is an
order of mechanisms, with illustrative thresholds, not a numerical pathology. -/
theorem loss_of_braking_and_loss_of_execution_can_give_silence_speech_and_silence_in_order :
    let guard := fun intensity : Nat => intensity < 1
    let mobile := fun intensity : Nat => intensity < 2
    let erupts := fun intensity : Nat => ¬ guard intensity ∧ mobile intensity
    (guard 0 ∧ mobile 0 ∧ ¬ erupts 0) ∧ (¬ guard 1 ∧ erupts 1) ∧
    (¬ guard 2 ∧ ¬ mobile 2 ∧ ¬ erupts 2) ∧ ¬ (∀ i j, i < j → erupts i → erupts j) := by
  dsimp
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  have impossible := h 1 2 (by decide) (by decide)
  omega

/-- Gregory's silent person may rehearse the quarrel and grow angrier. An increase
inwardly, while no words are uttered, prevents the inference from silence to peace. -/
theorem inward_anger_can_grow_during_silence_when_the_subject_rehearses_the_quarrel
    {E : Type} (silent broods : E → Prop) (before after : E → Nat) (e : E)
    (closed : silent e) (repeats : broods e) (rekindled : ∀ x, silent x → broods x → before x < after x) :
    before e < after e ∧ ¬ (∀ x, silent x → after x ≤ before x) := by
  have growth := rekindled e closed repeats
  exact ⟨growth, fun h => Nat.not_le_of_gt growth (h e closed)⟩

/-- The third reply includes outward immobility and, sometimes, death as more
extreme cases. The historical possibility does not make death follow from every
silent anger, and abundance of passion need not imply an actual utterance. -/
theorem extremity_of_disturbance_can_block_expression_without_making_every_silent_episode_fatal
    {E : Type} (full speaks immobile dies : E → Prop) (outcry still : E)
    (lesser : full outcry ∧ speaks outcry) (severe : full still ∧ immobile still ∧ ¬ dies still)
    (motor : ∀ e, immobile e → ¬ speaks e) :
    (full outcry ∧ speaks outcry) ∧ (full still ∧ ¬ speaks still) ∧
    ¬ (∀ e, full e → speaks e) ∧ ¬ (∀ e, immobile e → dies e) := by
  have quiet := motor still severe.2.1
  exact ⟨lesser, ⟨severe.1, quiet⟩, fun h => quiet (h still severe.1),
    fun h => severe.2.2 (h still severe.2.1)⟩

end Aquinas.TheGuardedTongueAndTheFailureOfSpeech
