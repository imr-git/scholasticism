import Scholasticism.Aquinas.MoralVirtuesInGlory
import Scholasticism.Aquinas.WhatRemainsInAnIntellectBetweenTwoActsOfUnderstanding
import Scholasticism.Aquinas.ReflectiveKnowledge

namespace Aquinas.TheLearnedPersonBetweenActsAndTheMemoryOfLazarus

/-- I-II.67.2 arg. 1 and ad 1. Paul's abolition of the partial mode can
be granted with a change in the use of knowledge. Persistence of a form
and a different mode of using it can hold together. -/
theorem what_paul_says_can_be_abolished_while_the_intelligible_form_is_retained
    {D : Type} (inIntellect bodily persists : D → Prop) (form image : D)
    (mental : inIntellect form) (organic : bodily image)
    (survival : ∀ d, inIntellect d → persists d) (loss : ∀ d, bodily d → ¬ persists d) :
    (persists form ∧ ¬ persists image) ∧ form ≠ image := by
  obtain ⟨kept, gone⟩ := MoralVirtuesInGlory.intelligible_form_survives_loss_of_bodily_images
    inIntellect bodily persists form image mental organic survival loss
  exact ⟨⟨kept, gone⟩, fun same => gone (same ▸ kept)⟩

/-- I-II.67.2 arg. 2 and ad 2. The effect of an illness on imagery places
no lower bound on the damage done to every other subject. The natural
numbers express the objection's ordering of bodily changes only. -/
theorem ordering_bodily_changes_does_not_force_loss_in_every_subject :
    ∃ (severity : Bool → Nat) (loses : Bool → Bool → Prop),
      severity false < severity true ∧ loses false false ∧ loses true false ∧
      ¬ loses true true ∧ ¬ (∀ a b s, severity a < severity b → loses a false → loses b s) := by
  refine ⟨fun death => if death then 2 else 1, fun _ subject => subject = false,
    by decide, rfl, rfl, Bool.noConfusion, ?_⟩
  intro all
  exact Bool.noConfusion (all false true true (by decide) rfl)

/-- I-II.67.2 s.c. Abraham appeals to remembrance of one's own life. The
a fortiori inference also requires the comparative metaphysical premise
that what is more stable persists whenever the less stable item does. -/
theorem the_remembrance_of_a_past_life_supports_a_fortiori_survival_only_with_a_stability_rule
    {K : Type} (particular universal : K) (survives : K → Prop) (firmer : K → K → Prop)
    (remembers : survives particular) (priority : firmer universal particular)
    (preserves : ∀ a b, firmer a b → survives b → survives a) :
    survives universal ∧ ¬ (∀ a, firmer a particular → ¬ survives a) := by
  have retained := preserves _ _ priority remembers
  exact ⟨retained, fun all => all universal priority retained⟩

/-- I-II.67.2 co. On the sensory-store hypothesis, discontinuing an act
excludes a retained intelligible form in the intellect. An aptitude for
receiving it afresh and the image's bodily destruction are consistent
with this hypothesis. Cajetan distinguishes this aptitude from retention. -/
theorem readiness_for_a_fresh_reception_is_consistent_with_loss_of_a_sensory_store
    {D : Type} (f : D) (present thought practised ready imageSurvives : D → Prop)
    (thesis : ∀ x, present x → thought x) (rest : ¬ thought f) (training : practised f)
    (acquires : ∀ x, practised x → ready x) (organicLoss : ¬ imageSurvives f) :
    (ready f ∧ ¬ present f ∧ ¬ imageSurvives f) ∧ ¬ (∀ x, ready x → present x) := by
  obtain ⟨⟨apt, absent⟩, distinction⟩ :=
    Prima.avicenna_distinguishes_a_sensory_store_from_a_readiness_to_receive_an_intelligible_form_again
      D f present thought practised ready thesis rest training acquires
  exact ⟨⟨apt, absent, organicLoss⟩, distinction⟩

/-- I-II.67.2 co. Aristotle's learned person can resume consideration.
Habitual knowledge between acts gives an instance refuting the assertion
that the form is in the possible intellect only during actual thought. -/
theorem a_learned_person_between_acts_refutes_retention_only_during_consideration
    {D : Type} (learnt retains considers canConsider : D → Prop) (f : D)
    (learning : learnt f) (between : ¬ considers f) (inIntellect : ∀ x, learnt x → retains x)
    (potency : ∀ x, retains x → canConsider x) :
    (retains f ∧ canConsider f ∧ ¬ considers f) ∧ ¬ (∀ x, retains x → considers x) := by
  have held := inIntellect _ learning
  exact ⟨⟨held, potency _ held, between⟩, fun only => between (only _ held)⟩

/-- I-II.67.2 arg. 3 and ad 3. A premise restricted to the embodied mode
does not require phantasms in the different mode of the separated soul. -/
theorem a_different_mode_of_exercise_defeats_the_unrestricted_phantasm_requirement
    {D M : Type} (f : D) (embodied separated : M) (retained : D → Prop)
    (knowable : D → M → Prop) (needsImage : M → Prop) (holds : retained f)
    (newMode : ∀ x, retained x → knowable x separated)
    (oldNeeds : needsImage embodied) (newFree : ¬ needsImage separated) :
    (knowable f separated ∧ embodied ≠ separated) ∧ ¬ (∀ m, knowable f m → needsImage m) := by
  have distinction := Prima.retained_species_support_knowledge_in_a_new_mode D M f embodied separated
    retained knowable needsImage holds newMode oldNeeds newFree
  exact ⟨distinction, fun all => newFree (all separated distinction.1)⟩

/-- I-II.67.2 co. On the rejected storage hypothesis, every store between acts resides in a bodily organ. Loss of every such store gives the opponent's conclusion, which fails once the intellect itself can retain a form. -/
theorem if_all_dormant_stores_are_bodily_none_survives_the_loss_of_every_organ
    {C : Type} (store sensory survives : C → Prop)
    (dies : ∀ s, sensory s → ¬ survives s) :
    ((∀ s, store s → sensory s) → ¬ ∃ s, store s ∧ survives s) ∧
      ((∃ s, store s ∧ survives s) → ¬ (∀ s, store s → sensory s)) := by
  have excludes (all : ∀ s, store s → sensory s) : ¬ ∃ s, store s ∧ survives s :=
    fun ⟨s, held, live⟩ => dies s (all s held) live
  exact ⟨excludes, fun witness all => excludes all witness⟩

end Aquinas.TheLearnedPersonBetweenActsAndTheMemoryOfLazarus
