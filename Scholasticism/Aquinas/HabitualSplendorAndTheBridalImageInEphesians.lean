import Scholasticism.Aquinas.MoralVenialEffects
import Scholasticism.Aquinas.AdditionSubtractionAndDeliberateChoice

namespace Aquinas.HabitualSplendorAndTheBridalImageInEphesians

/-- I-II.89.1, arg. 1. The objection’s compressed bridegroom image speaks of separation. Caesarius’s sermon allows approach with difficulty or embarrassment and expressly excludes death of the soul from the enumerated faults. -/
theorem the_brides_difficult_approach_described_in_the_sermon_is_compatible_with_life_and_requires_a_further_premise_for_complete_separation
    {P : Type}
    (bride : P)
    (disfigured approaches dead excluded : P → Prop)
    (damage : disfigured bride)
    (difficultApproach : approaches bride)
    (alive : ¬ dead bride)
    (exclusion : ∀ p, excluded p → ¬ approaches p) :
    (disfigured bride ∧ ¬ dead bride ∧ ¬ excluded bride) ∧ ¬ (∀ p, disfigured p → excluded p) := by
  have n := fun h => exclusion _ h difficultApproach
  exact ⟨⟨damage,alive,n⟩,fun h => n (h _ damage)⟩

/-- I-II.89.1, ad 1. Aquinas construes separation in the stronger wording as the result of the grave offense for which the lesser acts prepared. -/
theorem a_preparatory_series_can_precede_complete_separation_when_an_additional_grave_choice_accounts_for_the_loss
    {A : Type}
    (preparation graveChoice : A)
    (retains separates : A → Prop)
    (disposes : A → A → Prop)
    (order : disposes preparation graveChoice)
    (initial : retains preparation)
    (incompatibility : ∀ a, retains a → ¬ separates a)
    (loss : separates graveChoice) :
    (disposes preparation graveChoice ∧ ¬ separates preparation ∧ separates graveChoice) ∧ preparation ≠ graveChoice := by
  have n := incompatibility _ initial
  exact ⟨⟨order,n,loss⟩,fun eq => n (eq.symm ▸ loss)⟩

/-- I-II.89.1, arg. 2. The objection uses disorder of act and affection as a sufficient condition. -/
theorem a_rule_associating_stain_with_every_disordered_act_without_further_condition_applies_equally_to_a_lesser_fault
    {A : Type}
    (lesser : A)
    (disordered stained : A → Prop)
    (fault : disordered lesser)
    (assumed : ∀ a, disordered a → stained a) :
    stained lesser := assumed _ fault

/-- I-II.89.1, ad 2. The reply contrasts a lesser act in a person retaining charity with the grave act destroying its habit. -/
theorem a_shared_disorder_in_the_act_is_consistent_with_different_effects_on_the_habit
    {A : Type}
    (light grave : A)
    (disordered retains : A → Prop)
    (acts : disordered light ∧ disordered grave)
    (habits : retains light ∧ ¬ retains grave) :
    (disordered light ∧ retains light) ∧ (disordered grave ∧ ¬ retains grave) ∧ light ≠ grave := ⟨⟨acts.1,habits.1⟩,⟨acts.2,habits.2⟩,fun eq => habits.2 (eq ▸ habits.1)⟩

/-- I-II.89.1, arg. 3. The third objection isolates contact while leaving its relation to the end unspecified. -/
theorem the_mere_affective_contact_with_a_temporal_thing_would_suffice_for_stain_if_every_such_contact_blocked_the_light
    {A : Type}
    (act : A)
    (contact blocks stain : A → Prop)
    (touch : contact act)
    (unqualified : ∀ a, contact a → blocks a)
    (loss : ∀ a, blocks a → stain a) :
    stain act := loss _ (unqualified _ touch)

/-- I-II.89.1, ad 3. The reply distinguishes attachment that supplants the divine end from attachment beneath it. -/
theorem a_created_good_touched_as_a_means_leaves_missing_the_final_attachment_needed_for_total_exclusion_of_light
    {A : Type}
    (act : A)
    (contact finalAim totalBlock : A → Prop)
    (touch : contact act)
    (underEnd : ¬ finalAim act)
    (obstruction : ∀ a, totalBlock a → finalAim a) :
    (contact act ∧ ¬ totalBlock act) ∧ ¬ (∀ a, contact a → totalBlock a) := by
  have n := fun h => underEnd (obstruction _ h)
  exact ⟨⟨touch,n⟩,fun h => n (h _ touch)⟩

/-- I-II.89.1, s. c.. The Master’s Magna on Ephesians and the ordinary interlinear gloss apply criminal to the stain. The Pauline text itself uses the image of the presented church. -/
theorem the_gloss_on_ephesians_and_its_criminal_reading_of_stain_excludes_a_lesser_fault_from_the_proper_predicate_but_does_not_identify_every_defect_with_crime
    {A : Type}
    (lesser : A)
    (blemish criminal faulty : A → Prop)
    (gloss : ∀ a, blemish a → criminal a)
    (limit : ¬ criminal lesser)
    (fault : faulty lesser) :
    (faulty lesser ∧ ¬ blemish lesser) ∧ ¬ (∀ a, faulty a → blemish a) := by
  have n := fun h => limit (gloss _ h)
  exact ⟨⟨fault,n⟩,fun h => n (h _ fault)⟩

/-- I-II.89.1, co.. Aquinas applies the distinction between current exercise and habitual splendor to distinguish a qualified use of stain from a lasting privation. -/
theorem the_qualified_stain_of_an_impeded_exercise_can_coexist_with_the_absence_of_a_persistent_stain
    {A : Type}
    (act : A)
    (venial impedes retains proper limitedStain : A → Prop)
    (caseOfFault : venial act)
    (effect : ∀ a, venial a → impedes a ∧ retains a)
    (enduring : ∀ a, proper a → ¬ retains a)
    (comparison : ∀ a, impedes a → limitedStain a) :
    (limitedStain act ∧ retains act ∧ ¬ proper act) ∧ ¬ (∀ a, limitedStain a → proper a) := by
  have h := Aquinas.MoralVenialEffects.venial_disorder_impedes_use_while_preserving_habitual_splendor venial impedes retains proper act caseOfFault effect enduring
  have q := comparison _ h.1
  exact ⟨⟨q,(effect _ caseOfFault).2,h.2⟩,fun all => h.2 (all _ q)⟩

end Aquinas.HabitualSplendorAndTheBridalImageInEphesians
