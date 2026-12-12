import Scholasticism.Aquinas.MoralSorrowEffects
import Scholasticism.Aquinas.MoralPassivity

namespace Aquinas.TheHeartTheBonesAndTheMotionOfLife

/-- The image of colour in the medium does not impart that colour to
the medium. The appetitive soul has a different relation to the body
it animates. The objection needs a universal premise about all
intentional reception, which the difference of roles defeats. -/
theorem receiving_a_colours_likeness_and_moving_ones_own_body_have_different_effects
    {S : Type} (medium soul : S) (receives naturallyMoves altered : S → Prop)
    (air : receives medium ∧ ¬ altered medium) (animate : receives soul ∧ naturallyMoves soul)
    (motor : ∀ s, receives s → naturallyMoves s → altered s) :
    (¬ altered medium ∧ altered soul) ∧ ¬ (∀ s, receives s → ¬ altered s) := by
  have effect := motor soul animate.1 animate.2
  exact ⟨⟨air.2,effect⟩,fun all => all soul animate.1 effect⟩

/-- The historical argument requires a bridge from the formal movement
of appetite to a material movement of the organism, and from opposition
to the outward vital movement to harm. Register these as hypotheses. -/
theorem sorrow_harms_the_organism_on_the_hypothesis_that_withdrawal_obstructs_its_vital_motion
    {E : Type} (p : E) (grieves withdraws obstructs affected vitalHarm : E → Prop)
    (grief : grieves p) (retreat : ∀ e, grieves e → withdraws e)
    (proportion : ∀ e, withdraws e → obstructs e) (opposition : ∀ e, obstructs e → vitalHarm e)
    (bodily : ∀ e, vitalHarm e → affected e) :
    (withdraws p ∧ obstructs p) ∧ (vitalHarm p ∧ affected p) := by
  have harm := MoralSorrowEffects.sorrow_and_vital_motion_in_aquinas_physiology
    grieves withdraws obstructs vitalHarm p grief retreat proportion opposition
  exact ⟨⟨retreat p grief,proportion p (retreat p grief)⟩,⟨harm,bodily p harm⟩⟩

/-- Change of the body accompanies proper passion. This common
feature leaves open whether a particular motion assists the organism,
opposes its kind of motion, or is harmful only by excess. -/
theorem a_shared_organic_condition_does_not_make_every_affection_equally_harmful
    {F E : Type} (will sense : F) (organic proper : F → Prop) (mind : ¬ organic will)
    (sensitive : organic sense) (rule : ∀ f, proper f → organic f)
    (joy grief : E) (changes : E → Prop) (harm : E → Nat) (both : changes joy ∧ changes grief)
    (comparison : harm joy < harm grief) :
    (organic sense ∧ ¬ proper will) ∧ ¬ (∀ x y, changes x → changes y → harm x = harm y) := by
  have basis := MoralPassivity.proper_passion_requires_an_organic_change organic proper will sense mind sensitive rule
  exact ⟨basis,fun all => (Nat.ne_of_lt comparison) (all joy grief both.1 both.2)⟩

/-- Following the vital movement and exceeding its measure are
compatible. A third case obstructs the movement as such. These
middle terms give two different explanations of bodily harm. -/
theorem agreeing_with_the_direction_of_life_is_compatible_with_harm_through_excess
    {E : Type} (due excessive inward : E) (outward exceeds impedes helps harms : E → Prop)
    (measured : outward due ∧ ¬ exceeds due) (tooMuch : outward excessive ∧ exceeds excessive)
    (reverse : impedes inward ∧ ¬ outward inward)
    (sustains : ∀ e, outward e → ¬ exceeds e → helps e)
    (excessHurts : ∀ e, exceeds e → harms e) (blockHurts : ∀ e, impedes e → harms e) :
    (helps due ∧ harms excessive ∧ harms inward) ∧ ¬ (∀ e, harms e → ¬ outward e) := by
  have excess := excessHurts excessive tooMuch.2
  exact ⟨⟨sustains due measured.1 measured.2,excess,blockHurts inward reverse.1⟩,
    fun all => all excessive excess tooMuch.1⟩

/-- Aquinas ranks sorrow above the retreat associated with fear and
despair by an additional premise concerning the stronger impression
of an evil present. A causal ordering alone would not supply the rank. -/
theorem a_ranking_by_present_impression_can_reverse_the_order_of_causal_priority
    {E : Type} (despair sorrow : E) (causes : E → E → Prop) (impression harm : E → Nat)
    (cause : causes despair sorrow) (present : impression despair < impression sorrow)
    (correspondence : ∀ a b, impression a < impression b → harm a < harm b) :
    (causes despair sorrow ∧ harm despair < harm sorrow) ∧
      ¬ (∀ a b, causes a b → harm b ≤ harm a) := by
  have greater := correspondence despair sorrow present
  exact ⟨⟨cause,greater⟩,fun all => (Nat.not_le_of_gt greater) (all despair sorrow cause)⟩

/-- The loss of the use of reason and the loss of life can have
different thresholds. An impairment of the higher power need not
already destroy the life of the subject that exercises it. -/
theorem a_disturbance_can_impair_the_use_of_reason_while_the_subject_remains_alive :
    ∃ disturbance rationalThreshold vitalThreshold : Nat,
      rationalThreshold ≤ disturbance ∧ disturbance < vitalThreshold ∧
      ¬ (∀ d, rationalThreshold ≤ d → vitalThreshold ≤ d) := by
  refine ⟨2,1,4,by decide,by decide,?_⟩
  intro all
  exact (by decide : ¬ (4 ≤ 2)) (all 2 (by decide))

/-- In the reply to the third objection, the absence of a desired
good can occasion an element of sorrow in fear or anger. Its role
in that mixed episode need not be credited to anger or fear alone. -/
theorem the_grief_mixed_with_another_passion_can_contribute_to_its_bodily_effect
    {E : Type} (episode : E) (angerOrFear lacksDesired includesGrief addedHarm : E → Prop)
    (mixed : angerOrFear episode ∧ lacksDesired episode)
    (loss : ∀ e, angerOrFear e → lacksDesired e → includesGrief e)
    (burden : ∀ e, includesGrief e → addedHarm e) :
    (angerOrFear episode ∧ includesGrief episode ∧ addedHarm episode) ∧
      ¬ (∀ e, angerOrFear e → ¬ includesGrief e) := by
  have grief := loss episode mixed.1 mixed.2
  exact ⟨⟨mixed.1,grief,burden episode grief⟩,fun all => all episode mixed.1 grief⟩

/-- Proverbs and Sirach attest harm. Keeping the harm from grief fixed
still admits models with opposed rankings for another affection.
Comparative priority needs an additional premise. -/
theorem attested_harm_to_life_does_not_by_itself_rank_grief_above_every_other_passion :
    ∃ grief lesser greater : Nat, 0 < grief ∧ 0 < lesser ∧ lesser < grief ∧ grief < greater := by
  exact ⟨2,1,3,by decide⟩

end Aquinas.TheHeartTheBonesAndTheMotionOfLife
