import Scholasticism.Aquinas.MoralSorrowCauses
import Scholasticism.Aquinas.TheWoundOfTheHeart

namespace Aquinas.ForceResistanceAndThePresentInjury

/-- In ad 1 the issue is which exercise of power brings this evil
into contact with its sufferer. The same capacity may be present on
two occasions although only one actually communicates the injury. -/
theorem a_standing_power_can_persist_without_yet_making_its_object_present
    {T : Type} (earlier later : T) (canHarm acts contact : T → Prop)
    (standing : canHarm earlier ∧ canHarm later) (idle : ¬ acts earlier)
    (exercise : acts later) (onlyByThisAgent : ∀ t, contact t → acts t)
    (effective : ∀ t, acts t → contact t) :
    (¬ contact earlier ∧ contact later) ∧ ¬ (∀ t, canHarm t → contact t) := by
  have absent : ¬ contact earlier := fun h => idle (onlyByThisAgent earlier h)
  exact ⟨⟨absent,effective later exercise⟩,fun all => absent (all earlier standing.1)⟩

/-- Aquinas combines the external production of the harmful contact
with the sufferer's contrary appetite. Reuse the privation analysis
of article 1 to exhibit the good lost in this encounter. -/
theorem an_agent_can_cause_grief_by_presenting_an_evil_that_deprives_the_sufferer_of_a_good
    {P G : Type} (p : P) (injury : G) (imposes present resists grieves fitting : P → G → Prop)
    (deprives : G → G → Prop) (act : imposes p injury) (opposed : resists p injury)
    (external : ∀ x e, imposes x e → present x e)
    (felt : ∀ x e, present x e → resists x e → grieves x e)
    (privation : ∀ x e, grieves x e → ∃ g, fitting x g ∧ deprives e g) :
    present p injury ∧ ∃ g, grieves p injury ∧ fitting p g ∧ deprives injury g := by
  have contact := external p injury act
  have pain := felt p injury contact opposed
  exact ⟨contact,MoralSorrowCauses.present_evil_as_object_lost_good_as_its_basis
    grieves deprives fitting p injury pain privation⟩

/-- Ad 2 rules out producing the injury if no relevant respect
allows the agent to prevail. This yields a local comparison of
powers even if an overall comparison goes the other way. -/
theorem inflicted_harm_requires_some_respect_in_which_the_agent_can_prevail
    {R : Type} (stronger : R → Prop) (harms greaterOverall : Prop)
    (injured : harms) (weakerOverall : ¬ greaterOverall)
    (limit : (∀ r, ¬ stronger r) → ¬ harms) :
    (∃ r, stronger r) ∧ ¬ (harms → greaterOverall) := by
  refine ⟨Classical.byContradiction ?_, fun general => weakerOverall (general injured)⟩
  intro none
  exact limit (fun r h => none ⟨r,h⟩) injured

/-- A finite countermodel to an inference from an overall ranking to
universal superiority. The first coordinate is an overall assessment,
the second the power actually engaged in this encounter. -/
theorem opposite_rankings_are_possible_for_overall_and_local_power :
    ∃ agent patient : Nat × Nat,
      agent.1 < patient.1 ∧ patient.2 < agent.2 ∧ ¬ (agent.2 < patient.2) := by
  exact ⟨(1,3),(2,1),by decide⟩

/-- Augustine distinguishes two seats of resistance. If the will
accepts an event for a good it safeguards, that particular ground
of inward grief ceases. Organic suffering can persist in the very
same event. The comparison comes from I-II.35.7. -/
theorem ending_resistance_of_the_will_can_leave_bodily_pain_in_the_same_event
    {P E : Type} (p : P) (accepted resisted : E)
    (forced opposes consents oppressionGrief : P → E → Prop)
    (bodily safeguards inwardJoy inwardGrief : E → Prop)
    (condition : ∀ x e, oppressionGrief x e → forced x e ∧ opposes x e)
    (wills : consents p accepted) (accord : ∀ x e, consents x e → ¬ opposes x e)
    (endures : bodily accepted ∧ safeguards accepted) (welcomes : ∀ e, safeguards e → inwardJoy e)
    (other : bodily resisted ∧ inwardGrief resisted) (external total : E → Nat)
    (compound : ∀ e, bodily e → inwardGrief e → external e < total e) :
    (¬ oppressionGrief p accepted ∧ bodily accepted ∧ inwardJoy accepted) ∧
      external resisted < total resisted := by
  have noGrief := MoralSorrowCauses.superior_power_causes_grief_under_resistance
    forced opposes consents oppressionGrief p accepted condition wills accord
  have comparison := TheWoundOfTheHeart.accepting_one_pain_to_avoid_another_allows_interior_joy_or_a_compounded_grief
    accepted resisted bodily safeguards inwardJoy inwardGrief endures welcomes other external total compound
  exact ⟨⟨noGrief,comparison.1⟩,comparison.2⟩

/-- A forced upward motion while a downward tendency endures, and a
natural upward motion after substantial change, have the same
direction. Violence requires opposition to the current inclination. -/
theorem the_direction_of_motion_alone_cannot_show_violence_after_a_change_of_nature
    {T : Type} (before after : T) (upward downwardInclination naturalUp violent : T → Prop)
    (first : upward before ∧ downwardInclination before)
    (changed : upward after ∧ naturalUp after)
    (contrary : ∀ t, upward t → downwardInclination t → violent t)
    (accord : ∀ t, naturalUp t → ¬ downwardInclination t)
    (violence : ∀ t, violent t → downwardInclination t) :
    (violent before ∧ ¬ violent after) ∧ ¬ (∀ t, upward t → violent t) := by
  have noViolence : ¬ violent after := fun h => accord after changed.2 (violence after h)
  exact ⟨⟨contrary before first.1 first.2,noViolence⟩,fun all => noViolence (all after changed.1)⟩

/-- Inability to repel the encounter can coexist with continued
resistance of appetite. Yielding in this external sense alone does
not establish the consent Aquinas places in the final conditional. -/
theorem an_injury_one_cannot_repel_may_still_encounter_resistance_of_appetite
    {E : Type} (injury : E) (cannotRepel present contrary consents grieves : E → Prop)
    (imposed : cannotRepel injury ∧ present injury) (opposed : contrary injury)
    (accord : ∀ e, consents e → ¬ contrary e) (felt : ∀ e, present e → contrary e → grieves e) :
    (grieves injury ∧ ¬ consents injury) ∧ ¬ (∀ e, cannotRepel e → consents e) := by
  have dissents : ¬ consents injury := fun h => accord injury h opposed
  exact ⟨⟨felt injury imposed.2 opposed,dissents⟩,fun all => dissents (all injury imposed.1)⟩

end Aquinas.ForceResistanceAndThePresentInjury
