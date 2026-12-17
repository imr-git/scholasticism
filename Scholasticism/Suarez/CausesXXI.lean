import Aesop

namespace Suarez.Causes

/-- DM XXI.1, §§5–6, 13–15. A creature owes its existence to a source at every instant at which
    it exists. If this dependence continues, God must actively sustain it throughout its
    existence. Permission to continue on its own would leave that present dependence unexplained. -/
theorem dm_21_01_continuous_divine_influx {α : Type u}
    (created : α → Prop)
    (existsAt hasReceivedExistenceAt needsGodsCurrentSustainingAction permittedToContinueUnaidedAt : α → α → Prop)
    (x t : α)
    (creature : created x ∧ existsAt x t)
    (participation : created x ∧ existsAt x t → hasReceivedExistenceAt x t)
    (dependence : hasReceivedExistenceAt x t → needsGodsCurrentSustainingAction x t)
    (permission : permittedToContinueUnaidedAt x t → ¬ needsGodsCurrentSustainingAction x t) :
    needsGodsCurrentSustainingAction x t ∧ ¬ permittedToContinueUnaidedAt x t := by
  aesop

/-- DM XXI.2, §§3–8. If the same agent continues the same contribution under the same conditions
    of material dependence, producing a thing and sustaining it can be a single continuing
    action. A change of agent or of material support can give a real ground for distinguishing
    the later action. -/
theorem dm_21_02_continued_production {α : Type u}
    (sameAgent sameMaterialDependence oneContinuingCausalContribution sameRealAction diverseAgents : α → α → Prop)
    (production conservation : α)
    (continuity : sameAgent production conservation ∧ sameMaterialDependence production conservation)
    (influx : sameAgent production conservation ∧ sameMaterialDependence production conservation → oneContinuingCausalContribution production conservation)
    (act : oneContinuingCausalContribution production conservation → sameRealAction production conservation)
    (distinction : sameRealAction production conservation → ¬ diverseAgents production conservation) :
    sameRealAction production conservation ∧ ¬ diverseAgents production conservation := by
  aesop

/-- DM XXI.2, §§8–10. Suppose the original producer ceases to act, or the effect’s dependence on
    matter changes. The later sustaining action can then differ from the original production,
    even though both account for the existence of the very same thing. -/
theorem dm_21_02_change_of_conserver {α : Type u}
    (differentEfficientSource differentMaterialContribution distinctCausalActions producesBeingOf maintainsBeingOf : α → α → Prop)
    (givesAndSustainsSameExistence : α → α → α → Prop)
    (first later e : α)
    (difference : differentEfficientSource first later ∨ differentMaterialContribution first later)
    (distinction : differentEfficientSource first later ∨ differentMaterialContribution first later → distinctCausalActions first later)
    (continuation : producesBeingOf first e ∧ maintainsBeingOf later e)
    (terminus : producesBeingOf first e ∧ maintainsBeingOf later e → givesAndSustainsSameExistence first later e) :
    distinctCausalActions first later ∧ givesAndSustainsSameExistence first later e := by
  aesop

/-- DM XXI.3, §§2–6, 9–10, 14–19. A substance can outlast what generated it. Suárez argues that
    God sustains its existence as a substance. Some properties also survive the withdrawal of
    their producers. Light gives his counterexample to a general rule about properties. It
    depends on continuing illumination as well as on God. -/
theorem dm_21_03_created_conservers {α : Type u}
    (subsistsAfterWithdrawal needsContinuedActionOf dependsOnContinuedIllumination : α → α → Prop)
    (createdAccident conservedByGod : α → Prop)
    (substance generator light sun : α)
    (substantial : subsistsAfterWithdrawal substance generator)
    (criterion : ∀ x y, needsContinuedActionOf x y → ¬ subsistsAfterWithdrawal x y)
    (light_rule : dependsOnContinuedIllumination light sun)
    (illumination : dependsOnContinuedIllumination light sun → needsContinuedActionOf light sun)
    (divine : createdAccident light ∧ (createdAccident light → conservedByGod light)) :
    ¬ needsContinuedActionOf substance generator ∧ needsContinuedActionOf light sun ∧ conservedByGod light := by
  aesop

/-- DM XXI.3, §§4–10. A substance can persist after a producer of its own kind has ceased to act.
    Suárez also rules out a different kind of secondary agent as its direct sustainer simply in
    respect of its substantial existence. The conclusion singles out God’s productive role and
    leaves intact the substance’s dependence on matter and form. -/
theorem dm_21_03_substantial_conservation {α : Type u}
    (createdSubstance : α → Prop)
    (perSeConservesSubstance univocalSecondary equivocalSecondary : α → α → Prop)
    (x god : α)
    (substance : createdSubstance x)
    (first : createdSubstance x → perSeConservesSubstance god x)
    (alternatives : ∀ a, perSeConservesSubstance a x → a = god ∨ univocalSecondary a x ∨ equivocalSecondary a x)
    (univocal : ∀ a, univocalSecondary a x → ¬ perSeConservesSubstance a x)
    (equivocal : ∀ a, equivocalSecondary a x → ¬ perSeConservesSubstance a x) :
    perSeConservesSubstance god x ∧ (∀ a, perSeConservesSubstance a x → a = god) := by
  refine ⟨first substance, ?_⟩
  intro a ha
  rcases alternatives a ha with rfl | hu | he
  · rfl
  · exact (univocal a hu ha).elim
  · exact (equivocal a he ha).elim

end Suarez.Causes
