import Aesop

namespace Suarez.Causes

/-- DM XXVI.1, §§3–5, 8–9. The effect cannot exceed what all its constituents together constitute
    or what the complete principal cause has the power to produce. A single instrument may
    contribute to something more perfect than itself. Particular chosen goals can also be
    inferior to what pursues them, though the rightly ordered ultimate end surpasses what is
    ordered to it. -/
theorem dm_26_01_perfection_of_cause_and_effect {α : Type u}
    (producesAsCompletePrincipalCause hasPowerAdequateToEffect surpasses contributesBeyondItsOwnPower canBeLessPerfect : α → α → Prop)
    (e total instrument : α)
    (adequacy : producesAsCompletePrincipalCause total e)
    (containment : producesAsCompletePrincipalCause total e → hasPowerAdequateToEffect total e)
    (limit : hasPowerAdequateToEffect total e → ¬ surpasses e total)
    (instrumental : contributesBeyondItsOwnPower instrument e)
    (elevation : contributesBeyondItsOwnPower instrument e → canBeLessPerfect instrument e) :
    ¬ surpasses e total ∧ canBeLessPerfect instrument e := by
  aesop

/-- DM XXVI.2, §§3–8, 13–15. If the effect depends on the cause, the cause has explanatory
    priority in that respect. Acting as a cause need not begin earlier in time. A form and the
    substance it constitutes can exist together, even though an agent may possess its productive
    power before exercising it. -/
theorem dm_26_02_causal_priority {α : Type u}
    (currentlyGivesFormTo dependsOnItsConstitutingForm priorAsGroundOfDependence simultaneousInTime temporallyPrior : α → α → Prop)
    (f e : α)
    (constitution : currentlyGivesFormTo f e)
    (dependence : currentlyGivesFormTo f e → dependsOnItsConstitutingForm e f)
    (priority : dependsOnItsConstitutingForm e f → priorAsGroundOfDependence f e)
    (simultaneous : currentlyGivesFormTo f e → simultaneousInTime f e)
    (time : simultaneousInTime f e → ¬ temporallyPrior f e) :
    priorAsGroundOfDependence f e ∧ ¬ temporallyPrior f e := by
  aesop

/-- DM XXVI.3, §§3–7, 9–13. An effect has a producer, and the producer acts for an end. Producing
    the effect and making it worth producing are therefore distinct causal roles even if one
    thing fills both. Several agents can also cooperate at different levels without there being
    several complete intrinsic forms of the same thing. -/
theorem dm_26_03_several_causes {α : Type u}
    (caused : α → Prop)
    (efficientlyProduces finalCauseOf : α → α → Prop)
    (actsFor : α → α → α → Prop)
    (e : α)
    (effect : caused e)
    (source : caused e → (∃ a, efficientlyProduces a e))
    (order : ∀ a, efficientlyProduces a e → (∃ g, actsFor a e g))
    (finality : ∀ a g, actsFor a e g → finalCauseOf g e) :
    ∃ a g, efficientlyProduces a e ∧ finalCauseOf g e := by
  obtain ⟨a, ha⟩ := source effect
  obtain ⟨g, hg⟩ := order a ha
  exact ⟨a, g, ha, finality a g hg⟩

/-- DM XXVI.4, §§9–14, 17–19. Two agents acting at the same level can each have enough power to
    produce the whole effect. In an ordinary shared action, each nevertheless contributes only
    part of its production. Suárez allows an extraordinary case of two complete causes acting
    through distinct actions. One and the same dependence cannot belong wholly and independently
    to both. -/
theorem dm_26_04_simultaneous_total_causes {α : Type u}
    (distinctAgentsAtSameLevel : α → α → Prop)
    (naturallyJointlyProduce sharedAction partialContributors independentlyCompleteCausesOfOneAction : α → α → α → Prop)
    (a b e : α)
    (coordinate : distinctAgentsAtSameLevel a b)
    (natural : naturallyJointlyProduce a b e → sharedAction a b e)
    (partial_action : distinctAgentsAtSameLevel a b ∧ sharedAction a b e → partialContributors a b e)
    (total : independentlyCompleteCausesOfOneAction a b e → ¬ sharedAction a b e) :
    naturallyJointlyProduce a b e → partialContributors a b e ∧ ¬ independentlyCompleteCausesOfOneAction a b e := by
  aesop

/-- DM XXVI.4, §§9–14, 17–19. Suárez allows, as a metaphysical possibility beyond ordinary
    nature, two distinct productive actions that each account fully for the same individual
    effect in their respective orders. The fact that the effect is numerically one therefore
    cannot by itself establish that there was only one action. -/
theorem dm_26_04_extraordinary_double_production {α : Type u}
    (totalDependence : α → α → α → Prop)
    (a b actA actB e : α)
    (first : totalDependence actA e a)
    (second : totalDependence actB e b)
    (coordinate : a ≠ b)
    (source : ∀ x y z, totalDependence x e y ∧ totalDependence x e z → y = z) :
    actA ≠ actB ∧ (∃ x, totalDependence x e a) ∧ (∃ y, totalDependence y e b) := by
  refine ⟨?_, ⟨actA, first⟩, ⟨actB, second⟩⟩
  intro h
  cases h
  exact coordinate (source actA a b ⟨first, second⟩)

/-- DM XXVI.5, §§14–19, 23–28. Suárez judges it more probable that the same individual effect
    could alternatively have been produced by numerically different agents. Which agent actually
    produces it depends on which power is exercised with divine cooperation. The conclusion
    concerns alternative possibilities for one effect. -/
theorem dm_26_05_alternative_total_causes {α : Type u}
    (canSupplyFullPerfection canActInAlternativeCircumstances couldProduceAlone : α → α → Prop)
    (a b e : α)
    (alternatives : canSupplyFullPerfection a e ∧ canSupplyFullPerfection b e)
    (circumstances : canActInAlternativeCircumstances a e ∧ canActInAlternativeCircumstances b e)
    (production : ∀ x, canSupplyFullPerfection x e ∧ canActInAlternativeCircumstances x e → couldProduceAlone x e)
    (distinct : a ≠ b) :
    ∃ x y, x ≠ y ∧ couldProduceAlone x e ∧ couldProduceAlone y e := by
  exact ⟨a, b, distinct, production a ⟨alternatives.1, circumstances.1⟩, production b ⟨alternatives.2, circumstances.2⟩⟩

/-- DM XXVI.6, §§2–7, 10–14. One power can produce several partial effects or produce different
    effects successively. A free agent can choose between contrary outcomes. The same recipient
    can acquire contrary forms successively, although incompatible forms cannot characterize it
    at once in the same respect. Each form supplies its own determinate character. -/
theorem dm_26_06_plurality_and_contraries {α : Type u}
    (freeToChooseOpposedOutcomes presentInSubjectAt : α → α → α → Prop)
    (canProduce contraries : α → α → Prop)
    (a p q s t : α)
    (liberty : freeToChooseOpposedOutcomes a p q)
    (options : freeToChooseOpposedOutcomes a p q → canProduce a p ∧ canProduce a q)
    (opposition : contraries p q)
    (incompatibility : contraries p q → ¬ (presentInSubjectAt p s t ∧ presentInSubjectAt q s t)) :
    canProduce a p ∧ canProduce a q ∧ ¬ (presentInSubjectAt p s t ∧ presentInSubjectAt q s t) := by
  aesop

end Suarez.Causes
