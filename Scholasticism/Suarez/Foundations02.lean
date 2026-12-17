/-! Arguments from Suárez, Disputation 2. Section and paragraph numbers follow Vetera Novis. -/

namespace Suarez

/-- DM 2.1 §§1, 8–13. In one act of thought a person can consider both a substance and a particular
    feature simply as things that are. Such an act leaves their distinguishing characteristics open.
    Several thinkers, or one thinker on different occasions, can have distinct tokens of this kind
    of thought. -/
theorem one_formal_concept
    {α : Type u} {β : Type v}
    (act : α)
    (substance accident : β)
    (conceivesAsBeing : α → β → Prop)
    (thoughtOfOnlyOneCategory : α → Prop)
    (commonAct : conceivesAsBeing act substance ∧ conceivesAsBeing act accident)
    (excludesGeneralThought : ∀ a, thoughtOfOnlyOneCategory a → ¬ (conceivesAsBeing a substance ∧ conceivesAsBeing a accident))
    : ∃ a, conceivesAsBeing a substance ∧ conceivesAsBeing a accident ∧ ¬ thoughtOfOnlyOneCategory a := by
  exact ⟨act, commonAct.1, commonAct.2, fun h => excludesGeneralThought _ h commonAct⟩

/-- DM 2.1 §§9–12. Two acts of thought can be of the same type when they present the same aspect of
    their objects in the same way. The number of things that fall under the concept therefore need
    not determine the number of types of thought. -/
theorem unity_of_act_under_its_immediate_object
    {α : Type u} {β : Type v}
    (actOfBeing : α)
    (aspectOf typeOfAct : α → β)
    (beingAspect : β)
    (sameMode : α → α → Prop)
    (paradigm : aspectOf actOfBeing = beingAspect)
    (specification : ∀ a b, sameMode a b → aspectOf a = aspectOf b → typeOfAct a = typeOfAct b)
    : ∃ k, ∀ a, sameMode a actOfBeing → aspectOf a = beingAspect → typeOfAct a = k := by
  exact ⟨typeOfAct actOfBeing, fun a hm ha => specification _ _ hm (ha.trans paradigm.symm)⟩

/-- DM 2.2 §§8–9, 14–16, 20–22, 33–35. Suppose all things capable of existence have something in common.
    If a thinker can select that shared aspect as the content of a concept, one concept applies
    across categories. Its application to a substance and to a dependent feature can differ in
    character. The argument leaves open whether they share a genus. -/
theorem unity_of_objective_concept
    {α : Type u} {β : Type v}
    (beingAspect : β)
    (realBeing : α → Prop)
    (agreesIn fallsUnder : α → β → Prop)
    (commonRespect : ∀ x, realBeing x → agreesIn x beingAspect)
    (abstraction : ∀ a, (∀ x, realBeing x → agreesIn x a) → (∀ x, realBeing x → fallsUnder x a))
    : ∃ a, ∀ x, realBeing x → fallsUnder x a := by
  exact ⟨beingAspect, abstraction _ commonRespect⟩

/-- DM 2.2 §§8–10, 14–15, 21–22. A thinker can consider a substance as a being without taking it to be a
    feature. That rules out a conjunctive analysis requiring both. An explicitly disjunctive thought
    would present the alternatives, yet the thinker need not consider either distinguishing
    characteristic. Coextension alone does not settle which content the thinker grasps. -/
theorem immediate_object_is_prior_to_categorial_division
    {α : Type u} {β : Type v} {γ : Type w}
    (act : γ)
    (substance : α)
    (immediateObject : γ → β)
    (substanceAspect featureAspect : β)
    (fallsUnder : α → β → Prop)
    (explicitlyConsiders : γ → β → Prop)
    (hasConjunctiveContent explicitDisjunction : β → Prop)
    (isParticularFeature : α → Prop)
    (representation : fallsUnder substance (immediateObject act))
    (categoricalExclusion : ¬ isParticularFeature substance)
    (conjunctiveContent : ∀ conceptualContent, hasConjunctiveContent conceptualContent → ∀ x, fallsUnder x conceptualContent → isParticularFeature x)
    (disjunctiveContent : ∀ a, explicitDisjunction (immediateObject a) → explicitlyConsiders a substanceAspect ∧ explicitlyConsiders a featureAspect)
    (precision : ¬ explicitlyConsiders act featureAspect)
    : ∃ conceptualContent, conceptualContent = immediateObject act ∧ fallsUnder substance conceptualContent ∧ ¬ hasConjunctiveContent conceptualContent ∧ ¬ explicitDisjunction conceptualContent := by
  refine ⟨immediateObject act, rfl, representation, ?_, ?_⟩
  · exact fun h => categoricalExclusion (conjunctiveContent _ h _ representation)
  · exact fun h => precision (disjunctiveContent _ h).2

/-- DM 2.2 §§29–31. Suppose that every substance were material. Suárez takes seriously the suggestion
    that metaphysics would still be needed. His preferred reply assigns the study of all natures and
    their common features to physics on that hypothesis. Given his criterion for when a separate
    discipline is needed, physics would then suffice. -/
theorem material_only_hypothesis
    {α : Type u}
    (materialOnly separateScienceNeeded : Prop)
    (aspectOfBeing reachedByPhysics : α → Prop)
    (materialScope : materialOnly → ∀ x, aspectOfBeing x → reachedByPhysics x)
    (distinctNeed : separateScienceNeeded → ∃ x, aspectOfBeing x ∧ ¬ reachedByPhysics x)
    : materialOnly → ¬ separateScienceNeeded := by
  intro hm hs
  obtain ⟨x, hx, outside⟩ := distinctNeed hs
  exact outside (materialScope hm x hx)

/-- DM 2.3 §§7–11, 13–16. If being were a distinct constituent of a thing, that constituent would itself
    be something determinate. God supplies a second test. The common concept of being applies to
    God, while divine simplicity excludes distinct intrinsic constituents. Abstracting one aspect in
    thought consequently gives insufficient evidence for a distinction within the object. -/
theorem no_separate_constituent_of_being
    {α : Type u} {β : Type v}
    (god : α)
    (beingAspect divineAspect : β)
    (abstractsFrom : β → β → Prop)
    (reallyDistinctIn : α → β → β → Prop)
    (precision : abstractsFrom beingAspect divineAspect)
    (simplicity : ∀ a b, ¬ reallyDistinctIn god a b)
    : ¬ (∀ a b, abstractsFrom a b → reallyDistinctIn god a b) := by
  intro rule
  exact simplicity _ _ (rule _ _ precision)

/-- DM 2.5 §§5–10, 16–18. A feature that differentiates one kind from another, or specifies a way of
    being, is itself something if it is positive and real. Being therefore figures in the feature’s
    own account. Negative descriptions and classifications due solely to something external require
    separate arguments. -/
theorem being_in_every_positive_difference
    {α : Type u}
    (difference mode positive realDetermination includesBeing : α → Prop)
    (differences : ∀ x, difference x → positive x → realDetermination x)
    (modes : ∀ x, mode x → positive x → realDetermination x)
    (intrinsic : ∀ x, realDetermination x → includesBeing x)
    : ∀ x, (difference x ∨ mode x) → positive x → includesBeing x := by
  intro x kind hp
  exact intrinsic _ (kind.elim (fun h => differences _ h hp) (fun h => modes _ h hp))

/-- DM 2.6 §§3, 5–12. The concept of substance specifies a way of being that the broader concept leaves
    open. It applies to fewer things. A narrower extension is compatible with a simple concept.
    Treating the restriction as a further component wholly outside being would require that
    component itself to be nothing. -/
theorem contraction_by_more_express_conception
    {α : Type u}
    (substance being : α → Prop)
    (accident : α)
    (determination : ∀ x, substance x → being x)
    (otherMode : being accident ∧ ¬ substance accident)
    : (∀ x, substance x → being x) ∧ ¬ (∀ x, being x → substance x) := by
  exact ⟨determination, fun h => otherMode.2 (h _ otherMode.1)⟩

/-- DM 2.6 §§5–12. A positive difference wholly outside being would have to be both real and outside the
    range of what is. If every real difference falls within that range, no such difference can
    explain how a more specific concept restricts a general one. -/
theorem determination_without_an_external_difference
    {α : Type u}
    (positiveDifference realDetermination being : α → Prop)
    (expressesMorePrecisely : α → α → Prop)
    (substanceConcept beingConcept : α)
    (reality : ∀ d, positiveDifference d → realDetermination d)
    (transcendence : ∀ d, realDetermination d → being d)
    (determinateConception : expressesMorePrecisely substanceConcept beingConcept)
    : expressesMorePrecisely substanceConcept beingConcept ∧ ¬ (∃ d, positiveDifference d ∧ ¬ being d) := by
  refine ⟨determinateConception, ?_⟩
  rintro ⟨d, hd, outside⟩
  exact outside (transcendence _ (reality _ hd))

end Suarez
