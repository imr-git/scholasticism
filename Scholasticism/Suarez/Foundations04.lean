/-! Arguments from Suárez, Disputation 4. Section and paragraph numbers follow Vetera Novis. -/

namespace Suarez

/-- DM 4.1 §§6–13, 15–19, 24–26. Adding a positive entity to make a thing one raises the same question
    about the entity just added. Suárez explains unity by a thing’s lack of internal division.
    Different things can each satisfy that condition even if the things themselves differ in
    perfection. -/
theorem unity_adds_indivision
    {α : Type u}
    (being divided one : α → Prop)
    (x y : α)
    (unit : ∀ t, one t ↔ being t ∧ ¬ divided t)
    (individuals : being x ∧ being y)
    (undivided : ¬ divided x ∧ ¬ divided y)
    (distinct : x ≠ y)
    : one x ∧ one y ∧ x ≠ y := by
  exact ⟨(unit _).mpr ⟨individuals.1, undivided.1⟩, (unit _).mpr ⟨individuals.2, undivided.2⟩, distinct⟩

/-- With a real-bearer condition, an absent undivided topic refutes unity as bare indivision. -/
theorem bare_indivision_fails_with_real_bearers
    {α : Type u} {being divided one : α → Prop} {absent : α}
    (realBearer : one absent → being absent)
    (emptyCase : ¬ being absent ∧ ¬ divided absent) :
    ¬ (∀ x, one x ↔ ¬ divided x) := by
  intro bare
  exact emptyCase.1 (realBearer ((bare absent).mpr emptyCase.2))

/-- For primitive predicates the sufficient condition for unity and its real-bearer condition
    can hold together even though one of the bearers called one is divided. -/
theorem unity_bearer_does_not_entail_indivision :
    ∃ being divided one : Option Bool → Prop,
      (∀ x, being x ∧ ¬ divided x → one x) ∧
      (∀ x, one x → being x) ∧
      (∃ x, ¬ being x ∧ ¬ divided x) ∧
      (∃ x, being x ∧ ¬ divided x ∧ one x) ∧
      (∃ x, one x ∧ divided x) := by
  let present : Option Bool → Prop := fun x => x ≠ none
  let divided : Option Bool → Prop := fun x => x = some true
  refine ⟨present, divided, present, (fun _ h => h.1), (fun _ h => h), ?_, ?_, ?_⟩
  · exact ⟨none, by decide, by decide⟩
  · exact ⟨some false, by decide, by decide, by decide⟩
  · exact ⟨some true, by decide, rfl⟩

/-- DM 4.2 §§6–10. To call something one is to say both that there is a real basis for the attribution
    and that it is undivided in the relevant respect. A bare negative description could also apply
    where there is nothing. The abstract noun “unity” retains the commitment to a real basis. -/
theorem one_signifies_undivided_being
    {α : Type u}
    (being divided one : α → Prop)
    (emptyCaseObject : α)
    (account : ∀ x, one x ↔ being x ∧ ¬ divided x)
    (emptyCase : ¬ being emptyCaseObject ∧ ¬ divided emptyCaseObject)
    : ¬ (∀ x, one x ↔ ¬ divided x) := by
  exact bare_indivision_fails_with_real_bearers
    (fun h => ((account emptyCaseObject).mp h).1) emptyCase

/-- DM 4.3 §§3–6, 10, 13–16. When parts have the connection required for a whole of their kind, a
    composite can count as one thing. Merely arranging several things for a common purpose gives a
    weaker sense in which they count as one. -/
theorem intrinsic_and_accidental_unity
    {α : Type u}
    (whole heap : α)
    (intrinsicallyComplete unified oneInItsOwnRight unifiedByArrangement : α → Prop)
    (criterion : ∀ x, oneInItsOwnRight x ↔ intrinsicallyComplete x ∧ unified x)
    (composite : intrinsicallyComplete whole ∧ unified whole)
    (collection : unifiedByArrangement heap ∧ ¬ unified heap)
    : oneInItsOwnRight whole ∧ ¬ oneInItsOwnRight heap := by
  exact ⟨(criterion _).mpr composite, fun h => collection.2 ((criterion _).mp h).2⟩

/-- DM 4.4 §§3–6. Each thing capable of existence in its own right counts as one insofar as it is
    undivided. A continuous whole can admit division while remaining actually undivided. Once
    divided, a collection can still count as one under a description that groups its members. -/
theorem convertibility_of_unity
    {α : Type u}
    (being divided one manyInPotency : α → Prop)
    (continuum : α)
    (beingUndivided : ∀ x, being x → ¬ divided x)
    (definitionOfOne : ∀ x, one x ↔ being x ∧ ¬ divided x)
    (continuity : being continuum ∧ manyInPotency continuum)
    : (∀ x, being x ↔ one x) ∧ (one continuum ∧ manyInPotency continuum) := by
  have convert : ∀ x, being x ↔ one x := fun x => ⟨fun h => (definitionOfOne x).mpr ⟨h, beingUndivided x h⟩, fun h => ((definitionOfOne x).mp h).1⟩
  exact ⟨convert, (convert _).mp continuity.1, continuity.2⟩

/-- DM 4.5 §§2–7. A heap and a genuinely unified whole count as one in different senses. There is a
    further issue about God and created things. If calling them one had exactly the same meaning in
    each case, the positive component of unity, being, would also have to apply in the same sense. A
    shared negation of division alone leaves this open. -/
theorem analogy_of_one
    {α : Type u}
    (god creature : α)
    (sameSenseOfOne sameSenseOfBeing commonNegation : α → α → Prop)
    (foundation : ∀ x y, sameSenseOfOne x y → sameSenseOfBeing x y)
    (analogy : ¬ sameSenseOfBeing god creature)
    (negationShared : commonNegation god creature)
    : commonNegation god creature ∧ ¬ sameSenseOfOne god creature := by
  exact ⟨negationShared, fun h => analogy (foundation _ _ h)⟩

/-- DM 4.6 §§1–4. A plurality consists of units. Describing the members as many treats them as actually
    divided. Describing something as one excludes division within it in the relevant respect. The
    same units can also provide a measure for counting the plurality. -/
theorem opposition_of_one_and_many
    {α : Type u}
    (one many divided : α → Prop)
    (constituent : α → α → Prop)
    (indivision : ∀ x, one x → ¬ divided x)
    (division : ∀ x, many x → divided x)
    (units : ∀ x, many x → ∃ y, constituent y x ∧ one y)
    : ∀ x, many x → ¬ one x ∧ (∃ y, constituent y x ∧ one y) := by
  intro x hx
  exact ⟨fun ho => indivision _ ho (division _ hx), units _ hx⟩

/-- DM 4.7 §§1–4. A plurality requires units, so units have priority in the order of being. To
    understand what “undivided” means we must grasp division, so the order in which we grasp the
    concepts can run the other way. -/
theorem priority_of_unity
    {α : Type u}
    (unity plurality division indivision : α)
    (presupposesInThings presupposesInThought ontologicallyPrior priorInUnderstanding : α → α → Prop)
    (unitsFirst : presupposesInThings plurality unity)
    (negationAfter : presupposesInThought indivision division)
    (realOrder : ∀ x y, presupposesInThings x y → ontologicallyPrior y x)
    (cognitiveOrder : ∀ x y, presupposesInThought x y → priorInUnderstanding y x)
    : ontologicallyPrior unity plurality ∧ priorInUnderstanding division indivision := by
  exact ⟨realOrder _ _ unitsFirst, cognitiveOrder _ _ negationAfter⟩

/-- DM 4.8 §§5–10. On Suárez’s stated readings, finite or infinite and one or many each classify
    everything under consideration. Finitude and infinity come first when the question concerns
    degrees of essential perfection. One and many come first when the question concerns unity. -/
theorem priority_among_divisions
    {α : Type u}
    (being finiteOrInfinite oneOrMany : α → Prop)
    (essentialDivision unityDivision beingAspect unityAspect : α)
    (directlyDetermines firstRelativeTo : α → α → Prop)
    (essentialScope : ∀ x, finiteOrInfinite x ↔ being x)
    (unityScope : ∀ x, oneOrMany x ↔ being x)
    (respects : directlyDetermines essentialDivision beingAspect ∧ directlyDetermines unityDivision unityAspect)
    (formality : ∀ x y, directlyDetermines x y → firstRelativeTo x y)
    : (∀ x, finiteOrInfinite x ↔ oneOrMany x) ∧ firstRelativeTo essentialDivision beingAspect ∧ firstRelativeTo unityDivision unityAspect := by
  exact ⟨fun x => (essentialScope x).trans (unityScope x).symm, formality _ _ respects.1, formality _ _ respects.2⟩

/-- DM 4.8 §§4–7. Restrict attention to what can exist in its own right. Finite and infinite exhaust
    grades of essential perfection. Simple and composite exhaust a second division when “many”
    includes potential parts. The divisions can thus cover precisely the same domain while answering
    different questions. -/
theorem equal_extent_from_exhaustive_alternatives
    {α : Type u}
    (realBeing finite composite : α → Prop)
    : ∀ x, ((realBeing x ∧ finite x) ∨ (realBeing x ∧ ¬ finite x)) ↔ ((realBeing x ∧ ¬ composite x) ∨ (realBeing x ∧ composite x)) := by
  intro x
  constructor
  · intro h
    have real := h.elim And.left And.left
    by_cases hc : composite x
    · exact Or.inr ⟨real, hc⟩
    · exact Or.inl ⟨real, hc⟩
  · intro h
    have real := h.elim And.left And.left
    by_cases hf : finite x
    · exact Or.inl ⟨real, hf⟩
    · exact Or.inr ⟨real, hf⟩

/-- DM 4.9 §§8–14. A body counts as quantitatively one in virtue of its quantity. That particular
    quantity can itself count as one, and an immaterial thing can be undivided. Unity therefore
    applies more broadly than being quantitatively one. -/
theorem transcendental_and_quantitative_unity
    {α : Type u}
    (spirit : α)
    (realBeing divided one quantitative material : α → Prop)
    (immaterialCase : realBeing spirit ∧ ¬ divided spirit ∧ ¬ material spirit)
    (transcendental : ∀ x, realBeing x → ¬ divided x → one x)
    (quantityRequiresBody : ∀ x, quantitative x → material x)
    : ∃ x, one x ∧ ¬ quantitative x := by
  exact ⟨spirit, transcendental _ immaterialCase.1 immaterialCase.2.1, fun h => immaterialCase.2.2 (quantityRequiresBody _ h)⟩

/-- DM 4.9 §§12–14. Sameness of kind and numerical unity answer different questions. Several numerically
    distinct individuals can satisfy one undivided account of their kind. Applying the idea of unity
    to both requires specifying the respect in which division is at issue. -/
theorem unity_at_different_levels
    {α : Type u} {β : Type v}
    (species individual : α)
    (formal numeric : β)
    (realUnder dividedUnder undividedEntityInRespect : α → β → Prop)
    (accounts : ∀ x r, undividedEntityInRespect x r ↔ realUnder x r ∧ ¬ dividedUnder x r)
    (undividedInKind : realUnder species formal ∧ ¬ dividedUnder species formal)
    (instancesSeveral : dividedUnder species numeric)
    (individualUnity : realUnder individual numeric ∧ ¬ dividedUnder individual numeric)
    : undividedEntityInRespect species formal ∧ ¬ undividedEntityInRespect species numeric ∧ undividedEntityInRespect individual numeric := by
  exact ⟨(accounts _ _).mpr undividedInKind, fun h => ((accounts _ _).mp h).2 instancesSeveral, (accounts _ _).mpr individualUnity⟩

end Suarez
