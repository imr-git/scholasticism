/-! Arguments from Suárez, Disputation 6. Section and paragraph numbers follow Vetera Novis. -/

namespace Suarez

/-- DM 6.1 §§8–14. Each individual has its own instance of its kind’s nature. Two individuals can
    resemble one another closely enough to fall under a common concept while each instance remains
    numerically distinct. -/
theorem formal_and_individual_unity
    {α : Type u} {β : Type v}
    (peter paul : α)
    (natureOf unityOfInstantiatedNature : α → β)
    (bearer : β → α)
    (distinctIndividuals : peter ≠ paul)
    (inItsBearer : ∀ x, bearer (natureOf x) = x)
    (unityFollowsNature : ∀ x y, unityOfInstantiatedNature x = unityOfInstantiatedNature y → natureOf x = natureOf y)
    : unityOfInstantiatedNature peter ≠ unityOfInstantiatedNature paul := by
  intro same
  have h := congrArg bearer (unityFollowsNature _ _ same)
  rw [inItsBearer, inItsBearer] at h
  exact distinctIndividuals h

/-- DM 6.2 §§10–14. Consider a nature as it exists in this individual. Both the individual and the
    realization of its nature are particular. A universal must be predicable of several individuals.
    Suárez locates that generality in the intellect’s way of considering the nature. -/
theorem universal_unity_requires_intellect
    {α : Type u}
    (priorToAbstraction numericallyOne formal predicableOfMany universal : α → Prop)
    (inventory : ∀ x, priorToAbstraction x → numericallyOne x ∨ formal x)
    (numericalUnityIsParticular : ∀ x, numericallyOne x → ¬ predicableOfMany x)
    (kindAsRealizedIsParticular : ∀ x, formal x → ¬ predicableOfMany x)
    (universality : ∀ x, universal x → predicableOfMany x)
    : ∀ x, universal x → ¬ priorToAbstraction x := by
  intro x hu hr
  exact ((inventory x hr).elim (numericalUnityIsParticular x) (kindAsRealizedIsParticular x)) (universality x hu)

/-- DM 6.3 §§3–5. If a nature itself excluded individual determination, its instances would inherit that
    exclusion. Humanity as it exists in Peter is determinate to Peter. The abstraction by which we
    leave out such determinations is therefore a feature of our conception. -/
theorem no_separate_unity_of_precision
    {α : Type u}
    (humanNature peter : α)
    (instantiates : α → α → Prop)
    (abstractByItsOwnNature abstractedFromIndividuals : α → Prop)
    (instantiation : instantiates peter humanNature)
    (inheritance : ∀ i n, instantiates i n → abstractByItsOwnNature n → abstractedFromIndividuals i)
    (contraction : ¬ abstractedFromIndividuals peter)
    : ¬ abstractByItsOwnNature humanNature := by
  exact fun h => contraction (inheritance _ _ instantiation h)

/-- DM 6.4 §§2–3, 6, 10–12. What belongs numerically to this individual cannot in that same respect
    belong to several. Leaving out individual determinations in thought yields a content applicable
    to many. The nature makes that application possible, and the thinker supplies the abstraction. -/
theorem aptitude_for_many
    {α : Type u}
    (nature : α)
    (abstracted grounded individuallyDeterminate hasGeneralApplication : α → Prop)
    (commonAccount : ∀ x, hasGeneralApplication x ↔ abstracted x ∧ grounded x)
    (individual : ∀ x, individuallyDeterminate x → ¬ abstracted x)
    (foundation : grounded nature)
    : (abstracted nature → hasGeneralApplication nature) ∧ (individuallyDeterminate nature → ¬ hasGeneralApplication nature) := by
  exact ⟨fun h => (commonAccount _).mpr ⟨h, foundation⟩, fun c h => individual _ c ((commonAccount _).mp h).1⟩

/-- DM 6.5 §§1–3. Peter and Paul can resemble one another before anyone compares them. A thinker can
    capture this resemblance in a single content predicable of both. Generality thus depends on an
    intellectual act whose basis lies in the individuals themselves. -/
theorem universal_from_real_similarity
    {α : Type u} {β : Type v}
    (peter paul : α)
    (humanity : β)
    (resembles : α → α → Prop)
    (abstractsAs : α → β → Prop)
    (predicableOf : β → α → Prop)
    (similarity : resembles peter paul)
    (abstraction : resembles peter paul → abstractsAs peter humanity ∧ abstractsAs paul humanity)
    (predication : ∀ x a, abstractsAs x a → predicableOf a x)
    : ∃ a, predicableOf a peter ∧ predicableOf a paul := by
  obtain ⟨hp, hq⟩ := abstraction similarity
  exact ⟨humanity, predication _ _ hp, predication _ _ hq⟩

/-- DM 6.6 §§6–12. A thinker can abstract a common content from just one instance. Explicitly relating
    the content to its instances requires a further act of comparison. A representation received by
    the intellect can help cause the act without itself carrying out either operation. -/
theorem abstraction_and_comparison
    {α : Type u}
    (directAct : α)
    (abstracts compares commonContent explicitRelation : α → Prop)
    (abstraction : ∀ a, abstracts a → commonContent a)
    (reflection : ∀ a, explicitRelation a → compares a)
    (directOnly : abstracts directAct ∧ ¬ compares directAct)
    : commonContent directAct ∧ ¬ explicitRelation directAct := by
  exact ⟨abstraction _ directOnly.1, fun h => directOnly.2 (reflection _ h)⟩

/-- DM 6.7 §§2–8. A bodily nature exists in particular bodies and has physical causes there. Its being
    predicable of many arises through intellectual comparison. We can accordingly think about a
    bodily nature quite generally and without specifying a time. This explains the qualified sense
    in which Suárez calls such contents eternal. -/
theorem nature_and_its_universality
    {α : Type u}
    (humanity relation : α)
    (realizedInAnIndividual bodily foundedOnComparison realRelation : α → Prop)
    (embodied : realizedInAnIndividual humanity)
    (body : realizedInAnIndividual humanity → bodily humanity)
    (comparison : foundedOnComparison relation)
    (mentalRelation : ∀ r, foundedOnComparison r → ¬ realRelation r)
    : bodily humanity ∧ ¬ realRelation relation := by
  exact ⟨body embodied, mentalRelation _ comparison⟩

/-- DM 6.8 §§2–8, 14. A general term can express what an individual is, an essential component that
    leaves its kind open, or one that specifies its kind. Beyond essence, a term can express a
    necessarily connected or a contingent feature. These are the five traditional roles of species,
    genus, difference, distinctive property and accident. Individuality adds no sixth way to
    predicate a universal. -/
theorem five_predicables
    {α : Type u}
    (u : α)
    (essential whole determinable necessary species genus difference property incidental : α → Prop)
    (wholeEssence : essential u → whole u → species u)
    (potentialPart : essential u → ¬ whole u → determinable u → genus u)
    (formalPart : essential u → ¬ whole u → ¬ determinable u → difference u)
    (concomitant : ¬ essential u → necessary u → property u)
    (separable : ¬ essential u → ¬ necessary u → incidental u)
    : species u ∨ genus u ∨ difference u ∨ property u ∨ incidental u := by
  by_cases he : essential u
  · by_cases hw : whole u
    · exact Or.inl (wholeEssence he hw)
    · by_cases hd : determinable u
      · exact Or.inr (Or.inl (potentialPart he hw hd))
      · exact Or.inr (Or.inr (Or.inl (formalPart he hw hd)))
  · by_cases hn : necessary u
    · exact Or.inr (Or.inr (Or.inr (Or.inl (concomitant he hn))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (separable he hn))))

/-- DM 6.9 §§8–12, 25. In a given individual, the more general feature and the determination specifying
    its kind have the same real basis. Their concepts differ because one leaves open what the other
    specifies. Comparing how the general feature is realized in a different animal introduces a
    different individual. -/
theorem genus_and_difference_in_one_nature
    {α : Type u} {β : Type v}
    (genericAspect differentialAspect : α)
    (ground : α → β)
    (indeterminate : α → Prop)
    (oneNature : ground genericAspect = ground differentialAspect)
    (determinable : indeterminate genericAspect)
    (determining : ¬ indeterminate differentialAspect)
    : genericAspect ≠ differentialAspect ∧ ground genericAspect = ground differentialAspect := by
  exact ⟨fun h => determining (h ▸ determinable), oneNature⟩

/-- DM 6.10 §§4–7. Humanity includes both what humans share with other animals and what differentiates
    them. Saying that humanity includes animality can therefore be correct. Describing animality
    while explicitly excluding the differentiating feature cannot express the whole nature. The same
    qualification limits predication between abstract terms for genus and difference. -/
theorem abstract_predication
    {α : Type u}
    (humanity animality rationality : α)
    (containsAspect : α → α → Prop)
    (genericPart : containsAspect humanity animality)
    (specificPart : containsAspect humanity rationality)
    (preciseGenus : ¬ containsAspect animality rationality)
    : containsAspect humanity animality ∧ humanity ≠ animality := by
  exact ⟨genericPart, fun h => preciseGenus (h ▸ specificPart)⟩

/-- DM 6.11 §§4–6. A genus leaves a specification open and a difference supplies it. Matter and form
    illustrate this pattern. Since we can also classify a finite immaterial nature in these terms,
    the distinction between genus and difference cannot always require physical matter. -/
theorem foundation_of_genus_and_difference
    {α : Type u}
    (angel : α)
    (finite hasMatter sharesGrade determinableByDifference : α → Prop)
    (immaterial : finite angel ∧ ¬ hasMatter angel)
    (commonGrade : sharesGrade angel)
    (conceptualComposition : ∀ x, finite x → sharesGrade x → determinableByDifference x)
    : ∃ x, determinableByDifference x ∧ ¬ hasMatter x := by
  exact ⟨angel, conceptualComposition _ immaterial.1 commonGrade, immaterial.2⟩

end Suarez
