/-! Arguments from Suárez, Disputation 5. Section and paragraph numbers follow Vetera Novis. -/

namespace Suarez

/-- DM 5.1 §§3–6. Suppose two things had numerically the same individual being. They would then be
    identical. Suárez infers that whatever can exist directly is individual. A common nature may
    still exist in its individual instances. -/
theorem immediate_existence_is_individual
    {α : Type u}
    (immediatelyPossible : α → Prop)
    (realizedAs : α → α → Prop)
    (determinate : ∀ x, immediatelyPossible x → ∃ y, realizedAs x y)
    (identityOfEntity : ∀ x y z, realizedAs x y → realizedAs x z → y = z)
    : ∀ x, immediatelyPossible x → ∃ y, realizedAs x y ∧ (∀ z, realizedAs x z → z = y) := by
  intro x h
  obtain ⟨y, hy⟩ := determinate _ h
  exact ⟨y, hy, fun z hz => identityOfEntity _ _ _ hz hy⟩

/-- DM 5.2 §§8–9, 13, 16–21. The account of what makes Peter this individual includes more than the
    description of his species. Both descriptions concern Peter himself. The distinction between a
    species and its individual instances also applies to finite immaterial substances. Suárez makes
    an exception for the divine nature. -/
theorem individual_difference
    {α : Type u} {β : Type v}
    (individualDescription kindDescription : α)
    (realBasis : α → β)
    (repeatable : α → Prop)
    (oneReality : realBasis individualDescription = realBasis kindDescription)
    (isNotRepeatable : ¬ repeatable individualDescription)
    (speciesCommon : repeatable kindDescription)
    : realBasis individualDescription = realBasis kindDescription ∧ individualDescription ≠ kindDescription := by
  exact ⟨oneReality, fun h => isNotRepeatable (h ▸ speciesCommon)⟩

/-- DM 5.2 §§21–22. Being this one belongs to Suárez’s account of the divine nature. A description
    preserving that feature cannot classify two distinct natures as instances of deity. The argument
    quantifies over natures. -/
theorem divine_nature_and_specific_community
    {α : Type u}
    (divineNature : α)
    (trulyDeity purportedSpecies : α → Prop)
    (necessarilyIndividual : ∀ n, trulyDeity n → n = divineNature)
    (preservesAccount : ∀ n, purportedSpecies n → trulyDeity n)
    : ¬ (∃ n m, purportedSpecies n ∧ purportedSpecies m ∧ n ≠ m) := by
  rintro ⟨n, m, hn, hm, different⟩
  exact different ((necessarilyIndividual _ (preservesAccount _ hn)).trans (necessarilyIndividual _ (preservesAccount _ hm)).symm)

/-- DM 5.3 §§16–18, 26–34. Dimensions can help identify an individual and locate its production. A
    particular size already has an individual bearer, however. Appealing to that size to constitute
    the bearer’s individuality would reverse the explanatory order. -/
theorem designated_matter
    {α : Type u}
    (dimensions subject : α)
    (presupposes constitutes indicates : α → α → Prop)
    (quantityDepends : presupposes dimensions subject)
    (constitutivePriority : ∀ x y, constitutes x y → ¬ presupposes x y)
    (evidenceOfIdentity : indicates dimensions subject)
    : indicates dimensions subject ∧ ¬ constitutes dimensions subject := by
  exact ⟨evidenceOfIdentity, fun h => constitutivePriority _ _ h quantityDepends⟩

/-- DM 5.4 §§4–7. The form of a material substance does most of the work in identifying it as an
    individual of its kind. Its matter also belongs to its intrinsic constitution. A criterion based
    on form alone therefore omits part of what constitutes the whole. -/
theorem form_is_principal_but_partial
    {α : Type u}
    (form matter : α)
    (required explainedByForm : α → Prop)
    (materialWhole : required form ∧ required matter)
    (formRequired : explainedByForm form)
    (materialContribution : ¬ explainedByForm matter)
    : (∃ x, required x ∧ explainedByForm x) ∧ ¬ (∀ x, required x → explainedByForm x) := by
  exact ⟨⟨form, materialWhole.1, formRequired⟩, fun h => materialContribution (h _ materialWhole.2)⟩

/-- DM 5.5 §§2–6, 9–10. If existence is distinct from a nature, a particular nature must already be
    specified to explain why it receives this act of existence. If the two are identical in reality,
    existence supplies no further individuating item. What makes something an independently
    subsisting subject can distinguish subjects while presupposing individual natures. -/
theorem existence_presupposes_this_essence
    {α : Type u}
    (act essence : α)
    (presupposes constitutes : α → α → Prop)
    (distinctCase : act ≠ essence → presupposes act essence)
    (orderOfGround : ∀ x y, presupposes x y → ¬ constitutes x y)
    : ¬ (act ≠ essence ∧ constitutes act essence) := by
  intro h
  exact orderOfGround _ _ (distinctCase h.1) h.2

/-- DM 5.5 §§6–10. Suárez considers a theological hypothetical in which different personal subjects
    assume the very same individual human nature. If the subjects differ in how they subsist, the
    shared nature is insufficient for their numerical identity. -/
theorem subsistence_and_the_individual_nature
    {α : Type u} {β : Type v}
    (first second : α)
    (natureOf subsistenceOf : α → β)
    (assumedNature : natureOf first = natureOf second)
    (differentSubsistence : subsistenceOf first ≠ subsistenceOf second)
    : first ≠ second ∧ natureOf first = natureOf second := by
  exact ⟨fun h => differentSubsistence (congrArg subsistenceOf h), assumedNature⟩

/-- DM 5.6 §§2, 5, 14–16. A material composite has this matter and this form united in this particular
    way. Each is already individual. Their union figures in a full account of this whole, while the
    continued presence of its individual form can suffice for counting it as the same individual of
    its species. -/
theorem individual_constitution_of_a_composite
    {α : Type u}
    (matterOf formOf unionOf : α → α)
    (constitutedBy : α → α → α → α → Prop)
    (constitution : ∀ x, constitutedBy x (matterOf x) (formOf x) (unionOf x))
    (oneWhole : ∀ x y m f u, constitutedBy x m f u → constitutedBy y m f u → x = y)
    : ∀ x y, matterOf x = matterOf y → formOf x = formOf y → unionOf x = unionOf y → x = y := by
  intro x y hm hf hu
  have hx := constitution x
  rw [hm, hf, hu] at hx
  exact oneWhole _ _ _ _ _ hx (constitution y)

/-- DM 5.6 §§15–16. Suppose the same individual form persists. That suffices for counting the same
    individual of the species under Suárez’s criterion. Exact identity of the entire constitution
    also requires the same union of matter and form. The two identity judgments can therefore come
    apart. -/
theorem persistence_of_the_individual_form
    {α : Type u}
    (earlier later : α)
    (individuatingForm union : α → α)
    (sameIndividualOfSpecies sameEntireConstitution : α → α → Prop)
    (denomination : ∀ x y, individuatingForm x = individuatingForm y → sameIndividualOfSpecies x y)
    (unionRequired : ∀ x y, sameEntireConstitution x y → union x = union y)
    (formPersists : individuatingForm earlier = individuatingForm later)
    (unionVaries : union earlier ≠ union later)
    : sameIndividualOfSpecies earlier later ∧ ¬ sameEntireConstitution earlier later := by
  exact ⟨denomination _ _ formPersists, fun h => unionVaries (unionRequired _ _ h)⟩

/-- DM 5.7 §§3–5. A bearer helps explain how a particular feature is produced and how we identify it.
    The same bearer can have successive numerically distinct features of the same type. Specifying
    the bearer alone is therefore insufficient to individuate the feature, which has its own
    particular reality. -/
theorem accidental_forms_and_their_subject
    {α : Type u} {β : Type v}
    (first second : α)
    (bearerOf : α → β)
    (sameSubject : bearerOf first = bearerOf second)
    (distinctForms : first ≠ second)
    : ¬ (∀ x y, bearerOf x = bearerOf y → x = y) := by
  intro individuates
  exact distinctForms (individuates _ _ sameSubject)

/-- DM 5.8 §§15–20, 23. One subject can have simultaneous states of representation of the same kind
    directed at different objects. The objects distinguish these states. In cases where a receptive
    capacity is already fully exercised, the subject’s capacity can itself rule out a duplicate. -/
theorem coexistence_of_accidents
    {α : Type u} {β : Type v}
    (first second : α)
    (objectOfState : α → β)
    (sameSubject simultaneous sameSpecies : α → α → Prop)
    (reception : sameSubject first second ∧ simultaneous first second ∧ sameSpecies first second)
    (differentObjects : objectOfState first ≠ objectOfState second)
    : ∃ x y, sameSubject x y ∧ simultaneous x y ∧ sameSpecies x y ∧ x ≠ y := by
  exact ⟨first, second, reception.1, reception.2.1, reception.2.2, fun h => differentObjects (congrArg objectOfState h)⟩

/-- DM 5.9 §§3–7. In the ordinary course of created causes, a feature produced after an earlier feature
    was destroyed is a new particular, even in the same bearer. The nonreturn premise concerns
    ordinary causal powers. Merely occurring at different times is insufficient for numerical
    distinctness. -/
theorem successive_accidents
    {α : Type u} {β : Type v}
    (oldForm newForm : α)
    (bearerOf : α → β)
    (survives : α → Prop)
    (sameBearer : bearerOf oldForm = bearerOf newForm)
    (naturallyLost : ¬ survives oldForm)
    (wouldReturn : oldForm = newForm → survives oldForm)
    : ∃ x y, bearerOf x = bearerOf y ∧ x ≠ y := by
  exact ⟨oldForm, newForm, sameBearer, fun h => naturallyLost (wouldReturn h)⟩

end Suarez
