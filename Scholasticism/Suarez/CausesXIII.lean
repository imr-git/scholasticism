import Aesop

namespace Suarez.Causes

/-- DM XIII.1, §§4–5, 8, 10–12. If one substance really becomes another, something must persist
    through the change. Suárez also assumes that the search for what underlies each candidate
    subject comes to an end. Together these premises yield a subject that requires no deeper
    material subject. He calls it prime matter. -/
theorem dm_13_01_first_subject {α : Type u}
    (subject underlies supports firstMatterOf : α → α → Prop)
    (change : α)
    (change_subject : ∃ x, subject x change)
    (termination : ∀ x, subject x change → (∃ y, underlies y change ∧ ¬ (∃ z, supports z y)))
    (first_subject : ∀ y, underlies y change ∧ ¬ (∃ z, supports z y) → firstMatterOf y change) :
    ∃ y, firstMatterOf y change := by
  obtain ⟨x, hx⟩ := change_subject
  obtain ⟨y, hy⟩ := termination x hx
  exact ⟨y, first_subject y hy⟩

/-- DM XIII.2, §§6–9. If two substances can change into each other, the matter available to each
    must be of the same kind. This gives terrestrial substances a common kind of matter. Their
    different substantial forms account for the differences between the complete substances. -/
theorem dm_13_02_one_kind_of_matter {α : Type u}
    (interconvertible materialKindOf : α → α → Prop)
    (a b : α)
    (convertible : interconvertible a b)
    (persistence : interconvertible a b → (∃ m, materialKindOf m a ∧ materialKindOf m b))
    (determination : ∀ m n x, materialKindOf m x ∧ materialKindOf n x → m = n) :
    ∀ m n, materialKindOf m a ∧ materialKindOf n b → m = n := by
  obtain ⟨k, ka, kb⟩ := persistence convertible
  intro m n h
  exact (determination m k a ⟨h.1, ka⟩).trans (determination k n b ⟨kb, h.2⟩)

/-- DM XIII.3, §§6–9, 13, 17–19, 23. Any complete body has a form that makes it a particular kind
    of substance. Prime matter can survive the loss of any such form. Consequently neither an
    element nor an underlying body with an invariable bodily form can play the role of prime
    matter. What persists is matter’s own nature as a subject of change. -/
theorem dm_13_03_incomplete_subject {α : Type u}
    (primeMatter completeBody alreadyHasPermanentBodilyForm : α → Prop)
    (permanentSubstantialForm : α → α → Prop)
    (m : α)
    (first_subject : primeMatter m)
    (no_permanent_form : primeMatter m → ¬ (∃ f, permanentSubstantialForm f m))
    (complete_body : completeBody m → (∃ f, permanentSubstantialForm f m))
    (generic_form : alreadyHasPermanentBodilyForm m → (∃ f, permanentSubstantialForm f m)) :
    ¬ completeBody m ∧ ¬ alreadyHasPermanentBodilyForm m := by
  aesop

/-- DM XIII.4, §§9, 13, 15–17. Generation requires matter already available to undergo change. It
    cannot account for the first material subject. Since that subject actually exists and owes
    its existence to God, Suárez concludes that it is created. It can remain dependent on its
    creator throughout every natural transformation. -/
theorem dm_13_04_matter_created {α : Type u}
    (reallyUnderliesChange actuallyExists generated producedByGod created : α → Prop)
    (priorSubject : α → α → Prop)
    (m : α)
    (first_subject : reallyUnderliesChange m ∧ ¬ (∃ y, priorSubject y m))
    (actual_subject : reallyUnderliesChange m → actuallyExists m)
    (generation : generated m → (∃ y, priorSubject y m))
    (contingency : actuallyExists m → producedByGod m)
    (production : producedByGod m → generated m ∨ created m) :
    actuallyExists m ∧ created m ∧ ¬ generated m := by
  aesop

/-- DM XIII.4, §§13, 15–17. When a natural substance comes into or goes out of existence, its
    matter survives the exchange of forms. Generating or destroying that very subject would
    exceed what such a natural change can do. Throughout the change, matter continues to depend
    on its creator. -/
theorem dm_13_04_natural_incorruptibility {α : Type u}
    (isNaturalSubstantialChange createdSubject dependsOnFirst : α → Prop)
    (exchangesFormsIn persistsThrough isNaturallyDestroyedIn : α → α → Prop)
    (m change : α)
    (change_of_form : isNaturalSubstantialChange change → exchangesFormsIn change m)
    (substratum : exchangesFormsIn change m → persistsThrough m change)
    (loss_of_subject : isNaturallyDestroyedIn m change → ¬ persistsThrough m change)
    (occurrence : isNaturalSubstantialChange change)
    (origin : createdSubject m → dependsOnFirst m)
    (created : createdSubject m) :
    persistsThrough m change ∧ ¬ isNaturallyDestroyedIn m change ∧ dependsOnFirst m := by
  aesop

/-- DM XIII.5, §§7, 9–14. Something must actually exist to receive a form. Calling prime matter
    pure potentiality describes its contribution to a substance. It supplies the capacity for a
    substantial form and contains no substantial form of its own. -/
theorem dm_13_05_pure_receptive_potency {α : Type u}
    (realSubject onlyReceivesForm actuallyExists contributesOnlyCapacityToReceiveForm : α → Prop)
    (intrinsicallyIncludesAct : α → α → Prop)
    (m : α)
    (matter : realSubject m ∧ onlyReceivesForm m)
    (reality : realSubject m → actuallyExists m)
    (receptivity : onlyReceivesForm m → ¬ (∃ f, intrinsicallyIncludesAct m f))
    (purity : contributesOnlyCapacityToReceiveForm m ↔ onlyReceivesForm m ∧ ¬ (∃ f, intrinsicallyIncludesAct m f)) :
    actuallyExists m ∧ contributesOnlyCapacityToReceiveForm m := by
  aesop

/-- DM XIII.6, §§1–4. A real material subject can itself be an object of knowledge. Humans
    normally infer its existence from change and understand it partly through what it lacks.
    Knowing matter completely would also require knowing the form that it is by nature capable of
    receiving. -/
theorem dm_13_06_knowledge_of_matter {α : Type u}
    (realSubject directlyKnowable inferredFromChanges canFormASpecificConceptOf fullyUnderstood understoodInRelationToForm : α → Prop)
    (m : α)
    (reality : realSubject m → directlyKnowable m)
    (matter : realSubject m)
    (inference : inferredFromChanges m → canFormASpecificConceptOf m)
    (experience : inferredFromChanges m)
    (comprehension : fullyUnderstood m → understoodInRelationToForm m)
    (limitation : ¬ understoodInRelationToForm m) :
    directlyKnowable m ∧ canFormASpecificConceptOf m ∧ ¬ fullyUnderstood m := by
  aesop

/-- DM XIII.7, §§3–5, 8–9. Matter supports a substantial change and the material form that
    results. The complete thing produced is the substance composed of matter and form. A rational
    soul also needs matter to give form to a body, although its own continued existence has a
    different explanation. -/
theorem dm_13_07_effects_of_matter {α : Type u}
    (inheresIn producedFromSubject isMaterialConstituentOf materiallyCauses : α → α → Prop)
    (m g f whole : α)
    (generation : inheresIn g m)
    (form : producedFromSubject f m)
    (composition : isMaterialConstituentOf m whole)
    (support : ∀ x, inheresIn x m ∨ producedFromSubject x m ∨ isMaterialConstituentOf m x → materiallyCauses m x) :
    materiallyCauses m g ∧ materiallyCauses m f ∧ materiallyCauses m whole := by
  aesop

/-- DM XIII.7, §§3–5, 8–9. A material form drawn from matter depends on that matter for coming to
    exist. The rational soul depends on matter in a more limited respect. It needs a body to
    exercise its role as that body’s form. The claim about forming a body therefore cannot
    establish dependence for the soul’s own existence. -/
theorem dm_13_07_soul_as_informing {α : Type u}
    (subsistsApartFrom informs producedFromSubject dependsForExistenceOn needsMatterToFormBody : α → α → Prop)
    (soul material m : α)
    (soul_rule : subsistsApartFrom soul m ∧ informs soul m)
    (form : producedFromSubject material m)
    (production : producedFromSubject material m → dependsForExistenceOn material m)
    (subsistence : subsistsApartFrom soul m → ¬ dependsForExistenceOn soul m)
    (information : informs soul m → needsMatterToFormBody soul m) :
    dependsForExistenceOn material m ∧ needsMatterToFormBody soul m ∧ ¬ dependsForExistenceOn soul m := by
  aesop

/-- DM XIII.8, §§4–10. If an incidental feature alone joined matter to a substantial form, the
    resulting unity would itself be incidental. Suárez concludes that actually existing matter
    receives the form through its own nature. Matter must be intimately present to the form, and
    quantity adds no universal requirement. -/
theorem dm_13_08_reception_by_essence {α : Type u}
    (receivesThroughItsOwnNature receivesThroughAnAddedProperty receivesThroughAnAdditionalMode accidentalUnion : α → α → Prop)
    (canLoseItsCapacityToReceive : α → Prop)
    (m f : α)
    (alternatives : receivesThroughItsOwnNature m f ∨ receivesThroughAnAddedProperty m f ∨ receivesThroughAnAdditionalMode m f)
    (accident_mediates : receivesThroughAnAddedProperty m f → accidentalUnion m f)
    (substantial : ¬ accidentalUnion m f)
    (mode_separable : receivesThroughAnAdditionalMode m f → canLoseItsCapacityToReceive m)
    (receptive_essence : ¬ canLoseItsCapacityToReceive m) :
    receivesThroughItsOwnNature m f := by
  aesop

/-- DM XIII.8, §§7–10. A subject may have the capacity to receive a form while doing nothing to
    constitute a particular substance. For matter actually to make that contribution, it must
    exist and be immediately united to the form it receives. -/
theorem dm_13_08_proximity_and_existence {α : Type u}
    (materiallyCauses actuallyReceives directlyPresentToForm : α → α → Prop)
    (actuallyExists : α → Prop)
    (m f : α)
    (exercise : materiallyCauses m f → actuallyReceives m f)
    (actuality : actuallyReceives m f → actuallyExists m)
    (inherence : actuallyReceives m f → directlyPresentToForm m f) :
    materiallyCauses m f → actuallyExists m ∧ directlyPresentToForm m f := by
  aesop

/-- DM XIII.9, §§5–10, 13, 15–16. During generation, matter receives the new form. Once the
    substance exists, the form continues to depend on its union with that matter. The same union
    can account for the composite, so the account leaves open the further dispute about how many
    distinct modes of union to recognize. -/
theorem dm_13_09_material_causality {α : Type u}
    (changeTakesPlaceIn servesAsMaterialSubjectOfChange : α → α → Prop)
    (unites composedFrom sustainsThrough constitutesThrough : α → α → α → Prop)
    (m f whole g u : α)
    (coming_to_be : changeTakesPlaceIn g m → servesAsMaterialSubjectOfChange m g)
    (generation : changeTakesPlaceIn g m)
    (constituted : unites u f m ∧ composedFrom whole f m)
    (union : unites u f m → sustainsThrough m f u)
    (whole_rule : composedFrom whole f m ∧ sustainsThrough m f u → constitutesThrough m whole u) :
    servesAsMaterialSubjectOfChange m g ∧ sustainsThrough m f u ∧ constitutesThrough m whole u := by
  aesop

/-- DM XIII.10, §§8–11. Suárez reasons by analogy from naturally extended bodies to the
    supposedly incorruptible heavenly bodies of his astronomy. If natural extension requires a
    material subject, the heavens too have matter and form. The inference leaves open the
    absolute possibility of an extended substance without material parts. -/
theorem dm_13_10_celestial_composition {α : Type u}
    (spatiallyExtendedByNature materialSubjectRequired : α → Prop)
    (constitutedFrom : α → α → α → Prop)
    (sky : α)
    (celestial_body : spatiallyExtendedByNature sky)
    (analogy : spatiallyExtendedByNature sky → materialSubjectRequired sky)
    (substantial_whole : materialSubjectRequired sky → (∃ m f, constitutedFrom sky m f)) :
    ∃ m f, constitutedFrom sky m f := by
  aesop

/-- DM XIII.11, §§8–14, 18, 23–26. Two portions of matter of the same kind should be capable of
    receiving the same alternative forms. If heavenly bodies cannot naturally undergo the
    transformations terrestrial bodies undergo, their matter may therefore differ in kind. Suárez
    regards the astronomical premise as probable and distinguishes it from the scriptural account
    of creation. -/
theorem dm_13_11_diversity_of_material_powers {α : Type u}
    (sameMaterialKind : α → α → Prop)
    (receivesAlternativeForm : α → Prop)
    (sky earth : α)
    (same_power : sameMaterialKind sky earth → receivesAlternativeForm earth → receivesAlternativeForm sky)
    (elementary : receivesAlternativeForm earth)
    (incorruptible : ¬ receivesAlternativeForm sky) :
    ¬ sameMaterialKind sky earth := by
  aesop

/-- DM XIII.12, §§3–6. Within the preceding astronomical hypothesis, Suárez ranks a capacity to
    receive a more perfect, inseparable form above a capacity open even to the least perfect
    form. The comparison depends on the kind of fulfillment available to the matter. A larger
    range of alternatives alone does not determine its rank. -/
theorem dm_13_12_perfection_of_matter {α : Type u}
    (receivesMorePerfectInseparableForm capacityAlsoForLeastPerfectForm : α → Prop)
    (hasHigherRankedReceptiveCapacity morePerfectMatter : α → α → Prop)
    (sky earth : α)
    (celestial : receivesMorePerfectInseparableForm sky)
    (elementary : capacityAlsoForLeastPerfectForm earth)
    (rank : receivesMorePerfectInseparableForm sky ∧ capacityAlsoForLeastPerfectForm earth → hasHigherRankedReceptiveCapacity sky earth)
    (measure : hasHigherRankedReceptiveCapacity sky earth → morePerfectMatter sky earth) :
    morePerfectMatter sky earth := by
  aesop

/-- DM XIII.13, §§1–3, 5–6. Creating a celestial body as a whole requires no material subject
    already available to God. Within the same creative action the form still depends on the
    matter it informs. Dependence within the created whole therefore gives no reason to classify
    the creation of the whole as generation from prior matter. -/
theorem dm_13_13_total_and_partial_creation {α : Type u}
    (presupposes producesFormIn materiallyDepends : α → α → Prop)
    (generation : α → Prop)
    (whole part m : α)
    (creation : ¬ (∃ x, presupposes whole x))
    (generation_rule : generation whole → (∃ x, presupposes whole x))
    (concreation : producesFormIn part m)
    (reception : producesFormIn part m → materiallyDepends part m) :
    ¬ generation whole ∧ materiallyDepends part m := by
  aesop

/-- DM XIII.14, §§8–11, 14–17. Matter would have to contribute something to the existence or
    activity of an incorporeal substance. Suárez argues that a complete spiritual substance needs
    no material subject to exist, to understand, or to change location. Its status as a creature
    alone supplies no reason to give it material parts. -/
theorem dm_13_14_incorporeal_substances {α : Type u}
    (completeCreatedSpirit : α → Prop)
    (naturalMaterialFunction substantialMatterOf : α → α → Prop)
    (spirit : α)
    (spiritual : completeCreatedSpirit spirit)
    (independence : completeCreatedSpirit spirit → ¬ (∃ m, naturalMaterialFunction m spirit))
    (teleology : ∀ m, substantialMatterOf m spirit → naturalMaterialFunction m spirit) :
    completeCreatedSpirit spirit ∧ ¬ (∃ m, substantialMatterOf m spirit) := by
  aesop

/-- DM XIII.14, §§14–16. For complete natural substances, Suárez connects material composition
    with a natural capacity for bodily dimensions. The argument uses both the exclusion of matter
    from spiritual substances and the bodily character of natural quantity. Different kinds of
    matter can still share this connection. -/
theorem dm_13_14_matter_and_connatural_quantity {α : Type u}
    (completeSubstance corporeal incorporeal materiallyComposite naturallyHasBodilyDimensions : α → Prop)
    (x : α)
    (division : completeSubstance x → corporeal x ∨ incorporeal x)
    (created : completeSubstance x)
    (spirit : incorporeal x → ¬ materiallyComposite x)
    (body : corporeal x ↔ naturallyHasBodilyDimensions x)
    (quantified_body : naturallyHasBodilyDimensions x → materiallyComposite x) :
    materiallyComposite x ↔ naturallyHasBodilyDimensions x := by
  aesop

end Suarez.Causes
