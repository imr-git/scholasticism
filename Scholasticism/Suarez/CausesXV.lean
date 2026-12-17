import Aesop

namespace Suarez.Causes

/-- DM XV.1, §§5, 14–18. A body exists as a substance of a particular kind. Its matter can
    receive alternative forms, and its properties already presuppose an existing substance. An
    intrinsic principle must therefore account for its being this complete substance. The
    coordination of its activities gives Suárez further evidence for such a form. -/
theorem dm_15_01_substantial_completion {α : Type u}
    (completeBody fullyConstitutedByMatterAlone fullyConstitutedByProperties : α → Prop)
    (substantialFormOf : α → α → Prop)
    (body : α)
    (body_rule : completeBody body)
    (completion : completeBody body → fullyConstitutedByMatterAlone body ∨ fullyConstitutedByProperties body ∨ (∃ f, substantialFormOf f body))
    (potentiality : ¬ fullyConstitutedByMatterAlone body)
    (presupposition : ¬ fullyConstitutedByProperties body) :
    ∃ f, substantialFormOf f body := by
  aesop

/-- DM XV.2, §§10–17. A material form comes into existence through production in matter already
    available. Suárez calls this eduction. A rational soul can exist in its own right, so he
    argues that God creates it, even though matter can naturally receive it. In his celestial
    example, the form and its matter are created together. -/
theorem dm_15_02_eduction_and_creation {α : Type u}
    (producedIn dependsInBecoming producedFromMatter : α → α → Prop)
    (created : α → Prop)
    (f m soul : α)
    (material_origin : producedIn f m ∧ dependsInBecoming f m)
    (eduction : ∀ x, producedFromMatter x m ↔ producedIn x m ∧ dependsInBecoming x m)
    (soul_rule : ¬ dependsInBecoming soul m)
    (production : created soul ∨ producedFromMatter soul m) :
    producedFromMatter f m ∧ created soul ∧ ¬ producedFromMatter soul m := by
  aesop

/-- DM XV.3, §§4–11. A subject can be prior as something a process requires even if it does not
    exist earlier in time. Matter and the first form of an element may accordingly begin together
    through distinct actions. Suárez applies related, qualified senses of production from a
    subject to modes and to the union of soul and body. -/
theorem dm_15_03_natural_priority {α : Type u}
    (producedByDistinctAction dependsInBecoming priorByDependence producedFromMatter beginsAtSameTimeAs temporallyPrior : α → α → Prop)
    (m f : α)
    (actions : producedByDistinctAction f m ∧ dependsInBecoming f m)
    (dependence : dependsInBecoming f m → priorByDependence m f)
    (eduction : producedByDistinctAction f m ∧ priorByDependence m f → producedFromMatter f m)
    (first_instant : beginsAtSameTimeAs m f)
    (time : beginsAtSameTimeAs m f → ¬ temporallyPrior m f) :
    producedFromMatter f m ∧ ¬ temporallyPrior m f := by
  aesop

/-- DM XV.4, §§3–6. One process produces a substance by giving its matter a particular form. The
    form specifies what the process brings about, and the complete substance is its product taken
    as a whole. The form thus comes into being together with the composite. Suárez extends this
    distinction to the acquisition of properties. -/
theorem dm_15_04_formal_and_adequate_terminus {α : Type u}
    (producesForm producesTheComposite comesIntoBeingSeparatelyThrough : α → α → Prop)
    (unitesTo : α → α → α → Prop)
    (g f m whole : α)
    (dependence : producesForm g f → unitesTo g f m)
    (generation : producesForm g f)
    (whole_rule : unitesTo g f m → producesTheComposite g whole)
    (separate : comesIntoBeingSeparatelyThrough f g → ¬ unitesTo g f m) :
    producesTheComposite g whole ∧ ¬ comesIntoBeingSeparatelyThrough f g := by
  aesop

/-- DM XV.5, §§1–3. A substantial form counts as a substance in an incomplete sense. It is a
    simple constituent that makes matter into a substance of a particular kind. Matter receives
    this determination. An accidental form accounts for a feature of a substance that already
    exists. -/
theorem dm_15_05_substantial_form {α : Type u}
    (substantialAct merelyReceptive accidentalFormOf : α → α → Prop)
    (constitutesEssentially : α → α → α → Prop)
    (incompleteSubstance : α → Prop)
    (f m whole : α)
    (form : substantialAct f m ∧ constitutesEssentially f m whole)
    (distinction : substantialAct f m → incompleteSubstance f ∧ ¬ merelyReceptive f m)
    (accident : accidentalFormOf f whole → ¬ constitutesEssentially f m whole) :
    incompleteSubstance f ∧ ¬ merelyReceptive f m ∧ ¬ accidentalFormOf f whole := by
  aesop

/-- DM XV.6, §§2–7, 9–10. A form acts as a formal cause when it is united to suitably disposed
    matter. The soul illustrates the need for that condition. On Suárez’s account a separated
    rational soul exists, yet its mere existence does not suffice for it to constitute an actual
    living body. -/
theorem dm_15_06_union_as_formal_causality {α : Type u}
    (formallyCauses actuallyGivesFormTo unitedTo : α → α → Prop)
    (formExists : α → Prop)
    (f m : α)
    (exercise : formallyCauses f m ↔ actuallyGivesFormTo f m)
    (union : actuallyGivesFormTo f m ↔ unitedTo f m)
    (separated : formExists f ∧ ¬ unitedTo f m) :
    (formallyCauses f m ↔ unitedTo f m) ∧ formExists f ∧ ¬ formallyCauses f m := by
  aesop

/-- DM XV.7, §§2–5, 8–10. One union accounts both for matter’s having a particular form and for
    the existence of the resulting substance. The complete substance is the whole effect.
    Describing how its matter is determined gives a second description of the work of that union. -/
theorem dm_15_07_one_formal_union {α : Type u}
    (unites determinesMatterThroughUnion composedFrom constitutesThrough : α → α → α → Prop)
    (u f m whole : α)
    (union : unites u f m)
    (actuation : unites u f m → determinesMatterThroughUnion f m u)
    (composite : composedFrom whole m f)
    (constitution : determinesMatterThroughUnion f m u ∧ composedFrom whole m f → constitutesThrough f whole u) :
    ∃ v, determinesMatterThroughUnion f m v ∧ constitutesThrough f whole v := by
  exact ⟨u, actuation union, constitution ⟨actuation union, composite⟩⟩

/-- DM XV.8, §§7–9, 13, 17–21. Matter retains its own existence as a constituent when one form
    replaces another. Suárez favors the view that having some form is a necessary natural
    condition of matter’s existence. That requirement alone leaves open whether the form also
    actively sustains matter in existence. -/
theorem dm_15_08_natural_dependence_on_form {α : Type u}
    (canRemainAfterLoss suppliesExistenceAsAConstituent informedBy : α → α → Prop)
    (naturallyExists : α → Prop)
    (m f : α)
    (persistence : canRemainAfterLoss m f)
    (gift : suppliesExistenceAsAConstituent f m → ¬ canRemainAfterLoss m f)
    (natural_order : naturallyExists m → (∃ g, informedBy m g))
    (existence : naturallyExists m) :
    ¬ suppliesExistenceAsAConstituent f m ∧ (∃ g, informedBy m g) := by
  aesop

/-- DM XV.9, §§1, 3–7, 10. Matter has a reality distinct from form. If its need for a form is a
    natural condition that God can supply, God can sustain it separately. Material forms may
    likewise be preserved supernaturally. A rational soul has a natural capacity to exist
    separately. -/
theorem dm_15_09_separate_conservation {α : Type u}
    (distinctEntities godSuppliesNaturalDependence canSustainSeparately cannotPossiblyExistApart : α → α → Prop)
    (m f : α)
    (distinct : distinctEntities m f)
    (dependence : godSuppliesNaturalDependence m f)
    (preservation : distinctEntities m f ∧ godSuppliesNaturalDependence m f → canSustainSeparately m f)
    (necessary : cannotPossiblyExistApart m f → ¬ canSustainSeparately m f) :
    canSustainSeparately m f ∧ ¬ cannotPossiblyExistApart m f := by
  aesop

/-- DM XV.9, §§1, 3–7. For the rational soul, separate existence follows from its own nature. A
    material form or matter could exist separately only if God supplied a dependence normally met
    through union. This exception leaves their ordinary natural dependence in place. -/
theorem dm_15_09_distinct_modes_of_separation {α : Type u}
    (rationalSoul materialForm : α → Prop)
    (canExistApartByNature godCanSupplyNaturalDependence godCanSustainSeparately : α → α → Prop)
    (soul form matter : α)
    (immaterial : rationalSoul soul)
    (subsistence : rationalSoul soul → canExistApartByNature soul matter)
    (created_form : materialForm form ∧ godCanSupplyNaturalDependence form matter)
    (divine_power : godCanSupplyNaturalDependence form matter → godCanSustainSeparately form matter)
    (natural_need : materialForm form → ¬ canExistApartByNature form matter) :
    canExistApartByNature soul matter ∧ godCanSustainSeparately form matter ∧ ¬ canExistApartByNature form matter := by
  aesop

/-- DM XV.10, §§1, 19–26, 43–48, 58–60. A complete substantial form already makes a body a
    substance of a determinate kind. In the ordinary natural order, this excludes a second
    complete form in the same matter. Suárez allows parts with the same kind of form and leaves
    room for an extraordinary union through divine power. -/
theorem dm_15_10_unity_of_substantial_form {α : Type u}
    (naturalCompleteFormOf makesCompleteMemberOfKind : α → α → Prop)
    (f g m : α)
    (completion : naturalCompleteFormOf f m → makesCompleteMemberOfKind f m)
    (first : naturalCompleteFormOf f m)
    (exclusive : ∀ x, makesCompleteMemberOfKind f m ∧ naturalCompleteFormOf x m → x = f)
    (second : naturalCompleteFormOf g m) :
    g = f := by
  aesop

/-- DM XV.10, §§59–60. A second complete form has no naturally available subject in matter
    already constituted as a substance. Suárez nevertheless allows an extraordinary second union
    under the hypothesis of God’s absolute power. What nature precludes and what God could bring
    about are separate claims. -/
theorem dm_15_10_natural_and_extraordinary_union {α : Type u}
    (hasCompleteForm canNaturallyAddCompleteForm permitsDistinctExtraordinaryUnion canBeDivinelyUnited : α → α → Prop)
    (m f g : α)
    (actual : hasCompleteForm m f ∧ g ≠ f)
    (nature : hasCompleteForm m f ∧ g ≠ f → ¬ canNaturallyAddCompleteForm m g)
    (extraordinary : permitsDistinctExtraordinaryUnion m g)
    (divine : permitsDistinctExtraordinaryUnion m g → canBeDivinelyUnited m g) :
    ¬ canNaturallyAddCompleteForm m g ∧ canBeDivinelyUnited m g := by
  aesop

/-- DM XV.11, §§3–8, 12–18, 20–24. The complete essence describes what the whole substance is.
    Formal causation within nature requires a form that determines a distinct receptive subject.
    Neither the essence predicated of the whole nor its defining specific difference plays that
    role. Dividing a definition into genus and difference analyzes its content. -/
theorem dm_15_11_metaphysical_form {α : Type u}
    (physicallyInforms givesFormToDistinctSubject completeEssenceOf specificDifferenceOf : α → α → Prop)
    (nature difference thing : α)
    (physical : ∀ x, physicallyInforms x thing → givesFormToDistinctSubject x thing)
    (whole : completeEssenceOf nature thing ∧ ¬ givesFormToDistinctSubject nature thing)
    (logical : specificDifferenceOf difference thing ∧ ¬ givesFormToDistinctSubject difference thing) :
    ¬ physicallyInforms nature thing ∧ ¬ physicallyInforms difference thing := by
  aesop

/-- DM XV.11, §§20–24, 28. A species has a determinate complete essence. If each defining
    difference required a further defining difference without end, the definition could never
    specify that essence completely. The argument concerns essential differences within the
    definition of that species. -/
theorem dm_15_11_termination_of_essential_differences {α : Type u}
    (hasDeterminateEssence canHaveCompleteDefinition requiresEndlessDefiningDifferences : α → Prop)
    (species : α)
    (essence : hasDeterminateEssence species)
    (definition : hasDeterminateEssence species → canHaveCompleteDefinition species)
    (regress : requiresEndlessDefiningDifferences species → ¬ canHaveCompleteDefinition species) :
    ¬ requiresEndlessDefiningDifferences species := by
  aesop

end Suarez.Causes
