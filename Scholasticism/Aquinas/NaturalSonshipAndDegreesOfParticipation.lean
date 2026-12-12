import Scholasticism.Aquinas.PaternityAndTheIndividualSubjectNamed

namespace Aquinas.Prima

/-- ST I. 33.3, arg. 1 The common term in the Lord’s Prayer. -/
theorem the_priority_of_a_common_concept_would_place_our_father_first_only_if_the_two_uses_stood_in_that_order
    (Kind : Type)
    (essential personal : Kind)
    (common proper : Kind → Prop)
    (prior : Kind → Kind → Prop)
    (uses : common essential ∧ proper personal)
    (order : ∀ x y, common x → proper y → prior x y)
    (asymmetry : ∀ x y, prior x y → ¬ prior y x)
    : prior essential personal ∧ ¬ prior personal essential := by
  have h := order _ _ uses.1 uses.2
  exact ⟨h,asymmetry _ _ h⟩

/-- ST I. 33.3, arg. 2 The common feature of receiving. -/
theorem basilian_reception_would_make_two_sonships_univocal_only_if_receiving_fixed_the_whole_account
    (Kind : Type)
    (son creature : Kind)
    (receives : Kind → Prop)
    (mode : Kind → Kind)
    (prior : Kind → Kind → Prop)
    (facts : receives son ∧ receives creature)
    (uniform : ∀ p q, receives p → receives q → mode p = mode q)
    (noOrder : ∀ p q, mode p = mode q → ¬ prior p q)
    : mode son = mode creature ∧ ¬ prior son creature := by
  have e := uniform _ _ facts.1 facts.2
  exact ⟨e,noOrder _ _ e⟩

/-- ST I. 33.3, arg. 3 Firstborn of all creation. -/
theorem the_title_firstborn_would_prove_one_univocal_account_only_if_every_comparison_required_it
    (Kind : Type)
    (son creature : Kind)
    (compared sharedDefinition prior : Kind → Kind → Prop)
    (colossians : compared son creature)
    (required : ∀ p q, compared p q → sharedDefinition p q)
    (uniform : ∀ p q, sharedDefinition p q → ¬ prior p q)
    : sharedDefinition son creature ∧ ¬ prior son creature := ⟨required _ _ colossians,uniform _ _ (required _ _ colossians)⟩

/-- ST I. 33.3, s. c. What was true before the creature existed. -/
theorem eternal_fatherhood_of_the_son_and_the_temporal_beginning_of_created_fatherhood_are_asymmetric
    (Kind : Type)
    (beforeCreature : Kind)
    (ofSon ofCreature creatureExists : Kind → Prop)
    (eternal : ∀ t, ofSon t)
    (temporal : ∀ t, ofCreature t → creatureExists t)
    (before : ¬ creatureExists beforeCreature)
    : (∃ t, ofSon t ∧ ¬ ofCreature t) ∧ ¬ (∀ t, ofSon t → ofCreature t) := by
  have n : ¬ ofCreature beforeCreature := fun h => before (temporal _ h)
  exact ⟨⟨beforeCreature,eternal _,n⟩,fun r => n (r _ (eternal _))⟩

/-- ST I. 33.3, co. The lion used of a brave human being. -/
theorem a_lion_and_a_brave_person_explain_the_priority_of_a_complete_account_over_a_limited_likeness
    (Kind : Type)
    (lion braveHuman : Kind)
    (leonine courage : Kind → Prop)
    (calledLion : Kind → Prop)
    (fullCase : leonine lion ∧ courage lion ∧ calledLion lion)
    (partialCase : ¬ leonine braveHuman ∧ courage braveHuman ∧ calledLion braveHuman)
    : (∃ p, calledLion p ∧ leonine p) ∧ (∃ p, calledLion p ∧ courage p ∧ ¬ leonine p) ∧ ¬ (∀ p, calledLion p → leonine p) := ⟨⟨lion,fullCase.2.2,fullCase.1⟩,⟨braveHuman,partialCase.2.2,partialCase.2.1,partialCase.1⟩,fun t => partialCase.1 (t _ partialCase.2.2)⟩

/-- ST I. 33.3, co. One nature and glory in Father and Son. -/
theorem full_natural_likeness_places_the_son_first_while_the_creature_receives_a_derived_likeness
    (Person Kind : Type)
    (father son creature : Person)
    (nature : Person → Kind)
    (full participated : Person → Prop)
    (primary : Person → Person → Prop)
    (divine : nature son = nature father)
    (created : nature creature ≠ nature father)
    (natural : ∀ p, nature p = nature father → full p)
    (gift : participated creature)
    (order : ∀ p q, full p → participated q → primary p q)
    : (full son ∧ primary son creature) ∧ son ≠ creature := by
  have f := natural _ divine
  have h := priority_of_the_personal_sense_of_fatherhood Person son creature full participated primary f gift order
  exact ⟨⟨f,h⟩,fun e => created (e ▸ divine)⟩

/-- ST I. 33.3, co. Four cases from Scripture. -/
theorem vestige_image_adoption_and_glory_mark_distinguishable_degrees_of_created_likeness
    (Kind : Type)
    (rain rational adopted blessed : Kind)
    (likeness : Kind → Nat)
    (heir possesses : Kind → Prop)
    (degrees : likeness rain < likeness rational ∧ likeness rational < likeness adopted ∧ likeness adopted < likeness blessed)
    (hope : heir adopted ∧ ¬ possesses adopted)
    (consummation : heir blessed ∧ possesses blessed)
    : likeness rain < likeness blessed ∧ (∃ p, heir p ∧ possesses p) ∧ ¬ (∀ p, heir p → possesses p) := by
  obtain ⟨a,c,d⟩ := degrees
  exact ⟨Nat.lt_trans a (Nat.lt_trans c d),⟨blessed,consummation⟩,fun t => hope.2 (t _ hope.1)⟩

/-- ST I. 33.3, ad 1 The order of an exemplar and its likeness. -/
theorem the_artisans_prior_conception_can_explain_the_artifact_without_making_the_common_essential_predicate_prior_in_every_case
    (Kind : Type)
    (commonAbsolute personalOrigin creatureRelation : Kind)
    (prior : Kind → Kind → Prop)
    (firstOrder : prior commonAbsolute personalOrigin)
    (exemplar : prior personalOrigin creatureRelation)
    (asymmetry : ∀ x y, prior x y → ¬ prior y x)
    : (prior commonAbsolute personalOrigin ∧ prior personalOrigin creatureRelation) ∧ ¬ prior creatureRelation personalOrigin := ⟨⟨firstOrder,exemplar⟩,asymmetry _ _ exemplar⟩

/-- ST I. 33.3, ad 2 Receiving in two distinct ways. -/
theorem basil_distinguishes_reception_common_to_creatures_from_having_by_nature_what_is_received
    (Kind : Type)
    (son creature : Kind)
    (receives byNature : Kind → Prop)
    (recipients : receives son ∧ receives creature)
    (original : byNature son ∧ (∀ p, byNature p → p = son))
    (distinction : creature ≠ son)
    : (receives creature ∧ ¬ byNature creature) ∧ (∀ p q, byNature p → byNature q → p = q) ∧ ¬ (∀ p, receives p → byNature p) := by
  have n : ¬ byNature creature := fun h => distinction (original.2 _ h)
  exact ⟨⟨recipients.2,n⟩,fun p q x y => (original.2 p x).trans (original.2 q y).symm,fun t => n (t _ recipients.2)⟩

end Aquinas.Prima
