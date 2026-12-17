import Scholasticism.Aquinas.EndsInstrumentsAndLivingExemplars

namespace Aquinas.Prima

/-- ST I. 19.1, arg. 1 Does an agent’s end have to be external?. -/
theorem the_objection_from_an_unassigned_end_requires_every_end_of_willing_to_be_other_than_the_agent
    (Kind : Type)
    (god : Kind)
    (hasWill : Kind → Prop)
    (endOf : Kind → Kind → Prop)
    (externalEnd : ∀ x, hasWill x → (∃ y, y ≠ x ∧ endOf y x))
    (first : ∀ y, y ≠ god → ¬ endOf y god)
    : ¬ hasWill god := by
  intro h
  obtain ⟨y,different,target⟩ := externalEnd _ h
  exact first _ different target

/-- ST I. 19.1, arg. 2 An appetite for what is missing. -/
theorem defining_every_appetite_by_an_unpossessed_good_would_exclude_will_from_a_perfect_being
    (Person Kind : Type)
    (god : Person)
    (hasWill : Person → Prop)
    (seeks lacks : Person → Kind → Prop)
    (search : ∀ p, hasWill p → (∃ x, seeks p x ∧ lacks p x))
    (perfection : ∀ x, ¬ lacks god x)
    : ¬ hasWill god := by
  intro h
  obtain ⟨x,_,missing⟩ := search _ h
  exact perfection _ missing

/-- ST I. 19.1, arg. 3 The moved and the unmoved mover. -/
theorem taking_all_will_as_an_externally_moved_mover_would_exclude_it_from_the_first_mover
    (Kind : Type)
    (firstMover : Kind)
    (wills movedByAnother : Kind → Prop)
    (animalModel : ∀ x, wills x → movedByAnother x)
    (motionless : ¬ movedByAnother firstMover)
    : ¬ wills firstMover := fun h => motionless (animalModel _ h)

/-- ST I. 19.1, s. c. Discernment in Romans. -/
theorem pauls_instruction_to_discern_gods_will_presupposes_an_object_attributable_to_that_will
    (Kind : Type)
    (discernibleAsGodsWill intendedByGod : Kind → Prop)
    (paul : ∃ x, discernibleAsGodsWill x)
    (attribution : ∀ x, discernibleAsGodsWill x → intendedByGod x)
    : ∃ x, discernibleAsGodsWill x ∧ intendedByGod x := by
  obtain ⟨x,h⟩ := paul
  exact ⟨x,h,attribution _ h⟩

/-- ST I. 19.1, co. Possession and desire in intellectual appetite. -/
theorem inclination_to_an_understood_good_includes_fruition_when_the_perfection_is_already_possessed
    (Person Kind : Type)
    (god : Person)
    (goodness : Kind)
    (knowsPossessed delights : Person → Kind → Prop)
    (hasWill : Person → Prop)
    (knowledge : knowsPossessed god goodness)
    (fruition : ∀ p x, knowsPossessed p x → delights p x)
    (appetite : ∀ p x, delights p x → hasWill p)
    : delights god goodness ∧ hasWill god := the_divine_intellect_has_intellectual_appetite Person Kind god knowsPossessed delights goodness hasWill knowledge fruition appetite

/-- ST I. 19.1, co. Seeking an absent good and resting in a present one. -/
theorem the_two_conditions_of_an_intelligible_good_explain_the_distinct_acts_of_seeking_and_resting
    (Kind : Type)
    (present absent : Kind)
    (apprehended possessed sought enjoyed : Kind → Prop)
    (goods : apprehended present ∧ apprehended absent)
    (states : possessed present ∧ ¬ possessed absent)
    (repose : ∀ x, apprehended x → possessed x → enjoyed x)
    (tendency : ∀ x, apprehended x → ¬ possessed x → sought x)
    : enjoyed present ∧ sought absent := ⟨repose _ goods.1 states.1,tendency _ goods.2 states.2⟩

/-- ST I. 19.1, ad 1 An end for the works. -/
theorem goodness_by_essence_can_be_the_end_of_works_without_an_end_beyond_god
    (Kind : Type)
    (god goodness work : Kind)
    (endOf : Kind → Kind → Prop)
    (good : goodness = god)
    (orientation : endOf goodness work)
    (ultimate : ∀ x, endOf x god → x = god)
    : endOf god work ∧ ¬ (∃ x, x ≠ god ∧ endOf x god) := by
  refine ⟨good ▸ orientation, ?_⟩
  rintro ⟨x,other,h⟩
  exact other (ultimate _ h)

/-- ST I. 19.1, ad 2 Love and delight after possession. -/
theorem loving_a_possessed_good_is_an_act_of_the_appetitive_power_without_a_present_lack
    (Kind : Type)
    (good : Kind)
    (possessed loved enjoyed objectOfAppetite : Kind → Prop)
    (possession : possessed good)
    (delight : ∀ x, possessed x → loved x ∧ enjoyed x)
    (scope : ∀ x, loved x → objectOfAppetite x)
    : enjoyed good ∧ ¬ (∀ x, objectOfAppetite x → ¬ possessed x) := ⟨(delight _ possession).2,fun h => h _ (scope _ (delight _ possession).1) possession⟩

/-- ST I. 19.1, ad 3 In what sense is willing called motion?. -/
theorem the_principal_object_of_divine_will_does_not_supply_a_mover_distinct_from_its_essence
    (Kind : Type)
    (goodness essence will : Kind)
    (principallyMoves : Kind → Prop)
    (simplicity : goodness = essence ∧ will = essence)
    (byObject : ∀ x, principallyMoves x → x = goodness)
    : ¬ (∃ x, principallyMoves x ∧ x ≠ will) := by
  rintro ⟨x,moving,other⟩
  exact other ((byObject _ moving).trans (simplicity.1.trans simplicity.2.symm))

/-- ST I. 19.2, arg. 1 An ambiguity in the first objection. -/
theorem the_identity_of_divine_being_and_willing_rules_out_other_objects_only_if_willing_entails_identity_with_its_object
    (Kind : Type)
    (god actOfWill other : Kind)
    (intentionalObject : Kind → Kind → Prop)
    (simple : actOfWill = god)
    (distinct : other ≠ god)
    (conversion : ∀ x, intentionalObject actOfWill x → actOfWill = x)
    : ¬ intentionalObject actOfWill other := fun h => distinct ((conversion _ h).symm.trans simple)

/-- ST I. 19.2, arg. 2 An object other than the one who wills. -/
theorem the_argument_from_an_external_mover_assumes_every_willed_means_is_a_principal_moving_good
    (Kind : Type)
    (god effect : Kind)
    (willed movesWill : Kind → Prop)
    (other : effect ≠ god)
    (transfer : ∀ x, willed x → movesWill x)
    (independence : ∀ x, x ≠ god → ¬ movesWill x)
    : ¬ willed effect := fun h => independence _ other (transfer _ h)

/-- ST I. 19.2, arg. 3 The sufficiency of goodness. -/
theorem satisfaction_with_the_principal_good_excludes_a_further_object_only_if_all_willing_is_acquisitive
    (Kind : Type)
    (goodness work : Kind)
    (willed neededForFulfilment : Kind → Prop)
    (distinct : work ≠ goodness)
    (acquisition : ∀ x, x ≠ goodness → willed x → neededForFulfilment x)
    (sufficient : ∀ x, x ≠ goodness → ¬ neededForFulfilment x)
    : ¬ willed work := fun h => sufficient _ distinct (acquisition _ distinct h)

/-- ST I. 19.2, arg. 4 Counting objects and counting acts. -/
theorem counting_one_numerically_distinct_volition_per_object_conflicts_with_the_simplicity_of_a_will_for_two_objects
    (Kind : Type)
    (god effect : Kind)
    (actFor : Kind → Kind)
    (objects : god ≠ effect)
    (oneAct : actFor god = actFor effect)
    : ¬ (∀ x y, actFor x = actFor y → x = y) := fun inj => objects (inj _ _ oneAct)

/-- ST I. 19.2, s. c. Sanctification in First Thessalonians. -/
theorem the_sanctification_of_pauls_addressees_is_an_object_of_divine_willing_distinct_from_god
    (Kind : Type)
    (god sanctification : Kind)
    (goodOfAddressees willed : Kind → Prop)
    (paul : willed sanctification ∧ goodOfAddressees sanctification)
    (created : ∀ x, goodOfAddressees x → x ≠ god)
    : ∃ x, willed x ∧ x ≠ god := ⟨sanctification,paul.1,created _ paul.2⟩

/-- ST I. 19.2, co. Sharing a good already possessed. -/
theorem communication_of_goodness_yields_a_willed_participant_ordered_to_the_divine_end
    (Kind : Type)
    (god effect : Kind)
    (creature participates willed : Kind → Prop)
    (orderedTo : Kind → Kind → Prop)
    (ownGood : willed god)
    (likeness : ∀ x, creature x → participates x)
    (communication : ∀ x, participates x → willed x ∧ orderedTo x god)
    (created : creature effect)
    : willed god ∧ willed effect ∧ orderedTo effect god := by
  have h := willing_perfection_and_its_communication Kind god creature participates willed orderedTo ownGood likeness communication
  exact ⟨h.1,h.2 _ created⟩

/-- ST I. 19.2, ad 1 Identity of reality and relational signification. -/
theorem the_reality_signified_by_being_and_willing_can_be_one_while_willing_has_an_object_other_than_that_reality
    (Kind : Type)
    (being will effect : Kind)
    (intends : Kind → Kind → Prop)
    (identity : will = being)
    (orientation : intends will effect)
    (created : effect ≠ being)
    : intends being effect ∧ effect ≠ being := ⟨identity ▸ orientation,created⟩

/-- ST I. 19.2, ad 1 The object called God’s will. -/
theorem lombards_distinction_between_the_will_and_what_is_willed_applies_to_a_created_good
    (Kind : Type)
    (god work : Kind)
    (willed created : Kind → Prop)
    (intended : willed work)
    (temporal : created work)
    (uncreated : ¬ created god)
    : willed work ∧ work ≠ god := Lombard.a_work_can_be_willed_without_being_identical_to_the_will_that_wills_it god work willed created intended temporal uncreated

/-- ST I. 19.2, ad 2 Bitter and sweet medicine. -/
theorem bitter_medicine_is_willed_for_health_even_when_the_draught_has_no_attraction_of_its_own
    (Kind : Type)
    (bitter sweet health : Kind)
    (chosenFor : Kind → Kind → Prop)
    (desiredByItself selected : Kind → Prop)
    (medicine : chosenFor bitter health ∧ chosenFor sweet health)
    (taste : ¬ desiredByItself bitter ∧ desiredByItself sweet)
    (choice : ∀ x y, chosenFor x y → selected x)
    : selected bitter ∧ ¬ desiredByItself bitter ∧ (∃ x, chosenFor x health ∧ desiredByItself x) := ⟨choice _ _ medicine.1,taste.1,⟨sweet,medicine.2,taste.2⟩⟩

/-- ST I. 19.2, ad 3 The reason for willing other goods. -/
theorem a_sufficient_good_can_explain_willing_another_without_the_other_becoming_necessary_for_fulfilment
    (Kind : Type)
    (goodness effect : Kind)
    (willed needed : Kind → Prop)
    (willedFor : Kind → Kind → Prop)
    (actual : willed effect)
    (orientation : ∀ x, willed x → willedFor x goodness)
    (enough : ∀ x, x ≠ goodness → ¬ needed x)
    (distinct : effect ≠ goodness)
    : willedFor effect goodness ∧ ¬ needed effect := ⟨orientation _ actual,enough _ distinct⟩

/-- ST I. 19.2, ad 4 One reason for many objects. -/
theorem two_willed_objects_can_terminate_one_volition_when_the_same_goodness_is_their_formal_reason
    (Kind : Type)
    (x y goodness : Kind)
    (reasonFor actFor : Kind → Kind)
    (ends : reasonFor x = goodness ∧ reasonFor y = goodness)
    (actsByReason : ∀ p, actFor p = actFor (reasonFor p))
    (distinct : x ≠ y)
    : actFor x = actFor y ∧ x ≠ y := ⟨(actsByReason _).trans ((congrArg actFor (ends.1.trans ends.2.symm)).trans (actsByReason _).symm),distinct⟩

end Aquinas.Prima
