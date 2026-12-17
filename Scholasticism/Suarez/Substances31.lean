/-! Disputation XXXI.

The question is whether what a creature actually is differs in reality from its existing. Suárez
tests the proposed difference against creation, continued existence, and the possibility that the
creature never exists.

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXXI

/-- DM XXXI.1, §§11–13. -/
theorem compare_actual_essence_with_actual_existence {α : Type u}
    (ActualEssenceOf ActualExistenceOf : α → α → Prop)
    (e a x : α)
    (essence_identity : ActualEssenceOf e x → e = x)
    (existence_identity : ActualExistenceOf a x → a = x)
    (actual_nature : ActualEssenceOf e x)
    (actual_existence : ActualExistenceOf a x) :
    e = a := by
  exact (essence_identity actual_nature).trans (existence_identity actual_existence).symm

/-- DM XXXI.1, §§12–13. -/
theorem possible_essence_is_not_a_second_actual_entity {α : Type u}
    (ActuallyExistsAt : α → α → Prop)
    (n a w : α)
    (nature_unrealized : ¬ ActuallyExistsAt n w)
    (entity_exists : ActuallyExistsAt a w) :
    n ≠ a ∧ ¬ (ActuallyExistsAt n w ∧ ActuallyExistsAt a w) := by
  exact ⟨fun eq => nature_unrealized (eq ▸ entity_exists), fun h => nature_unrealized h.1⟩

/-- DM XXXI.2, §§1–4, 7–11. -/
theorem possible_essence_before_production {α : Type u}
    (ActuallyOutsideCause CanBeProduced IntelligibleAsPossible : α → Prop)
    (ProducedBy : α → α → Prop)
    (x : α)
    (actuality_requires_origin : ActuallyOutsideCause x → (∃ a, ProducedBy x a))
    (no_production : ¬ (∃ a, ProducedBy x a))
    (possible_is_intelligible : CanBeProduced x → IntelligibleAsPossible x)
    (producibility : CanBeProduced x) :
    (¬ ActuallyOutsideCause x) ∧ IntelligibleAsPossible x := by
  exact ⟨fun h => no_production (actuality_requires_origin h), possible_is_intelligible producibility⟩

/-- DM XXXI.2, §§7–11. -/
theorem eternal_connections_without_an_existing_subject {α : Type u}
    (HumanAt AnimalAt : α → α → Prop)
    (t : α)
    (essential_inclusion : ∀ x w, HumanAt x w → AnimalAt x w)
    (no_current_instances : ¬ (∃ x, HumanAt x t)) :
    (∀ x, HumanAt x t → AnimalAt x t) ∧ ¬ (∃ x, HumanAt x t ∧ AnimalAt x t) := by
  exact ⟨fun x => essential_inclusion x t, fun ⟨x,hx,_⟩ => no_current_instances ⟨x,hx⟩⟩

/-- DM XXXI.3, §§1–8. -/
theorem potentiality_has_no_prior_actual_substrate {α : Type u}
    (MerelyPossibleAt ActuallyRealAt ProducedAt : α → α → Prop)
    (x t u : α)
    (mere_possibility_excludes_actuality : MerelyPossibleAt x t → ¬ ActuallyRealAt x t)
    (production_realizes : ProducedAt x u → ActuallyRealAt x u)
    (potential_stage : MerelyPossibleAt x t)
    (produced_stage : ProducedAt x u) :
    (¬ ActuallyRealAt x t) ∧ ActuallyRealAt x u ∧ t ≠ u := by
  have before := mere_possibility_excludes_actuality potential_stage
  have after := production_realizes produced_stage
  exact ⟨before, after, fun eq => before (eq ▸ after)⟩

/-- DM XXXI.3, §§1–8. -/
theorem potential_and_actual_are_not_two_actual_parts {α : Type u}
    (MerelyPossibleAt ActuallyRealAt : α → α → Prop)
    (ActualConstituentAt : α → α → α → Prop)
    (e w : α)
    (potential_stage : MerelyPossibleAt e w)
    (mere_possibility_excludes_actuality : ∀ x t, MerelyPossibleAt x t → ¬ ActuallyRealAt x t)
    (actual_parts_exist : ∀ x y t, ActualConstituentAt x y t → ActuallyRealAt x t) :
    ¬ (∃ y, ActualConstituentAt e y w) := by
  exact fun ⟨y,part⟩ => mere_possibility_excludes_actuality e w potential_stage (actual_parts_exist e y w part)

/-- DM XXXI.4, §§2–7. -/
theorem the_intrinsic_act_is_existence {α : Type u}
    (ConstitutesActualEssence ActuallyExistsInVirtueOf : α → α → Prop)
    (a e x : α)
    (identity_with_entity : ConstitutesActualEssence a x → a = x)
    (actuality_in_its_own_right : ConstitutesActualEssence a x → ActuallyExistsInVirtueOf x a)
    (uniqueness_of_existence : ∀ k, ActuallyExistsInVirtueOf x k → k = e)
    (actual_constitution : ConstitutesActualEssence a x) :
    a = x ∧ a = e := by
  exact ⟨identity_with_entity actual_constitution, uniqueness_of_existence a (actuality_in_its_own_right actual_constitution)⟩

/-- DM XXXI.5, §§1–7, 11–15. -/
theorem no_further_existential_act {α : Type u}
    (ActualEssence ActuallyExistsAsAnEffect : α → Prop)
    (NeededToConferExistence : α → α → Prop)
    (x : α)
    (actual_essence_exists : ActualEssence x → ActuallyExistsAsAnEffect x)
    (supplement_requires_absence : ∀ a, NeededToConferExistence a x → ¬ ActuallyExistsAsAnEffect x)
    (actual_essence : ActualEssence x) :
    ActuallyExistsAsAnEffect x ∧ ¬ (∃ a, NeededToConferExistence a x) := by
  exact ⟨actual_essence_exists actual_essence, fun ⟨a, ha⟩ => supplement_requires_absence a ha (actual_essence_exists actual_essence)⟩

/-- DM XXXI.5, §§4–7. -/
theorem subsistence_is_not_the_formal_act_of_existing {α : Type u}
    (SubsistsInAnotherSubject ActuallyExists SubsistsInOwnRight : α → Prop)
    (n : α)
    (subsistence_in_another : SubsistsInAnotherSubject n)
    (existence_without_own_subsistence : ∀ x, SubsistsInAnotherSubject x → ActuallyExists x ∧ ¬ SubsistsInOwnRight x) :
    ¬ (∀ x, ActuallyExists x ↔ SubsistsInOwnRight x) := by
  exact fun same => (existence_without_own_subsistence n subsistence_in_another).2 ((same n).mp (existence_without_own_subsistence n subsistence_in_another).1)

/-- DM XXXI.6, §§1–2, 9–14, 21–24. -/
theorem distinct_accounts_of_one_actuality {α : Type u}
    (RepresentsWhatSomethingIs AssertsActuality AbstractsFromExistence : α → α → Prop)
    (e a x c : α)
    (essence_identity : e = x)
    (existence_identity : a = x)
    (grasps_nature : RepresentsWhatSomethingIs c x)
    (leaves_existence_open : ¬ AssertsActuality c x)
    (abstraction_condition : ∀ k, RepresentsWhatSomethingIs k x → ¬ AssertsActuality k x → AbstractsFromExistence k x) :
    e = a ∧ (∃ k, AbstractsFromExistence k x) := by
  exact ⟨essence_identity.trans existence_identity.symm, c, abstraction_condition c grasps_nature leaves_existence_open⟩

/-- DM XXXI.6, §§2, 9–11. -/
theorem no_distinct_thing_or_mode_gives_first_actuality {α : Type u}
    (DistinctEntityAddedTo PresupposesExistingBearer DistinctModeOf AlreadyActualInAbstractionFrom
      WhatConstitutesExistenceOf FirstMakesActual
      : α → α → Prop)
    (e : α)
    (added_entity_requires_bearer : ∀ m, DistinctEntityAddedTo m e → PresupposesExistingBearer m e)
    (mode_requires_bearer : ∀ m, DistinctModeOf m e → PresupposesExistingBearer m e)
    (bearer_prior : ∀ m, PresupposesExistingBearer m e → AlreadyActualInAbstractionFrom e m)
    (first_actuality_condition : ∀ m, WhatConstitutesExistenceOf m e → FirstMakesActual m e)
    (priority_excludes_presupposition : ∀ m, FirstMakesActual m e → ¬ AlreadyActualInAbstractionFrom e m) :
    ¬ (∃ m, (DistinctEntityAddedTo m e ∨ DistinctModeOf m e) ∧ WhatConstitutesExistenceOf m e) := by
  intro alleged
  obtain ⟨m,added,existence⟩ := alleged
  have bearer := added.elim (added_entity_requires_bearer m) (mode_requires_bearer m)
  have first := first_actuality_condition m existence
  exact priority_excludes_presupposition m first (bearer_prior m bearer)

/-- DM XXXI.7, §§2–8. -/
theorem existence_follows_the_category_of_the_thing {α : Type u}
    (ActualBeingOf : α → α → Prop)
    (Substantial Accidental : α → Prop)
    (x e : α)
    (identity_with_entity : ActualBeingOf e x → e = x)
    (existence_of_subject : ActualBeingOf e x) :
    (Substantial e ↔ Substantial x) ∧ (Accidental e ↔ Accidental x) := by
  have eq := identity_with_entity existence_of_subject
  cases eq
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- DM XXXI.8, §§2–3, 7, 11–14. -/
theorem intrinsic_causes_of_composite_existence {α : Type u}
    (ActualExistenceOf FormalPrincipleOf MaterialPrincipleOf : α → α → Prop)
    (w e f m : α)
    (identity_with_whole : ActualExistenceOf e w → e = w)
    (existence_of_whole : ActualExistenceOf e w)
    (constituting_form : FormalPrincipleOf f w)
    (constituting_matter : MaterialPrincipleOf m w) :
    FormalPrincipleOf f e ∧ MaterialPrincipleOf m e := by
  have eq := identity_with_whole existence_of_whole
  cases eq
  exact ⟨constituting_form, constituting_matter⟩

/-- DM XXXI.8, §§11–14. -/
theorem form_does_not_cause_its_own_proper_being {α : Type u}
    (FormallyCauses : α → α → Prop)
    (f e w : α)
    (forms_own_existence : e = f)
    (formal_causation : FormallyCauses f w)
    (constitution_irreflexive : ∀ x y, FormallyCauses x y → x ≠ y) :
    FormallyCauses f w ∧ ¬ FormallyCauses f e := by
  exact ⟨formal_causation, fun h => constitution_irreflexive f e h forms_own_existence.symm⟩

/-- DM XXXI.9, §§5–6, 18–25. -/
theorem secondary_agents_give_existence {α : Type u}
    (Generates DirectlyProduces ExistenceOf : α → α → Prop)
    (CoactsInProductionBy : α → α → α → Prop)
    (a x e g : α)
    (generation_produces : Generates a x → DirectlyProduces a x)
    (generation : Generates a x)
    (identity_with_entity : ExistenceOf e x → e = x)
    (existence_of_effect : ExistenceOf e x)
    (divine_cooperation : ∀ y, DirectlyProduces a y → CoactsInProductionBy g a y) :
    DirectlyProduces a e ∧ CoactsInProductionBy g a e := by
  have eq := identity_with_entity existence_of_effect
  cases eq
  exact ⟨generation_produces generation, divine_cooperation _ (generation_produces generation)⟩

/-- DM XXXI.10, §§7–8, 12–20. -/
theorem existence_and_exercised_causality {α : Type u}
    (Exercises : α → α → α → Prop)
    (ActuallyExists : α → Prop)
    (ExistenceOf : α → α → Prop)
    (a e x k : α)
    (exercise_requires_existence : Exercises a k x → ActuallyExists a)
    (activity : Exercises a k x)
    (identity_with_entity : ExistenceOf e a → e = a)
    (existence_of_cause : ExistenceOf e a) :
    ActuallyExists a ∧ Exercises e k x := by
  have eq := identity_with_entity existence_of_cause
  cases eq
  exact ⟨exercise_requires_existence activity, activity⟩

/-- DM XXXI.11, §§2–9, 17–25, 29–35. -/
theorem structure_of_existence_tracks_structure_of_entity {α : Type u}
    (ActualExistenceOf RealConstituent : α → α → Prop)
    (Simple : α → Prop)
    (x e : α)
    (existence_identity : ActualExistenceOf e x → e = x)
    (actual_existence : ActualExistenceOf e x) :
    (∀ p, RealConstituent p e ↔ RealConstituent p x) ∧ (Simple e ↔ Simple x) := by
  have eq := existence_identity actual_existence
  cases eq
  exact ⟨fun _ => Iff.rfl, Iff.rfl⟩

/-- DM XXXI.11, §§23–30. -/
theorem a_separated_accident_has_proper_existence {α : Type u}
    (HasActualityAt SameActualExistence : α → α → Prop)
    (a s w : α)
    (accident_remains : HasActualityAt a w)
    (bearer_absent : ¬ HasActualityAt s w)
    (identity_requires_coexistence : ∀ x y, SameActualExistence x y → (∀ v, HasActualityAt x v ↔ HasActualityAt y v)) :
    ¬ SameActualExistence a s := by
  exact fun eq => bearer_absent ((identity_requires_coexistence a s eq w).mp accident_remains)

/-- DM XXXI.12, §§2–12, 15–30, 34–47. -/
theorem inseparability_and_annihilation {α : Type u}
    (ActualEssenceAndExistence SustainedInExistenceIn : α → α → Prop)
    (PossibleEssence : α → Prop)
    (e a w : α)
    (identity_condition : ActualEssenceAndExistence e a → e = a)
    (actual_essence_and_existence : ActualEssenceAndExistence e a)
    (conservation_ceases : ¬ SustainedInExistenceIn e w)
    (nature_still_possible : PossibleEssence e) :
    (∀ v, SustainedInExistenceIn e v ↔ SustainedInExistenceIn a v) ∧ (¬ SustainedInExistenceIn a w ∧ PossibleEssence e) := by
  have eq := identity_condition actual_essence_and_existence
  cases eq
  exact ⟨fun _ => Iff.rfl, conservation_ceases, nature_still_possible⟩

/-- DM XXXI.12, §§15–28, 34–45. -/
theorem one_person_with_created_human_existence {α : Type u}
    (HumanExistence PersonallySustainedIn : α → α → Prop)
    (CreatedActuality : α → Prop)
    (n w e a : α)
    (human_existence : HumanExistence e n)
    (created_human_actuality : ∀ x, HumanExistence x n → CreatedActuality x)
    (uncreated_actuality : ¬ CreatedActuality a)
    (personal_support : PersonallySustainedIn n w) :
    PersonallySustainedIn n w ∧ e ≠ a := by
  exact ⟨personal_support, fun eq => uncreated_actuality (eq ▸ created_human_actuality e human_existence)⟩

/-- DM XXXI.13, §§7–12, 23–29. -/
theorem ground_of_composition_of_reason {α : Type u}
    (ActualEssenceOf ActualExistenceOf : α → α → Prop)
    (ReceivesExistence NatureCanBeConsideredWithoutAssumingExistence : α → Prop)
    (x e a : α)
    (essence_identity : ActualEssenceOf e x → e = x)
    (existence_identity : ActualExistenceOf a x → a = x)
    (actual_nature : ActualEssenceOf e x)
    (actual_existence : ActualExistenceOf a x)
    (receptivity_allows_abstraction : ReceivesExistence x → NatureCanBeConsideredWithoutAssumingExistence x)
    (received_existence : ReceivesExistence x) :
    e = a ∧ NatureCanBeConsideredWithoutAssumingExistence x := by
  exact ⟨(essence_identity actual_nature).trans (existence_identity actual_existence).symm, receptivity_allows_abstraction received_existence⟩

/-- DM XXXI.13, §§23–29. -/
theorem concrete_composition_and_abstraction {α : Type u}
    (RealModeOf ConcreteConstituent : α → α → Prop)
    (x e a : α)
    (essence_identity : e = x)
    (existence_identity : a = x)
    (distinct_mode : ∃ m, RealModeOf m x ∧ m ≠ x)
    (modes_are_constituents : ∀ m, RealModeOf m x → ConcreteConstituent m x) :
    (e = a) ∧ (∃ m, ConcreteConstituent m x ∧ m ≠ e) := by
  obtain ⟨m,hm,distinct⟩ := distinct_mode
  exact ⟨essence_identity.trans existence_identity.symm, m, modes_are_constituents m hm, fun eq => distinct (eq.trans essence_identity)⟩

/-- DM XXXI.13, §§24–27. -/
theorem real_composition_in_concrete_creatures {α : Type u}
    (ConcreteCreatedBeing Substance Accident : α → Prop)
    (SubstantialModeOfExistence AccidentalModeOfExistence RealMode : α → α → Prop)
    (x : α)
    (division_by_category : ConcreteCreatedBeing x → Substance x ∨ Accident x)
    (concrete_creature : ConcreteCreatedBeing x)
    (substantial_case : Substance x → (∃ m, SubstantialModeOfExistence m x ∧ m ≠ x))
    (accidental_case : Accident x → (∃ m, AccidentalModeOfExistence m x ∧ m ≠ x))
    (substantial_mode : ∀ m, SubstantialModeOfExistence m x → RealMode m x)
    (accidental_mode : ∀ m, AccidentalModeOfExistence m x → RealMode m x) :
    ∃ m, RealMode m x ∧ m ≠ x := by
  cases division_by_category concrete_creature with
  | inl hs =>
    obtain ⟨m,mode,distinct⟩ := substantial_case hs
    exact ⟨m,substantial_mode m mode,distinct⟩
  | inr ha =>
    obtain ⟨m,mode,distinct⟩ := accidental_case ha
    exact ⟨m,accidental_mode m mode,distinct⟩

/-- DM XXXI.14, §§2–10. -/
theorem dependence_in_being_and_operation {α : Type u}
    (Creature : α → Prop)
    (DependsForExistenceOn RequiresContinuedSupportFrom Operates : α → α → Prop)
    (RequiresCausalCooperation : α → α → α → Prop)
    (g x : α)
    (creation_requires_origin : Creature x → DependsForExistenceOn x g)
    (received_being_needs_support : DependsForExistenceOn x g → RequiresContinuedSupportFrom x g)
    (activity_requires_cooperation : ∀ e, Creature x → Operates x e → RequiresCausalCooperation g x e)
    (created_subject : Creature x) :
    RequiresContinuedSupportFrom x g ∧ (∀ e, Operates x e → RequiresCausalCooperation g x e) := by
  exact ⟨received_being_needs_support (creation_requires_origin created_subject), fun e he => activity_requires_cooperation e created_subject he⟩

/-- DM XXXI.14, §§2–7. -/
theorem withdrawal_and_obediential_subjection {α : Type u}
    (ExistsAt CanCoherentlyReceive WithinDivinePower : α → α → Prop)
    (SustainedInExistenceByAt : α → α → α → Prop)
    (Contradictory : α → Prop)
    (g x w : α)
    (ongoing_dependence : ∀ v, ExistsAt x v → SustainedInExistenceByAt x g v)
    (support_withdrawn : ¬ SustainedInExistenceByAt x g w)
    (coherent_reception : ∀ e, CanCoherentlyReceive x e → WithinDivinePower g e)
    (contradictory_effect_excluded : ∀ e, WithinDivinePower g e → ¬ Contradictory e) :
    (¬ ExistsAt x w) ∧ (∀ e, CanCoherentlyReceive x e → ¬ Contradictory e) := by
  exact ⟨fun h => support_withdrawn (ongoing_dependence w h), fun e he => contradictory_effect_excluded e (coherent_reception e he)⟩

end Suarez.DMXXXI
