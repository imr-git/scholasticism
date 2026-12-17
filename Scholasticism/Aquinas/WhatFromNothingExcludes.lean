import Scholasticism.Aquinas.TheEndCommunicatedByTheFirstAgent

namespace Aquinas.Prima

/-- ST I. 45.1, arg. 1 The optional distinction in Augustine. -/
theorem the_reported_distinction_excludes_creation_from_nothing_only_when_a_proposed_usage_is_made_universal
    (Kind : Type)
    (reordered absoluteCreation : Kind)
    (calledCreation priorMaterial : Kind → Prop)
    (examples : calledCreation reordered ∧ priorMaterial reordered)
    (absolute : ¬ priorMaterial absoluteCreation)
    : ((∀ x, calledCreation x → priorMaterial x) → ¬ calledCreation absoluteCreation) ∧ (calledCreation absoluteCreation → ¬ (∀ x, calledCreation x → priorMaterial x)) ∧ calledCreation reordered := ⟨fun rule c => absolute (rule _ c),⟨fun c rule => absolute (rule _ c),examples.1⟩⟩

/-- ST I. 45.1, arg. 1 What Isaiah’s adversary inferred. -/
theorem augustines_interpretation_of_the_evils_of_isaiah_does_not_make_moral_evil_a_product_of_the_divine_nature
    (Person Kind : Type)
    (sinner : Person)
    (penalty : Kind)
    (adverseTo : Kind → Person → Prop)
    (just morallyEvil : Kind → Prop)
    (experience : adverseTo penalty sinner)
    (judgment : just penalty)
    (justice : ∀ p, just p → ¬ morallyEvil p)
    : (adverseTo penalty sinner ∧ ¬ morallyEvil penalty) ∧ ¬ (∀ x p, adverseTo x p → morallyEvil x) := by
  have no := justice _ judgment
  exact ⟨⟨experience,no⟩,fun law => no (law _ _ experience)⟩

/-- ST I. 45.1, arg. 2 From a good to a good. -/
theorem placing_a_good_starting_point_above_no_starting_material_is_not_yet_a_ranking_of_the_two_acts
    (Kind : Type)
    (creation improvement fromNothing : Kind)
    (rank : Kind → Nat)
    (objection : rank fromNothing < rank improvement)
    (supremacy : ∀ op, rank op ≤ rank creation)
    : creation ≠ fromNothing ∧ ¬ (∀ op, rank op ≤ rank fromNothing) := by
  have no := Nat.not_le_of_lt objection
  exact ⟨fun eq => no (eq ▸ supremacy improvement),fun all => no (all improvement)⟩

/-- ST I. 45.1, arg. 3 The preposition in a material construction. -/
theorem parsing_nothing_as_the_material_of_a_statue_would_require_something_to_supply_the_bronze_role
    (Kind Person : Type)
    (statue work : Kind)
    (bronze : Person)
    (supplies : Person → Kind → Prop)
    (materialProduction : Kind → Prop)
    (exampleCase : supplies bronze statue)
    (required : ∀ k, materialProduction k → (∃ m, supplies m k))
    (noMatter : ∀ m, ¬ supplies m work)
    : (¬ materialProduction work ∧ (∃ m, supplies m statue)) ∧ work ≠ statue := by
  exact ⟨⟨fun p => (required _ p).elim (fun m h => noMatter m h),⟨bronze,exampleCase⟩⟩,fun eq => noMatter _ (eq.symm ▸ exampleCase)⟩

/-- ST I. 45.1, s. c. Creation in the Genesis gloss. -/
theorem a_world_formed_from_matter_is_compatible_with_the_matter_itself_being_made_without_an_earlier_material
    (Kind : Type)
    (matter world : Kind)
    (hasMaterial : Kind → Kind → Prop)
    (made : Kind → Prop)
    (products : made matter ∧ made world)
    (upper : ∀ m, ¬ hasMaterial matter m)
    (lower : hasMaterial world matter)
    : (made matter ∧ ¬ (∃ m, hasMaterial matter m)) ∧ (made world ∧ (∃ m, hasMaterial world m)) ∧ matter ≠ world := by
  exact ⟨⟨products.1,fun ⟨m,h⟩ => upper m h⟩,⟨products.2,⟨matter,lower⟩⟩,fun eq => upper _ (eq.symm ▸ lower)⟩

/-- ST I. 45.1, s. c. The Master on the same two verbs. -/
theorem the_broader_scriptural_use_of_creating_can_include_a_work_excluded_by_the_proper_definition_in_the_gloss
    (Person Kind : Type)
    (work : Person)
    (proper broad : Kind)
    (fromNothing fromMatter : Person → Prop)
    (calledCreation : Kind → Person → Prop)
    (formed : fromMatter work)
    (substrate : ¬ fromNothing work)
    (narrow : ∀ x, calledCreation proper x ↔ fromNothing x)
    (wide : ∀ x, calledCreation broad x ↔ (fromNothing x ∨ fromMatter x))
    : (calledCreation broad work ∧ ¬ calledCreation proper work) ∧ ((∀ x, calledCreation proper x → calledCreation broad x) ∧ proper ≠ broad) := by
  have scope := Lombard.the_scriptural_synonymy_of_creating_and_making_preserves_the_narrower_proper_sense_of_creation work proper broad fromNothing fromMatter calledCreation formed substrate narrow wide
  exact ⟨⟨(wide _).2 (Or.inr formed),fun p => substrate ((narrow _).1 p)⟩,scope.1,scope.2.2⟩

/-- ST I. 45.1, co. A human from a nonhuman and being without a prior substrate. -/
theorem what_is_presupposed_by_particular_generation_cannot_be_independent_of_the_universal_production_of_being
    (Kind : Type)
    (material : Kind)
    (particularSubject belongsToBeing produced independentlyPrior : Kind → Prop)
    (particular : particularSubject material ∧ belongsToBeing material)
    (total : ∀ x, belongsToBeing x → produced x)
    (independence : ∀ x, independentlyPrior x → belongsToBeing x ∧ ¬ produced x)
    : (particularSubject material ∧ produced material) ∧ ¬ (∃ x, independentlyPrior x) := by
  have exclusions := creation_presupposes_no_independent_subject Kind belongsToBeing produced independentlyPrior total independence
  exact ⟨⟨particular.1,total _ particular.2⟩,exclusions⟩

/-- ST I. 45.1, ad 1 Appointment to an office. -/
theorem creating_a_bishop_can_presuppose_the_person_whose_office_is_new
    (Person Kind : Type)
    (appointee : Person)
    (before after : Kind)
    (existsAt holdsOffice : Person → Kind → Prop)
    (existence : existsAt appointee before ∧ existsAt appointee after)
    (appointment : ¬ holdsOffice appointee before ∧ holdsOffice appointee after)
    : (existsAt appointee before ∧ ¬ holdsOffice appointee before ∧ holdsOffice appointee after) ∧ ¬ (∀ p, holdsOffice p after → ¬ existsAt p before) := ⟨⟨existence.1,appointment⟩,fun rule => rule _ appointment.2 existence.1⟩

/-- ST I. 45.1, ad 2 The endpoint which specifies an action. -/
theorem ranking_by_the_result_places_creation_over_generation_and_generation_over_alteration_despite_their_poorer_starting_terms
    (Kind : Type)
    (alteration generation creation : Kind)
    (startRank endRank actRank : Kind → Nat)
    (ends : endRank alteration < endRank generation ∧ endRank generation < endRank creation)
    (starts : startRank generation < startRank alteration)
    (ranking : ∀ x y, endRank x < endRank y → actRank x < actRank y)
    : (actRank alteration < actRank generation ∧ actRank generation < actRank creation) ∧ ¬ (∀ x y, startRank x < startRank y → actRank x < actRank y) := by
  have higher := ranking _ _ ends.1
  exact ⟨⟨higher,ranking _ _ ends.2⟩,fun general => Nat.lt_asymm higher (general _ _ starts)⟩

/-- ST I. 45.1, ad 3 An affirmative order. -/
theorem noon_follows_morning_without_being_made_of_morning
    (Kind : Type)
    (morning noon : Kind)
    (laterThan fromMaterial : Kind → Kind → Prop)
    (day : laterThan noon morning)
    (limit : ¬ fromMaterial noon morning)
    : (laterThan noon morning ∧ ¬ fromMaterial noon morning) ∧ ¬ (∀ x y, laterThan x y → fromMaterial x y) := ⟨⟨day,limit⟩,fun rule => limit (rule _ _ day)⟩

/-- ST I. 45.1, ad 3 Negation taking scope over from. -/
theorem denial_of_preexisting_material_does_not_entail_a_time_at_which_the_effect_was_absent
    (Person Kind : Type)
    (effect : Person)
    (fromMaterial : Person → Person → Prop)
    (present : Person → Kind → Prop)
    (noMatter : ∀ m, ¬ fromMaterial effect m)
    (duration : ∀ t, present effect t)
    : (¬ (∃ m, fromMaterial effect m) ∧ ¬ (∃ t, ¬ present effect t)) ∧ ¬ ((¬ (∃ m, fromMaterial effect m)) → (∃ t, ¬ present effect t)) := by
  have no : ¬ (∃ m, fromMaterial effect m) := fun ⟨m,h⟩ => noMatter m h
  have allTimes : ¬ (∃ t, ¬ present effect t) := fun ⟨t,h⟩ => h (duration t)
  exact ⟨⟨no,allTimes⟩,fun entail => allTimes (entail no)⟩

end Aquinas.Prima
