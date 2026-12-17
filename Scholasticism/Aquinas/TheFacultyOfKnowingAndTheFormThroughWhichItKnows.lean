import Scholasticism.Aquinas.WhatItMeansForAnAngelToSense

namespace Aquinas.Prima

/-- ST I. 55.1, arg. 1 The force of according to in Dionysius. -/
theorem replacing_knowledge_according_to_nature_with_knowledge_through_essence_requires_an_interpretation_of_according_to
    (Person Kind : Type)
    (angel : Person)
    (nature essence : Person → Kind)
    (knownAccordingTo knownThrough : Person → Kind → Prop)
    (textual : knownAccordingTo angel (nature angel))
    (interpretation : ∀ a f, knownAccordingTo a f → knownThrough a f)
    (identity : nature angel = essence angel)
    : knownThrough angel (essence angel) ∧ knownAccordingTo angel (essence angel) := by
  exact ⟨identity ▸ interpretation _ _ textual,identity ▸ textual⟩

/-- ST I. 55.1, arg. 2 The scope of identity in immaterial knowing. -/
theorem the_identity_of_knowing_and_known_in_act_implies_identity_of_substance_and_species_only_on_two_further_identifications
    (Kind : Type)
    (facultyInAct objectInAct substance likeness : Kind)
    (aristotle : facultyInAct = objectInAct)
    (subject : substance = facultyInAct)
    : (substance = likeness ↔ objectInAct = likeness) := by
  have h := subject.trans aristotle
  exact ⟨fun a => h.symm.trans a,fun a => h.trans a⟩

/-- ST I. 55.1, arg. 3 All things in all. -/
theorem the_presence_of_higher_by_participation_and_lower_by_a_common_perfection_supports_universal_knowledge_only_if_each_presence_represents_the_object
    (Kind : Type)
    (lower higher present represented known : Kind → Prop)
    (division : ∀ x, lower x ∨ higher x)
    (lowerPresence : ∀ x, lower x → present x)
    (participation : ∀ x, higher x → present x)
    (medium : ∀ x, present x → represented x)
    (understanding : ∀ x, represented x → known x)
    : (∀ x, represented x) ∧ (∀ x, known x) := by
  have r : ∀ x, represented x := by
    intro x
    exact medium _ ((division x).elim (lowerPresence _) (participation _))
  exact ⟨r,fun x => understanding _ (r x)⟩

/-- ST I. 55.1, s. c. An intellect illuminated by the accounts of things. -/
theorem a_received_intelligible_account_distinct_from_the_knowers_nature_supplies_a_cognitive_medium_other_than_its_substance
    (Person Kind : Type)
    (thing : Person)
    (species essence : Kind)
    (received : Kind → Prop)
    (knowsThrough : Person → Kind → Prop)
    (light : received species ∧ knowsThrough thing species)
    (distinction : species ≠ essence)
    : (∃ f, received f ∧ knowsThrough thing f ∧ f ≠ essence) ∧ ¬ (∀ f, knowsThrough thing f → f = essence) := by
  exact ⟨⟨_,light.1,light.2,distinction⟩,fun all => distinction (all _ light.2)⟩

/-- ST I. 55.1, co. An illustration from corruptible substances. -/
theorem one_form_actually_received_by_matter_can_leave_another_possible_form_unrealized
    (Kind : Type)
    (first second : Kind)
    (potential actual : Kind → Prop)
    (matter : potential first ∧ potential second)
    (exclusivity : ¬ (actual first ∧ actual second))
    (current : actual first)
    : (potential second ∧ ¬ actual second) ∧ ¬ (∀ f, potential f → actual f) := by
  have n := fun h => exclusivity ⟨current,h⟩
  exact ⟨⟨matter.2,n⟩,fun all => n (all _ matter.2)⟩

/-- ST I. 55.1, co. The finite essence and an additional intelligible species. -/
theorem a_known_object_outside_the_representational_scope_of_the_angels_essence_requires_a_different_species
    (Person Kind : Type)
    (witness : Person)
    (essence : Kind)
    (known : Person → Prop)
    (adequate : Kind → Person → Prop)
    (knownThrough : Person → Kind → Prop)
    (excess : known witness ∧ ¬ adequate essence witness)
    (medium : ∀ x f, knownThrough x f → adequate f x)
    (forms : ∀ x, known x → (∃ f, knownThrough x f))
    : (∃ x f, knownThrough x f ∧ f ≠ essence) ∧ ¬ (∀ x, known x → knownThrough x essence) := by
  have a := one_finite_essence_cannot_represent_every_object Person Kind essence known adequate knownThrough ⟨_,excess⟩ medium forms
  exact ⟨a,fun all => excess.2 (medium _ _ (all _ excess.1))⟩

/-- ST I. 55.1, ad 1 Natural faculty and cognitive medium. -/
theorem the_faculty_belonging_to_the_angel_by_nature_can_use_two_distinct_forms_in_knowing_two_objects
    (Person Kind : Type)
    (first second : Person)
    (faculty : Kind)
    (formOf : Person → Kind)
    (byFaculty byForm : Person → Kind → Prop)
    (oneFaculty : byFaculty first faculty ∧ byFaculty second faculty)
    (objects : byForm first (formOf first) ∧ byForm second (formOf second))
    (forms : formOf first ≠ formOf second)
    : (byFaculty first faculty ∧ byFaculty second faculty) ∧ (∃ f g, byForm first f ∧ byForm second g ∧ f ≠ g) ∧ first ≠ second := by
  exact ⟨oneFaculty,⟨_,_,objects.1,objects.2,forms⟩,fun e => forms (congrArg formOf e)⟩

/-- ST I. 55.1, ad 2 One actuality and its two principles. -/
theorem a_single_actual_perception_can_be_common_to_the_perceptive_and_perceptible_without_identifying_the_power_and_received_form
    (Kind : Type)
    (actOfSensing actOfSensible power likeness : Kind)
    (existsBefore : Kind → Prop)
    (unity : actOfSensing = actOfSensible)
    (capacity : existsBefore power)
    (reception : ¬ existsBefore likeness)
    : (actOfSensing = actOfSensible ∧ power ≠ likeness) ∧ ¬ (actOfSensing = actOfSensible → power = likeness) := by
  have n := fun e : power = likeness => reception (e ▸ capacity)
  exact ⟨⟨unity,n⟩,fun h => n (h unity)⟩

/-- ST I. 55.1, ad 3 Common and proper knowledge. -/
theorem a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each
    (Person Kind : Type)
    (first second : Person)
    (common proper : Person → Kind)
    (shared : common first = common second)
    (different : proper first ≠ proper second)
    : ¬ (∃ decode : Kind → Kind, decode (common first) = proper first ∧ decode (common second) = proper second) := by
  rintro ⟨decode,a,b⟩
  exact different (a.symm.trans ((congrArg decode shared).trans b))

/-- ST I. 55.1, ad 3 Knowledge by the universal cause. -/
theorem the_first_causes_knowledge_of_the_proper_modes_it_communicates_accounts_for_distinct_knowledge_of_its_effects
    (Person Kind : Type)
    (first second : Person)
    (creature : Person → Prop)
    (mode : Person → Kind)
    (attainable knownMode : Kind → Prop)
    (knowsDistinctly : Person → Prop)
    (effects : creature first ∧ creature second)
    (difference : mode first ≠ mode second)
    (participation : ∀ x, creature x → attainable (mode x))
    (selfKnowledge : ∀ m, attainable m → knownMode m)
    (properObject : ∀ x, knownMode (mode x) → knowsDistinctly x)
    : (knowsDistinctly first ∧ knowsDistinctly second) ∧ first ≠ second := by
  have k := proper_knowledge_of_particular_modes Person Kind creature mode attainable knownMode knowsDistinctly participation selfKnowledge properObject
  exact ⟨⟨k _ effects.1,k _ effects.2⟩,fun e => difference (congrArg mode e)⟩

end Aquinas.Prima
