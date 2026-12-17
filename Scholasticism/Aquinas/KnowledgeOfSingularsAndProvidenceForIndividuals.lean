import Scholasticism.Lombard.MissionsAndGuardiansArguments
import Scholasticism.Aquinas.MaterialObjectsAndTheirPresenceInAnIntellect

namespace Aquinas.Prima

/-- ST I. 57.2, arg. 1 The scope of the dictum from the Physics. -/
theorem restricting_intellect_to_universals_would_deprive_a_purely_intellectual_knower_of_access_to_a_singular_as_such
    (Kind : Type)
    (intellectual knownAsSingular graspedUniversally : Kind → Prop)
    (range : ∀ x, intellectual x → graspedUniversally x)
    (aspects : ∀ x, knownAsSingular x → ¬ graspedUniversally x)
    (solePower : ∀ x, knownAsSingular x → intellectual x)
    : ¬ (∃ x, knownAsSingular x) := by
  rintro ⟨x,k⟩
  exact aspects _ k (range _ (solePower _ k))

/-- ST I. 57.2, arg. 2 Assimilation to an individual. -/
theorem an_immaterial_knower_is_barred_from_material_individuation_only_if_its_likeness_requires_natural_possession_of_the_same_matter
    (Kind : Type)
    (materialIndividual known likeness : Kind → Prop)
    (knowerMaterial : Prop)
    (immaterial : ¬ knowerMaterial)
    (assimilation : ∀ x, known x → likeness x)
    (restriction : ∀ x, materialIndividual x → likeness x → knowerMaterial)
    : ∀ x, materialIndividual x → ¬ known x := by
  exact fun x m k => immaterial (restriction _ m (assimilation _ k))

/-- ST I. 57.2, arg. 3 The numerical premise behind the dilemma. -/
theorem a_finite_stock_of_exclusive_species_cannot_serve_arbitrarily_many_distinct_individuals
    (objects forms : Finset Nat)
    (assignment : Nat → Nat)
    (more : forms.card < objects.card)
    (stock : ∀ x, x ∈ objects → assignment x ∈ forms)
    : ¬ (∀ x y, x ∈ objects → y ∈ objects → assignment x = assignment y → x = y) := by
  obtain ⟨x,y,hx,hy,d,e⟩ := fewer_forms_than_distinguishable_objects_force_some_one_form_to_serve_for_two_different_objects objects forms assignment more stock
  exact fun exclusive => d (exclusive _ _ hx hy e)

/-- ST I. 57.2, s. c. The person addressed by the psalm. -/
theorem a_commission_to_guard_an_individual_requires_knowledge_of_some_singular_object
    (Person Kind : Type)
    (guard : Person)
    (person : Kind)
    (individual : Kind → Prop)
    (guards knows : Person → Kind → Prop)
    (charge : guards guard person ∧ individual person)
    (practical : ∀ g p, guards g p → knows g p)
    : knows guard person ∧ ¬ (∀ g p, individual p → ¬ knows g p) := by
  have k := practical _ _ charge.1
  exact ⟨k,fun none => none _ _ charge.2 k⟩

/-- ST I. 57.2, s. c. A consequence for a shared guardian. -/
theorem one_guardian_can_know_two_individuals_as_its_charges_without_either_losing_individual_guardianship
    (people elect guardians : Nat)
    (assigned birth : Nat → Nat)
    (guards knows : Nat → Nat → Nat → Prop)
    (count : guardians = elect)
    (population : elect < people)
    (inRange : ∀ p, p < people → assigned p < guardians)
    (commission : ∀ p t, p < people → birth p ≤ t → guards (assigned p) p t)
    (practical : ∀ g p t, guards g p t → knows g p t)
    : ∃ p q g, p ≠ q ∧ knows g p (birth p) ∧ knows g q (birth q) := by
  have sharing := Lombard.a_guardian_for_each_soul_from_birth_is_compatible_with_two_people_having_the_same_guardian people elect guardians assigned birth guards count population inRange commission
  obtain ⟨p,q,g,_,_,d,a,b⟩ := sharing.2
  exact ⟨p,q,g,d,practical _ _ _ a,practical _ _ _ b⟩

/-- ST I. 57.2, co. The scriptural premise from angelic ministry. -/
theorem providing_for_a_particular_deed_requires_cognition_of_the_particular_deed_being_administered
    (Person Kind : Type)
    (minister : Person)
    (event : Kind)
    (singular : Kind → Prop)
    (provides knowsHere : Person → Kind → Prop)
    (ministry : provides minister event ∧ singular event)
    (responsibility : ∀ a e, provides a e → knowsHere a e)
    : (∃ a e, singular e ∧ knowsHere a e) ∧ ¬ (∀ a e, singular e → ¬ provides a e) := by
  exact ⟨⟨_,_,ministry.2,responsibility _ _ ministry.1⟩,fun none => none _ _ ministry.2 ministry.1⟩

/-- ST I. 57.2, co. The promise in Ecclesiastes. -/
theorem an_angel_who_reports_a_particular_promise_must_discriminate_it_even_if_the_speaker_claims_a_mistake
    (Person Kind : Type)
    (guardian : Person)
    (pledge : Kind)
    (reports distinguishes : Person → Kind → Prop)
    (calledMistake : Kind → Prop)
    (promise : reports guardian pledge)
    (excuse : calledMistake pledge)
    (testimony : ∀ a p, reports a p → distinguishes a p)
    : (calledMistake pledge ∧ distinguishes guardian pledge) ∧ ¬ (∀ p, calledMistake p → ¬ reports guardian p) := by
  exact ⟨⟨excuse,testimony _ _ promise⟩,fun cancel => cancel _ excuse promise⟩

/-- ST I. 57.2, co. An independent argument from a mover. -/
theorem an_intellectual_mover_of_this_orbit_must_know_the_particular_motion_it_directs
    (Kind : Type)
    (motion : Kind)
    (actualHere directedIntellectually knownByMover : Kind → Prop)
    (cosmology : actualHere motion ∧ directedIntellectually motion)
    (direction : ∀ m, directedIntellectually m → knownByMover m)
    : (∃ m, actualHere m ∧ knownByMover m) ∧ ¬ (∀ m, actualHere m → ¬ knownByMover m) := by
  have k := direction _ cosmology.2
  exact ⟨⟨_,cosmology.1,k⟩,fun none => none _ cosmology.1 k⟩

/-- ST I. 57.2, co. The predicted eclipse and its present occurrence. -/
theorem the_same_eclipse_calculation_does_not_distinguish_the_occurrence_here_and_now_without_an_index_of_the_actual_situation
    (Person Kind : Type)
    (actual elsewhere : Person)
    (calculation : Person → Kind)
    (hereNow : Person → Prop)
    (common : calculation actual = calculation elsewhere)
    (situation : hereNow actual ∧ ¬ hereNow elsewhere)
    : ¬ (∃ decide : Kind → Prop, (decide (calculation actual) ↔ hereNow actual) ∧ (decide (calculation elsewhere) ↔ hereNow elsewhere)) := by
  rintro ⟨decide,a,e⟩
  exact situation.2 (e.mp (common ▸ (a.mpr situation.1)))

/-- ST I. 57.2, co. A single power and different kinds of object. -/
theorem one_discriminating_power_can_compare_white_with_sweet_even_when_neither_of_two_external_senses_spans_that_pair
    (Person Kind : Type)
    (sight taste commonSense : Person)
    (white sweet : Kind)
    (registers : Person → Kind → Prop)
    (compares : Person → Kind → Kind → Prop)
    (eyes : registers sight white ∧ ¬ registers sight sweet)
    (tongue : registers taste sweet ∧ ¬ registers taste white)
    (shared : registers commonSense white ∧ registers commonSense sweet)
    (discrimination : ∀ p, compares p white sweet ↔ (registers p white ∧ registers p sweet))
    : compares commonSense white sweet ∧ ¬ compares sight white sweet ∧ ¬ compares taste white sweet := by
  exact ⟨(discrimination _).mpr shared,fun h => eyes.2 ((discrimination _).mp h).2,fun h => tongue.2 ((discrimination _).mp h).1⟩

/-- ST I. 57.2, co. Aristotle’s counterexample concerns Empedocles. -/
theorem aristotles_argument_against_empedocles_tests_whether_the_blessed_god_would_have_to_be_ignorant_of_strife
    (Person : Type)
    (god mortal : Person)
    (containsStrife knowsStrife : Person → Prop)
    (composition : containsStrife mortal ∧ ¬ containsStrife god)
    (likeByLike : ∀ x, knowsStrife x ↔ containsStrife x)
    : (knowsStrife mortal ∧ ¬ knowsStrife god) ∧ ¬ (knowsStrife mortal → knowsStrife god) := by
  have m := (likeByLike _).mpr composition.1
  have n := fun k => composition.2 ((likeByLike _).mp k)
  exact ⟨⟨m,n⟩,fun higher => n (higher m)⟩

/-- ST I. 57.2, co. From complete creation to singular representation. -/
theorem knowledge_of_two_individuals_of_one_nature_depends_on_the_representation_of_their_individuating_principles
    (Person Kind : Type)
    (first second : Person)
    (individual singularly : Person → Prop)
    (species nature individuator : Person → Kind)
    (matter form : Kind → Person → Prop)
    (individuals : individual first ∧ individual second)
    (common : nature first = nature second)
    (distinct : individuator first ≠ individuator second)
    (representation : ∀ x, individual x → matter (species x) x ∧ form (species x) x)
    (recognition : ∀ f x, matter f x → form f x → singularly x)
    : (singularly first ∧ singularly second) ∧ nature first = nature second ∧ first ≠ second := by
  have k := impressed_species_disclose_individuating_features Person Kind individual species matter form singularly representation recognition
  exact ⟨⟨k _ individuals.1,k _ individuals.2⟩,common,fun e => distinct (congrArg individuator e)⟩

/-- ST I. 57.2, ad 1 Why the human abstraction is universal. -/
theorem an_abstraction_that_discards_both_individual_indices_cannot_by_itself_recover_which_of_two_individuals_was_given
    (Person Kind : Type)
    (first second : Person)
    (abstraction indexOf : Person → Kind)
    (loss : abstraction first = abstraction second)
    (distinct : indexOf first ≠ indexOf second)
    : ¬ (∃ decode : Kind → Kind, decode (abstraction first) = indexOf first ∧ decode (abstraction second) = indexOf second) := by
  exact a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each Person Kind first second abstraction indexOf loss distinct

/-- ST I. 57.2, ad 2 A higher cause and its likeness. -/
theorem a_likeness_received_from_the_cause_of_both_form_and_matter_can_represent_an_individuating_condition_without_naturally_sharing_it
    (Kind : Type)
    (species formFeature matterFeature : Kind)
    (represents : Kind → Kind → Prop)
    (materiallyComposed : Kind → Prop)
    (exemplar : represents species formFeature ∧ represents species matterFeature)
    (received : ¬ materiallyComposed species)
    : (represents species formFeature ∧ represents species matterFeature) ∧ ¬ (∀ f, represents f matterFeature → materiallyComposed f) := by
  exact ⟨exemplar,fun general => received (general _ exemplar.2)⟩

/-- ST I. 57.2, ad 3 Applying the earlier universality result. -/
theorem a_universal_means_with_indexed_individual_features_can_distinguish_two_singulars_without_two_exclusive_forms
    (Person Kind : Type)
    (a b : Person)
    (commonForm : Kind)
    (applyTo : Kind → Person → Kind)
    (indexOf : Person → Kind)
    (adequacy : applyTo commonForm a = indexOf a ∧ applyTo commonForm b = indexOf b)
    (different : indexOf a ≠ indexOf b)
    : (applyTo commonForm a ≠ applyTo commonForm b ∧ a ≠ b) ∧ ¬ (∃ value, value = indexOf a ∧ value = indexOf b) := by
  have k := one_universal_means_can_supply_two_distinct_proper_answers_when_its_application_is_indexed_to_the_object Person Kind a b commonForm applyTo indexOf adequacy different
  exact ⟨⟨k.1,fun e => different (congrArg indexOf e)⟩,k.2⟩

end Aquinas.Prima
