import Scholasticism.Aquinas.TheSubjectThatSensesAndTheObjectThatItApprehends

namespace Aquinas.Prima

/-- ST I. 77.6, arg. 1 From one simple source. -/
theorem a_rule_limiting_each_simple_source_to_one_effect_would_preclude_the_diverse_powers_of_the_soul
    (Person Kind : Type)
    (soul : Person)
    (sight hearing : Kind)
    (simple : Person → Prop)
    (originates : Person → Kind → Prop)
    (one : simple soul)
    (many : sight ≠ hearing)
    (uniqueEffect : ∀ s p q, simple s → originates s p → originates s q → p = q)
    : ¬ (originates soul sight ∧ originates soul hearing) ∧ ¬ (∀ p, originates soul p) := by
  have n := fun x y => many (uniqueEffect _ _ _ one x y)
  exact ⟨fun h => n h.1 h.2,fun all => n (all _) (all _)⟩

/-- ST I. 77.6, arg. 2 The proposed elimination of every cause. -/
theorem excluding_all_four_causes_would_exclude_derivation_of_a_power_from_the_essence
    (Person Kind : Type)
    (soul : Person)
    (faculty : Kind)
    (source material formal active final : Person → Kind → Prop)
    (classification : ∀ x f, source x f → material x f ∨ formal x f ∨ active x f ∨ final x f)
    (exclusions : ¬ material soul faculty ∧ ¬ formal soul faculty ∧ ¬ active soul faculty ∧ ¬ final soul faculty)
    : ¬ source soul faculty := by
  intro h
  rcases classification _ _ h with m | f | e | t
  · exact exclusions.1 m
  · exact exclusions.2.1 f
  · exact exclusions.2.2.1 e
  · exact exclusions.2.2.2 t

/-- ST I. 77.6, arg. 3 Does emanation name a movement. -/
theorem the_exclusion_of_self_motion_reaches_the_production_of_powers_only_if_every_such_origin_is_a_change_of_the_soul
    (Person Kind : Type)
    (soul : Person)
    (power : Kind)
    (changes : Person → Prop)
    (results : Kind → Person → Prop)
    (immobile : ¬ changes soul)
    (bridge : ∀ p s, results p s → changes s)
    : ¬ results power soul ∧ ¬ (∀ p, results p soul) := by
  have n := fun h => immobile (bridge power soul h)
  exact ⟨n,fun all => n (all _)⟩

/-- ST I. 77.6, s. c. A definition naming its subject. -/
theorem a_natural_property_has_a_source_named_by_its_account_given_the_causal_rule_for_proper_accidents
    (Person Kind : Type)
    (soul : Person)
    (faculty : Kind)
    (proper names causes : Kind → Person → Prop)
    (natural : proper faculty soul)
    (definition : ∀ f s, proper f s → names f s)
    (dependence : ∀ f s, proper f s → names f s → causes f s)
    : names faculty soul ∧ causes faculty soul := by
  have h := definition _ _ natural
  exact ⟨h,dependence _ _ natural h⟩

/-- ST I. 77.6, co. Two orders of actuality. -/
theorem a_substantial_form_actualizes_a_recipient_without_prior_actual_being_whereas_a_quality_requires_an_already_actual_subject
    (Kind : Type)
    (matter : Kind)
    (hot quantified accidental actual awaitsFirst : Kind → Prop)
    (initial : awaitsFirst matter)
    (qualities : ∀ x, hot x ∨ quantified x → accidental x)
    (needsSubject : ∀ x, accidental x → actual x)
    (priority : ∀ x, awaitsFirst x → ¬ actual x)
    : (¬ accidental matter ∧ ¬ (hot matter ∨ quantified matter)) ∧ ¬ (∃ x, awaitsFirst x ∧ accidental x) := by
  have h := a_subject_cannot_already_be_hot_or_quantified_at_a_stage_that_still_awaits_its_first_substantial_actuality Kind matter hot quantified accidental actual awaitsFirst initial qualities needsSubject priority
  exact ⟨h,fun ⟨x,f,a⟩ => priority _ f (needsSubject _ a)⟩

/-- ST I. 77.6, co. Receptive in potency, productive in act. -/
theorem one_subject_can_receive_a_proper_quality_and_a_foreign_quality_without_producing_the_foreign_one
    (Person Kind : Type)
    (recipient external : Person)
    (proper foreign : Kind)
    (receives produces : Person → Kind → Prop)
    (own : receives recipient proper ∧ produces recipient proper)
    (acquired : receives recipient foreign ∧ produces external foreign ∧ ¬ produces recipient foreign)
    : (receives recipient proper ∧ receives recipient foreign ∧ proper ≠ foreign) ∧ recipient ≠ external ∧ ¬ (∀ s q, receives s q → produces s q) := by
  exact ⟨⟨own.1,acquired.1,fun e => acquired.2.2 (e ▸ own.2)⟩,fun e => acquired.2.2 (e ▸ acquired.2.1),fun all => acquired.2.2 (all _ _ acquired.1)⟩

/-- ST I. 77.6, co. The common source of two classes of power. -/
theorem both_classes_of_power_originate_in_the_soul_even_when_the_living_composite_is_their_subject
    (Person Kind : Type)
    (soul composite : Person)
    (sight : Kind)
    (bearer : Kind → Person)
    (rooted : Kind → Person → Prop)
    (actualThrough : Person → Person → Prop)
    (subjects : ∀ p, bearer p = soul ∨ bearer p = composite)
    (own : actualThrough soul soul)
    (living : actualThrough composite soul)
    (derivation : ∀ p x, actualThrough (bearer p) x → rooted p x)
    (organ : bearer sight = composite)
    (different : composite ≠ soul)
    : (∀ p, rooted p soul) ∧ (rooted sight soul ∧ bearer sight ≠ soul) ∧ ¬ (∀ p, rooted p soul → bearer p = soul) := by
  have h := the_essence_of_the_soul_is_the_root_of_both_kinds_of_power Person Kind soul composite bearer rooted actualThrough subjects own living derivation
  have d := fun e => different (organ.symm.trans e)
  exact ⟨h,⟨h _,d⟩,fun all => d (all _ (h _))⟩

/-- ST I. 77.6, ad 1 Order and diversity in reception. -/
theorem a_difference_of_recipients_or_an_order_of_outputs_can_individuate_effects_of_one_source
    (Person Kind : Type)
    (soul : Person)
    (first second : Kind)
    (originates : Person → Kind → Prop)
    (organ : Kind → Person)
    (rank : Kind → Nat)
    (common : originates soul first ∧ originates soul second)
    (alternatives : organ first ≠ organ second ∨ rank first < rank second)
    : (originates soul first ∧ originates soul second ∧ first ≠ second) ∧ ¬ (∀ x y, originates soul x → originates soul y → x = y) := by
  have d : first ≠ second := by
    intro eq
    rcases alternatives with organs | ordered
    · exact organs (congrArg organ eq)
    · exact Nat.lt_irrefl _ (eq ▸ ordered)
  exact ⟨⟨common.1,common.2,d⟩,fun all => d (all _ _ common.1 common.2)⟩

/-- ST I. 77.6, ad 2 Three senses of cause. -/
theorem the_soul_can_be_an_active_and_final_principle_of_every_power_but_a_receiving_subject_of_only_some
    (Kind : Type)
    (intellect sight : Kind)
    (active final receptive : Kind → Prop)
    (ends : ∀ p, active p ∧ final p)
    (direct : receptive intellect)
    (organic : ¬ receptive sight)
    : (active sight ∧ final sight ∧ ¬ receptive sight) ∧ intellect ≠ sight ∧ ¬ (∀ p, active p → receptive p) := by
  exact ⟨⟨(ends _).1,(ends _).2,organic⟩,fun e => organic (e ▸ direct),fun all => organic (all _ (ends _).1)⟩

/-- ST I. 77.6, ad 3 Light and color in the comparison. -/
theorem a_natural_consequence_can_be_simultaneous_with_its_source_without_requiring_a_transition_in_its_subject
    (Kind : Type)
    (light color : Kind)
    (onset : Kind → Nat)
    (derives : Kind → Kind → Prop)
    (changes : Kind → Prop)
    (natural : derives color light)
    (simultaneous : onset color = onset light)
    (noChange : ¬ changes light)
    : (derives color light ∧ ¬ onset light < onset color) ∧ ¬ (∀ p s, derives p s → changes s) := by
  exact ⟨⟨natural,fun h => Nat.lt_irrefl _ (simultaneous ▸ h)⟩,fun all => noChange (all _ _ natural)⟩

end Aquinas.Prima
