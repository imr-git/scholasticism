import Scholasticism.Aquinas.PersistenceAcquisitionAndChange

namespace Aquinas.Prima

/-- ST I. 10.1, arg. 1 Does an unbounded life lack a perfection?. -/
theorem the_negative_definition_would_imply_defect_if_every_negative_term_denoted_a_missing_due_good
    (unbounded defect perfect : Prop)
    (negation : unbounded → defect)
    (eternity : perfect)
    (measure : perfect → ¬ defect)
    : ¬ unbounded := fun h => measure eternity (negation h)

/-- ST I. 10.1, arg. 2 Being and living. -/
theorem defining_duration_generically_by_a_living_subject_requires_a_restriction_of_its_scope
    (Kind : Type)
    (stone : Kind)
    (endures lives : Kind → Prop)
    (caseOfDuration : endures stone ∧ ¬ lives stone)
    : ¬ (∀ k, endures k → lives k) := fun all => caseOfDuration.2 (all _ caseOfDuration.1)

/-- ST I. 10.1, arg. 3 May eternity be called whole?. -/
theorem a_simple_eternity_cannot_be_a_whole_in_the_exclusively_partitive_sense
    (whole simple parts : Prop)
    (partitive : whole → parts)
    (subject : simple)
    (simplicity : simple → ¬ parts)
    : ¬ whole := fun h => simplicity subject (partitive h)

/-- ST I. 10.1, arg. 4 The plural days of Micah and times of Paul. -/
theorem distinct_scriptural_days_would_exclude_simultaneous_possession_on_a_literal_temporal_reading
    (Kind : Type)
    (early late : Kind)
    (day : Kind → Prop)
    (together : Kind → Kind → Prop)
    (plural : day early ∧ day late ∧ early ≠ late)
    (succession : ∀ x y, day x → day y → x ≠ y → ¬ together x y)
    : ¬ (∀ x y, day x → day y → together x y) := fun all => succession _ _ plural.1 plural.2.1 plural.2.2 (all _ _ plural.1 plural.2.1)

/-- ST I. 10.1, arg. 5 Does perfect add a further condition?. -/
theorem the_adjective_perfect_is_redundant_if_it_has_exactly_the_same_extension_as_whole
    (Kind : Type)
    (whole perfect : Kind → Prop)
    (identity : ∀ k, whole k ↔ perfect k)
    : ∀ k, (whole k ∧ perfect k) ↔ whole k := fun k => ⟨And.left,fun h => ⟨h,(identity _).1 h⟩⟩

/-- ST I. 10.1, arg. 6 What a possession has to do with duration. -/
theorem the_objection_excludes_possession_only_by_reading_it_as_a_predicate_disjoint_from_duration
    (Kind : Type)
    (eternity : Kind)
    (duration possession : Kind → Prop)
    (measures : duration eternity)
    (disjoint : ∀ k, possession k → ¬ duration k)
    : ¬ possession eternity := fun h => disjoint _ h measures

/-- ST I. 10.1, co. How cognition of time supplies a route to eternity. -/
theorem the_numbering_of_before_and_after_requires_distinct_phases_of_motion
    (Kind : Type)
    (prior later : Kind)
    (occurs : Kind → Prop)
    (before : Kind → Kind → Prop)
    (motion : occurs prior ∧ occurs later ∧ before prior later)
    (strict : ∀ k, ¬ before k k)
    : prior ≠ later ∧ (∃ x y, occurs x ∧ occurs y ∧ before x y) := ⟨fun e => strict _ (e ▸ motion.2.2),⟨prior,later,motion⟩⟩

/-- ST I. 10.1, ad 1 How the definition of a point works. -/
theorem a_negative_characterization_can_identify_a_simple_subject_without_predicating_a_defect
    (Kind : Type)
    (point : Kind)
    (hasPart deficient : Kind → Prop)
    (indivisible : ¬ hasPart point)
    (complete : ¬ deficient point)
    : ¬ (∀ k, ¬ hasPart k → deficient k) := fun all => complete (all _ indivisible)

/-- ST I. 10.1, ad 2 The operative term in Boethius. -/
theorem life_licenses_an_inference_to_operation_that_a_bare_attribution_of_being_does_not
    (Kind : Type)
    (agent stone : Kind)
    (existsHere lives operates : Kind → Prop)
    (active : lives agent)
    (principle : ∀ k, lives k → operates k)
    (contrast : existsHere stone ∧ ¬ operates stone)
    : operates agent ∧ ¬ (∀ k, existsHere k → operates k) := ⟨principle _ active,fun all => contrast.2 (all _ contrast.1)⟩

/-- ST I. 10.1, ad 3 Wholeness as completeness. -/
theorem wholeness_as_lacking_nothing_does_not_commit_the_definition_to_composition
    (Kind : Type)
    (life : Kind)
    (complete hasParts : Kind → Prop)
    (fullness : complete life)
    (simple : ¬ hasParts life)
    : ¬ (∀ k, complete k → hasParts k) := fun all => simple (all _ fullness)

/-- ST I. 10.1, ad 4 Scriptural temporal names. -/
theorem temporal_terms_can_be_predicated_metaphorically_without_implying_succession_in_the_subject
    (Kind : Type)
    (saying : Kind)
    (predicated literal : Kind → Prop)
    (scripture : predicated saying)
    (subject : ¬ literal saying)
    : ¬ (∀ k, predicated k → literal k) := fun all => subject (all _ scripture)

/-- ST I. 10.1, ad 5 Why both qualifications are needed. -/
theorem simultaneity_and_perfection_rule_out_time_and_its_instant_for_different_reasons
    (Kind : Type)
    (time instant : Kind)
    (simultaneous complete : Kind → Prop)
    (timeCase : ¬ simultaneous time)
    (instantCase : simultaneous instant ∧ ¬ complete instant)
    : ¬ (simultaneous time ∧ complete time) ∧ ¬ (simultaneous instant ∧ complete instant) ∧ ¬ (∀ k, simultaneous k → complete k) := ⟨fun h => timeCase h.1,fun h => instantCase.2 h.2,fun all => instantCase.2 (all _ instantCase.1)⟩

/-- ST I. 10.1, ad 6 What the possession expresses. -/
theorem possession_names_a_stability_that_excludes_lapse_in_the_life_possessed
    (Kind : Type)
    (held lost : Kind → Prop)
    (firm : ∀ k, held k)
    (permanence : ∀ k, held k → ¬ lost k)
    : ¬ (∃ k, lost k) := fun ⟨k,h⟩ => permanence _ (firm _) h

/-- ST I. 10.2, arg. 1 The maker of eternity. -/
theorem taking_the_stationary_now_to_make_eternity_as_an_effect_makes_a_created_predicate_of_it
    (Kind : Type)
    (god eternity : Kind)
    (made : Kind → Prop)
    (interpretation : made eternity)
    (uncreated : ¬ made god)
    : god ≠ eternity := fun e => uncreated (e.symm ▸ interpretation)

/-- ST I. 10.2, arg. 2 Before and beyond eternity. -/
theorem being_before_or_beyond_what_measures_one_would_violate_the_objectors_limit_on_measurement
    (beforeMeasure afterMeasure measured : Prop)
    (texts : beforeMeasure ∧ afterMeasure)
    (bounds : measured → ¬ beforeMeasure ∧ ¬ afterMeasure)
    : ¬ measured := fun h => (bounds h).1 texts.1

/-- ST I. 10.2, arg. 3 The objection from measuring. -/
theorem an_external_measure_of_eternity_would_require_god_to_be_measured_by_something_other
    (Kind : Type)
    (god : Kind)
    (measures : Kind → Kind → Prop)
    (eternal : Prop)
    (external : eternal → (∃ m, m ≠ god ∧ measures m god))
    (unlimited : ∀ m, m ≠ god → ¬ measures m god)
    : ¬ eternal := fun h => by obtain ⟨m,d,applied⟩ := external h; exact unlimited _ d applied

/-- ST I. 10.2, arg. 4 Past, present and future predication. -/
theorem tense_in_scripture_would_imply_divine_succession_if_verbal_tense_located_a_change_in_the_subject
    (tensed divineSuccession eternal : Prop)
    (usage : tensed)
    (literal : tensed → divineSuccession)
    (definition : eternal → ¬ divineSuccession)
    : ¬ eternal := fun h => definition h (literal usage)

/-- ST I. 10.2, s. c. The three persons in the Quicumque. -/
theorem the_creedal_threefold_predication_assigns_eternity_to_each_named_person
    (Person : Type)
    (father son spirit : Person)
    (eternal : Person → Prop)
    (creed : eternal father ∧ eternal son ∧ eternal spirit)
    : ∀ p, (p = father ∨ p = son ∨ p = spirit) → eternal p := by intro p listed; rcases listed with h | h | h <;> subst p; exact creed.1; exact creed.2.1; exact creed.2.2

/-- ST I. 10.2, co. From eternal to being one’s own eternity. -/
theorem identity_with_the_uniform_act_of_being_supplies_the_step_beyond_ordinary_eternal_predication
    (Kind : Type)
    (god : Kind)
    (being duration : Kind → Kind)
    (fixed eternal : Kind → Prop)
    (unchanging : fixed god)
    (criterion : ∀ k, fixed k → eternal k)
    (subsistence : god = being god)
    (uniform : ∀ k, fixed k → being k = duration k)
    : eternal god ∧ duration god = god := by have result := divine_duration_is_its_own_eternity Kind god being duration fixed eternal unchanging criterion subsistence uniform; exact ⟨result.1,result.2.symm⟩

/-- ST I. 10.2, ad 1 Two objects for the verbs of making. -/
theorem making_an_apprehension_and_communicating_a_participation_do_not_make_the_divine_reality
    (Kind : Type)
    (concept participation god : Kind)
    (made : Kind → Prop)
    (apprehension : made concept)
    (gift : made participation)
    (divine : ¬ made god)
    : concept ≠ god ∧ participation ≠ god := ⟨fun e => divine (e ▸ apprehension),fun e => divine (e ▸ gift)⟩

/-- ST I. 10.2, ad 2 Two readings of Exodus. -/
theorem every_assigned_age_can_be_exceeded_without_postulating_a_time_after_divine_eternity

    : (∀ n : Nat, ∃ k : Nat, n < k) ∧ ¬ (∃ k : Nat, ∀ n : Nat, n ≤ k) := a_sufficiently_long_finite_segment_for_each_construction_does_not_give_one_segment_for_every_construction

/-- ST I. 10.2, ad 3 The measure in our apprehension. -/
theorem identity_of_measure_and_measured_excludes_a_distinct_external_standard
    (Kind : Type)
    (god eternity : Kind)
    (standard : Kind → Prop)
    (identity : eternity = god)
    (specification : ∀ k, standard k → k = eternity)
    : ¬ (∃ k, standard k ∧ k ≠ god) := fun ⟨k,h,d⟩ => d ((specification _ h).trans identity)

/-- ST I. 10.2, ad 4 What makes tensed verbs applicable. -/
theorem distinct_tenses_can_refer_to_different_times_included_in_one_unchanged_eternity
    (Kind : Type)
    (past future : Kind)
    (included : Kind → Prop)
    (divineState : Kind → Nat)
    (scope : included past ∧ included future)
    (tenses : past ≠ future)
    (stable : divineState past = divineState future)
    : ∃ x y, x ≠ y ∧ included x ∧ included y ∧ divineState x = divineState y := ⟨past,future,tenses,scope.1,scope.2,stable⟩

/-- ST I. 10.2, s. c. A distinction in Lombard’s appropriation of eternity. -/
theorem the_sons_credal_eternity_excludes_identifying_eternity_with_being_unbegotten
    (Person : Type)
    (father son : Person)
    (eternal born unbegotten : Person → Prop)
    (paternity : unbegotten father)
    (creed : eternal son)
    (generation : born son)
    (opposition : ∀ p, unbegotten p → ¬ born p)
    : unbegotten father ∧ ¬ (∀ p, eternal p → unbegotten p) := Lombard.the_appropriation_of_eternity_to_the_father_cannot_convert_eternity_into_lack_of_origin father son eternal born unbegotten paternity creed generation opposition

end Aquinas.Prima
