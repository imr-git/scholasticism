import Scholasticism.Lombard.PresenceAndForesightArguments
import Scholasticism.Aquinas.FiniteExtensionsAndSuccessiveMultitudes

namespace Aquinas.Prima

/-- ST I. 8.1, arg. 1 In what sense is the Lord above the nations?. -/
theorem reading_the_psalms_exaltation_as_spatial_exclusion_rules_out_presence_under_that_reading
    (Kind : Type)
    (nation : Kind)
    (above present : Kind → Prop)
    (psalm : above nation)
    (interpretation : ∀ k, above k → ¬ present k)
    : ¬ (∀ k, present k) := fun all => interpretation _ psalm (all _)

/-- ST I. 8.1, arg. 2 The direction of containment. -/
theorem if_every_instance_of_being_in_were_containment_the_uncontained_would_be_nowhere
    (Kind : Type)
    (inThing containedBy : Kind → Prop)
    (corporealReading : ∀ k, inThing k → containedBy k)
    (unlimited : ∀ k, ¬ containedBy k)
    : ¬ (∃ k, inThing k) := fun ⟨k,h⟩ => unlimited _ (corporealReading _ h)

/-- ST I. 8.1, arg. 3 The reach of a powerful agent. -/
theorem a_remote_effect_would_block_the_inference_from_effect_to_presence_if_the_agent_were_locally_absent
    (Kind : Type)
    (distant : Kind)
    (effected present : Kind → Prop)
    (range : effected distant ∧ ¬ present distant)
    : ¬ (∀ k, effected k → present k) := fun all => range.2 (all _ range.1)

/-- ST I. 8.1, arg. 4 Light and darkness. -/
theorem the_objectors_reading_of_the_demon_case_supplies_one_counterexample_to_unrestricted_presence
    (Kind : Type)
    (demon : Kind)
    (thing dark present : Kind → Prop)
    (instanceOfNature : thing demon)
    (paul : dark demon)
    (reading : ∀ k, dark k → ¬ present k)
    : ¬ (∀ k, thing k → present k) := fun all => reading _ paul (all _ instanceOfNature)

/-- ST I. 8.1, s. c. Isaiah’s appeal to works done within us. -/
theorem the_application_of_isaiah_reaches_each_recipient_under_the_rule_of_immediate_operation
    (Kind : Type)
    (creature worksIn present : Kind → Prop)
    (divineAction : ∀ k, creature k → worksIn k)
    (contact : ∀ k, worksIn k → present k)
    : ∀ k, creature k → present k := fun k h => contact _ (divineAction _ h)

/-- ST I. 8.1, co. Conservation beyond the onset. -/
theorem the_conservation_of_a_later_effect_requires_presence_at_the_later_time
    (Kind : Type)
    (god subject : Kind)
    (first later : Nat)
    (existsAt : Kind → Nat → Prop)
    (sustains present : Kind → Kind → Nat → Prop)
    (existsFirst : existsAt subject first)
    (existsLater : existsAt subject later)
    (distinct : first ≠ later)
    (conservation : ∀ k t, existsAt k t → sustains god k t)
    (contact : ∀ a k t, sustains a k t → present a k t)
    : present god subject first ∧ present god subject later ∧ first ≠ later := by have stages := immediate_conservation_entails_presence Kind Nat god existsAt sustains present conservation contact; exact ⟨(stages _ _ existsFirst).2,(stages _ _ existsLater).2,distinct⟩

/-- ST I. 8.1, ad 1 Excellence above and agency within. -/
theorem excellence_and_causal_presence_can_hold_with_respect_to_the_same_creature
    (Kind : Type)
    (creature : Kind)
    (surpasses causesBeing present : Kind → Prop)
    (excellence : surpasses creature)
    (creation : causesBeing creature)
    (relation : ∀ k, causesBeing k → present k)
    : (surpasses creature ∧ present creature) ∧ ¬ (∀ k, surpasses k → ¬ present k) := by have here := relation _ creation; exact ⟨⟨excellence,here⟩,fun all => all _ excellence here⟩

/-- ST I. 8.1, ad 2 The soul and the body. -/
theorem the_analogy_with_the_soul_reverses_the_containment_relation
    (Kind : Type)
    (soul body : Kind)
    (actsIn contains : Kind → Kind → Prop)
    (agency : actsIn soul body)
    (order : contains soul body ∧ ¬ contains body soul)
    : ¬ (∀ x y, actsIn x y → contains y x) ∧ contains soul body := ⟨fun all => order.2 (all _ _ agency),order.1⟩

/-- ST I. 8.1, ad 3 Two senses of distance. -/
theorem distance_from_an_active_cause_requires_a_medium_while_dissimilarity_can_remain
    (Kind : Type)
    (x : Kind)
    (agentDistant viaMedium dissimilar : Kind → Prop)
    (remote : ∀ k, agentDistant k → viaMedium k)
    (immediate : ¬ viaMedium x)
    (unlike : dissimilar x)
    : ¬ agentDistant x ∧ dissimilar x := ⟨fun h => immediate (remote _ h),unlike⟩

/-- ST I. 8.1, ad 4 The respect in which a demon is a thing. -/
theorem causing_a_nature_does_not_entail_causing_its_disorder
    (Kind : Type)
    (nature disorder : Kind)
    (caused : Kind → Prop)
    (being : caused nature)
    (fault : ¬ caused disorder)
    : nature ≠ disorder ∧ (∃ k, ¬ caused k) := ⟨fun e => fault (e ▸ being),⟨disorder,fault⟩⟩

/-- ST I. 8.2, arg. 1 Boethius on incorporeal subjects. -/
theorem boethiuss_restriction_on_bodily_location_blocks_ubiquity_only_on_a_dimensional_reading
    (Kind : Type)
    (site : Kind)
    (dimensional present : Kind → Prop)
    (boethius : ¬ dimensional site)
    (definition : ∀ k, present k → dimensional k)
    : ¬ (∀ k, present k) := fun all => boethius (definition site (all site))

/-- ST I. 8.2, arg. 2 An instant, a point and a fixed position. -/
theorem one_fixed_coordinate_precludes_two_distinct_locations_only_for_an_indivisible_with_that_coordinate
    (Kind : Type)
    (here there coordinate : Kind)
    (present : Kind → Prop)
    (distinct : here ≠ there)
    (location : ∀ p, present p → p = coordinate)
    : ¬ (present here ∧ present there) := fun ⟨h,t⟩ => distinct ((location _ h).trans (location _ t).symm)

/-- ST I. 8.2, arg. 3 The whole at one place. -/
theorem exhaustion_of_a_things_quantity_at_one_place_excludes_another_place_under_the_objectors_assumption
    (Kind : Type)
    (here there : Kind)
    (whole present : Kind → Prop)
    (noParts : whole here)
    (distinct : there ≠ here)
    (entire : ∀ h k, whole h → present k → k = h)
    : ¬ (∀ k, present k) := fun all => distinct (entire _ _ noParts (all _))

/-- ST I. 8.2, s. c. Jeremiah’s heaven and earth. -/
theorem jeremiahs_heaven_and_earth_cover_every_place_only_with_the_intended_exhaustive_reading
    (Kind : Type)
    (heaven earth filled : Kind → Prop)
    (division : ∀ p, heaven p ∨ earth p)
    (one : ∀ p, heaven p → filled p)
    (two : ∀ p, earth p → filled p)
    : ∀ p, filled p := fun p => (division p).elim (one p) (two p)

/-- ST I. 8.2, co. The conservation reading in Lombard and Aquinas. -/
theorem sustaining_a_created_place_and_occupying_it_as_a_body_have_distinct_conditions
    (Kind : Type)
    (site : Kind)
    (existsHere sustained occupied : Kind → Prop)
    (places : ∀ k, existsHere k)
    (creation : ∀ k, existsHere k → sustained k)
    (noBody : ¬ occupied site)
    : (∀ k, sustained k) ∧ ¬ (∀ k, sustained k → occupied k) := Lombard.the_reported_causal_reading_of_ubiquity_distinguishes_sustaining_each_place_from_occupying_it site existsHere sustained occupied places creation noBody

/-- ST I. 8.2, ad 1 Contact through power. -/
theorem effective_contact_with_a_place_can_obtain_without_dimensional_contact
    (Kind : Type)
    (place : Kind)
    (effective dimensional : Kind → Prop)
    (operation : effective place)
    (incorporeal : ¬ dimensional place)
    : ¬ (∀ p, effective p → dimensional p) := fun all => incorporeal (all _ operation)

/-- ST I. 8.2, ad 2 Indivisible within and outside a continuum. -/
theorem a_two_place_range_of_power_needs_no_single_coordinate_of_a_point
    (Kind : Type)
    (here there : Kind)
    (reaches : Kind → Prop)
    (one : reaches here)
    (two : reaches there)
    (distinct : here ≠ there)
    : ¬ (∃ coordinate, ∀ p, reaches p → p = coordinate) := fun ⟨c,all⟩ => distinct ((all _ one).trans (all _ two).symm)

/-- ST I. 8.2, ad 3 A whitened surface. -/
theorem the_complete_character_of_whiteness_can_belong_to_each_part_without_the_entire_whitened_extent_fitting_in_each
    (Kind : Type)
    (part : Kind)
    (exhibits containsAll : Kind → Prop)
    (white : exhibits part)
    (properPart : ¬ containsAll part)
    : ∃ p, exhibits p ∧ ¬ containsAll p := ⟨part,white,properPart⟩

end Aquinas.Prima
