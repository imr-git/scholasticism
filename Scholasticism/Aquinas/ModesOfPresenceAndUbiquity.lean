import Scholasticism.Aquinas.ImmediateAgencyAndLocation

namespace Aquinas.Prima

/-- ST I. 8.3, arg. 1 Whose essence is meant?. -/
theorem the_objection_reads_presence_by_essence_as_being_a_constituent_of_the_patient
    (Kind : Type)
    (stone : Kind)
    (essentialPresence constituent : Kind → Prop)
    (interpretation : ∀ k, essentialPresence k → constituent k)
    (simplicity : ¬ constituent stone)
    : ¬ (∀ k, essentialPresence k) := fun all => simplicity (interpretation _ (all _))

/-- ST I. 8.3, arg. 2 The proposed redundancy. -/
theorem defining_two_kinds_of_presence_as_the_same_absence_of_distance_makes_them_coextensive
    (Kind : Type)
    (byEssence byPresence nonabsent : Kind → Prop)
    (one : ∀ k, byEssence k ↔ nonabsent k)
    (two : ∀ k, byPresence k ↔ nonabsent k)
    : ∀ k, byEssence k ↔ byPresence k := fun k => (one k).trans (two k).symm

/-- ST I. 8.3, arg. 3 Three principles of an effect. -/
theorem the_objection_transfers_the_usage_of_knowledge_and_will_to_power_on_a_parity_principle
    (Kind : Type)
    (knowledge will power : Kind)
    (principle licenses : Kind → Prop)
    (three : principle knowledge ∧ principle will ∧ principle power)
    (use : ¬ licenses knowledge)
    (parity : ∀ x y, principle x → principle y → licenses x → licenses y)
    : ¬ licenses power := fun h => use (parity power knowledge three.2.2 three.1 h)

/-- ST I. 8.3, arg. 4 Grace and another added perfection. -/
theorem treating_superaddition_as_the_whole_reason_for_special_presence_extends_the_rule_to_other_perfections
    (Kind : Type)
    (grace learning : Kind)
    (superadded special : Kind → Prop)
    (cases : superadded grace ∧ superadded learning)
    (rule : ∀ k, superadded k → special k)
    : special grace ∧ special learning := ⟨rule _ cases.1,rule _ cases.2⟩

/-- ST I. 8.3, s. c. The ordinary and familiar modes. -/
theorem gregorys_testimony_distinguishes_universal_presence_and_the_special_gift
    (Person : Type)
    (p : Person)
    (present possesses lovesGod : Person → Prop)
    (common : present p)
    (absence : ¬ lovesGod p)
    (grace : ∀ q, possesses q → lovesGod q)
    : ∃ q, present q ∧ ¬ possesses q := Lombard.universal_presence_need_not_include_sanctifying_possession p present possesses lovesGod common absence grace

/-- ST I. 8.3, co. The king and the house. -/
theorem a_king_and_a_witness_separate_power_sight_and_substantial_presence
    (Kind : Type)
    (district room : Kind)
    (governed seen located : Kind → Prop)
    (king : governed district ∧ ¬ seen district)
    (house : seen room ∧ ¬ located room)
    : ¬ (∀ k, governed k → seen k) ∧ ¬ (∀ k, seen k → located k) := ⟨fun all => king.2 (all _ king.1),fun all => house.2 (all _ house.1)⟩

/-- ST I. 8.3, co. Why the three universal claims are needed. -/
theorem universal_rule_providential_knowledge_and_immediate_creation_answer_three_independent_restrictions
    (Kind : Type)
    (visible lower later : Kind)
    (rule seen caused : Kind → Prop)
    (universals : (∀ k, rule k) ∧ (∀ k, seen k) ∧ (∀ k, caused k))
    : ¬ (¬ rule visible ∨ ¬ seen lower ∨ ¬ caused later) := fun h => h.elim (fun no => no (universals.1 _)) (fun rest => rest.elim (fun no => no (universals.2.1 _)) (fun no => no (universals.2.2 _)))

/-- ST I. 8.3, ad 1 The agent and the constituent. -/
theorem the_agents_own_substantial_presence_is_compatible_with_its_exclusion_from_the_patients_essence
    (Kind : Type)
    (creature : Kind)
    (immediate present constituent : Kind → Prop)
    (cause : immediate creature)
    (contact : ∀ k, immediate k → present k)
    (distinct : ¬ constituent creature)
    : present creature ∧ ¬ constituent creature := ⟨contact _ cause,distinct⟩

/-- ST I. 8.3, ad 2 What lies in someone’s sight. -/
theorem the_household_witness_refutes_the_equation_of_sight_and_substantial_position
    (Kind : Type)
    (district room : Kind)
    (governed seen located : Kind → Prop)
    (king : governed district ∧ ¬ seen district)
    (house : seen room ∧ ¬ located room)
    : ¬ (∀ k, seen k → located k) := (a_king_and_a_witness_separate_power_sight_and_substantial_presence Kind district room governed seen located king house).2

/-- ST I. 8.3, ad 3 Object in knower and agent acting on patient. -/
theorem the_direction_of_intentional_presence_differs_from_the_reach_of_active_power
    (Kind : Type)
    (agent object : Kind)
    (inMind actsOn : Kind → Kind → Prop)
    (knowledge : inMind object agent)
    (outward : actsOn agent object)
    (asymmetry : ¬ inMind agent object)
    : inMind object agent ∧ actsOn agent object ∧ ¬ (∀ x y, actsOn x y → inMind x y) := ⟨knowledge,outward,fun all => asymmetry (all _ _ outward)⟩

/-- ST I. 8.3, ad 4 What marks out grace. -/
theorem the_kind_of_presence_by_grace_depends_on_an_operation_with_a_divine_object
    (Kind : Type)
    (gift : Kind)
    (added knowsAndLoves special : Kind → Prop)
    (other : added gift ∧ ¬ knowsAndLoves gift)
    (criterion : ∀ k, special k → knowsAndLoves k)
    : added gift ∧ ¬ special gift := ⟨other.1,fun h => other.2 (criterion _ h)⟩

/-- ST I. 8.4, arg. 1 Universal form and prime matter. -/
theorem instantiation_throughout_a_domain_yields_the_objectors_counterexample_only_if_it_counts_as_primary_presence
    (Kind : Type)
    (god matter : Kind)
    (occurs : Kind → Kind → Prop)
    (everywhere : Kind → Prop)
    (distinct : matter ≠ god)
    (instantiation : ∀ k, occurs matter k)
    (transfer : ∀ x, (∀ k, occurs x k) → everywhere x)
    : ∃ x, x ≠ god ∧ everywhere x := ⟨matter,distinct,transfer _ instantiation⟩

/-- ST I. 8.4, arg. 2 The number in the things numbered. -/
theorem the_objector_reads_a_single_number_of_the_whole_into_every_numbered_member
    (Kind : Type)
    (member countIn : Kind → Prop)
    (world : ∀ k, member k)
    (inEach : ∀ k, member k → countIn k)
    : ∀ k, countIn k := fun k => inEach _ (world _)

/-- ST I. 8.4, arg. 3 The total physical universe. -/
theorem the_absence_of_a_place_outside_the_universe_proves_only_coverage_of_current_places
    (Kind : Type)
    (existing inside : Kind → Prop)
    (noOutside : ¬ (∃ k, existing k ∧ ¬ inside k))
    : ∀ k, existing k → inside k := fun k e => Classical.byContradiction (fun h => noOutside ⟨k,e,h⟩)

/-- ST I. 8.4, arg. 4 A bodily counterexample proposed conditionally. -/
theorem a_hypothetically_unbounded_body_covers_every_place_only_on_the_assumed_meaning_of_unbounded
    (Kind : Type)
    (existsBody : Prop)
    (liesOutside within : Kind → Prop)
    (supposed : existsBody → (∀ k, ¬ liesOutside k))
    (partition : ∀ k, within k ∨ liesOutside k)
    : existsBody → (∀ k, within k) := fun body k => (partition k).resolve_right (supposed body k)

/-- ST I. 8.4, arg. 5 Augustine on the soul in each part. -/
theorem a_one_animal_world_could_make_the_soul_present_at_all_its_places
    (Kind : Type)
    (existing partOfBody soulAt : Kind → Prop)
    (solitary : ∀ k, existing k → partOfBody k)
    (augustine : ∀ k, partOfBody k → soulAt k)
    : ∀ k, existing k → soulAt k := fun k here => augustine _ (solitary _ here)

/-- ST I. 8.4, arg. 6 The letter to Volusianus. -/
theorem the_chain_from_seeing_to_being_yields_only_the_places_reached_under_one_reading_of_where
    (Kind : Type)
    (sees senses lives present : Kind → Prop)
    (first : ∀ k, sees k → senses k)
    (second : ∀ k, senses k → lives k)
    (third : ∀ k, lives k → present k)
    : ∀ k, sees k → present k := fun k h => third _ (second _ (first _ h))

/-- ST I. 8.4, s. c. Ambrose on the Holy Spirit. -/
theorem ambroses_argument_against_creaturely_omnipresence_applies_to_the_spirit
    (Person Kind : Type)
    (spirit : Person)
    (creature : Person → Prop)
    (present : Person → Kind → Prop)
    (restricted : ∀ p, creature p → (∃ k, ¬ present p k))
    (fullness : ∀ k, present spirit k)
    : ¬ creature spirit := Lombard.the_omnipresent_spirit_cannot_be_a_locally_bounded_creature spirit creature present restricted fullness

/-- ST I. 8.4, co. The grain of millet and a further possible place. -/
theorem a_grain_in_an_otherwise_empty_world_separates_actual_coverage_from_intrinsic_ubiquity
    (Kind : Type)
    (extra : Kind)
    (actual possible containsGrain : Kind → Prop)
    (solitary : ∀ p, actual p → containsGrain p)
    (enlargement : possible extra ∧ ¬ containsGrain extra)
    : (∀ p, actual p → containsGrain p) ∧ ¬ (∀ p, possible p → containsGrain p) := ⟨solitary,fun all => enlargement.2 (all _ enlargement.1)⟩

/-- ST I. 8.4, ad 1 The being of the universal in its instances. -/
theorem distributed_instantiation_does_not_supply_one_identical_occurrence_in_all_subjects
    (Kind : Type)
    (first second : Kind)
    (atFirst atSecond : Kind → Prop)
    (one : atFirst first)
    (two : atSecond second)
    (numerical : ∀ k, atFirst k → ¬ atSecond k)
    : (∃ k, atFirst k) ∧ (∃ k, atSecond k) ∧ ¬ (∃ k, atFirst k ∧ atSecond k) := ⟨⟨first,one⟩,⟨second,two⟩,fun ⟨k,h,j⟩ => numerical _ h j⟩

/-- ST I. 8.4, ad 2 The number and its parts. -/
theorem each_locus_of_a_numbered_collection_may_contain_a_proper_part_of_its_count
    (first second total : Nat)
    (one : first = 1)
    (two : second = 1)
    (tally : total = first + second)
    : first < total ∧ second < total := by omega

/-- ST I. 8.4, ad 3 Two failed conditions for the physical whole. -/
theorem the_universe_fails_both_whole_presence_here_and_coverage_of_a_further_possible_place
    (Kind : Type)
    (here extra : Kind)
    (actual possible whole anyPart : Kind → Prop)
    (locally : actual here ∧ ¬ whole here)
    (extension : possible extra ∧ ¬ anyPart extra)
    : ¬ (∀ k, actual k → whole k) ∧ ¬ (∀ k, possible k → anyPart k) := ⟨fun all => locally.2 (all _ locally.1),fun all => extension.2 (all _ extension.1)⟩

/-- ST I. 8.4, ad 4 An infinite body considered by parts. -/
theorem partwise_presence_of_a_hypothetical_infinite_body_is_compatible_with_failure_of_whole_presence
    (Kind : Type)
    (here : Kind)
    (part whole : Kind → Prop)
    (coverage : ∀ k, part k)
    (dividing : ¬ whole here)
    : (∀ k, part k) ∧ ¬ (∀ k, whole k) := ⟨coverage,fun all => dividing (all _)⟩

/-- ST I. 8.4, ad 5 Primary in the stipulated world, accidental in its range. -/
theorem a_soul_can_be_whole_in_all_places_of_one_hypothetical_world_without_covering_every_possible_place
    (Kind : Type)
    (extra : Kind)
    (bodily possible wholeSoul : Kind → Prop)
    (solitary : ∀ k, bodily k → wholeSoul k)
    (enlargement : possible extra ∧ ¬ wholeSoul extra)
    : (∀ k, bodily k → wholeSoul k) ∧ ¬ (∀ k, possible k → wholeSoul k) := a_grain_in_an_otherwise_empty_world_separates_actual_coverage_from_intrinsic_ubiquity Kind extra bodily possible wholeSoul solitary enlargement

/-- ST I. 8.4, ad 6 Two attachments of the adverb of place. -/
theorem seeing_an_object_in_heaven_does_not_locate_the_life_of_the_observer_there
    (Kind : Type)
    (observer sky : Kind)
    (seenObject actOfObserver lives : Kind → Prop)
    (distant : seenObject sky ∧ ¬ lives sky)
    (localAct : actOfObserver observer)
    (localLife : ∀ k, actOfObserver k → lives k)
    : lives observer ∧ ¬ (∀ k, seenObject k → lives k) := ⟨localLife _ localAct,fun all => distant.2 (all _ distant.1)⟩

end Aquinas.Prima
