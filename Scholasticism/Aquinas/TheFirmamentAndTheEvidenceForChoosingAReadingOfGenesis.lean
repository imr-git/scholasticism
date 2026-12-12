import Scholasticism.Aquinas.TheFirstDayTheAngelicReadingAndThePowersOfTheSun

namespace Aquinas.Prima

/-- ST I. 68.1, arg. 1 The two mentions of heaven. -/
theorem calling_the_firmament_heaven_conflicts_with_the_second_day_only_if_both_occurrences_date_one_substantial_production
    (Kind : Type)
    (firstHeaven firmament : Kind)
    (date : Kind → Nat)
    (earlier : date firstHeaven < 2)
    (same : firstHeaven = firmament)
    : date firmament ≠ 2 ∧ (date firmament = 2 → firstHeaven ≠ firmament) := by
  have n := Nat.ne_of_lt earlier
  exact ⟨same ▸ n,fun fourth e => n ((congrArg date e).trans fourth)⟩

/-- ST I. 68.1, arg. 2 Natural order and narrative order. -/
theorem giving_every_natural_priority_a_temporal_counterpart_would_place_the_firmament_before_the_previously_mentioned_elements
    (Kind : Type)
    (sky waters : Kind)
    (prior : Kind → Kind → Prop)
    (date : Kind → Nat)
    (nature : prior sky waters)
    (wisdom : ∀ x y, prior x y → date x < date y)
    (watersFirst : date waters < 2)
    : date sky < 2 ∧ date sky ≠ 2 := by
  have h := Nat.lt_trans (wisdom _ _ nature) watersFirst
  exact ⟨h,Nat.ne_of_lt h⟩

/-- ST I. 68.1, arg. 3 Generable or incorruptible. -/
theorem substantial_formation_from_preexisting_matter_would_make_the_firmament_generable_under_the_objections_physical_premise
    (Kind : Type)
    (firmament : Kind)
    (dayTwoProduct fromEarlierMatter corruptible : Kind → Prop)
    (works : ∀ x, dayTwoProduct x → fromEarlierMatter x)
    (naturalChange : ∀ x, fromEarlierMatter x → corruptible x)
    (heaven : ¬ corruptible firmament)
    : ¬ fromEarlierMatter firmament ∧ ¬ dayTwoProduct firmament := by
  have n := fun h => heaven (naturalChange _ h)
  exact ⟨n,fun h => n (works _ h)⟩

/-- ST I. 68.1, s. c. The scriptural boundary. -/
theorem the_command_to_make_a_firmament_and_the_closing_formula_assign_its_work_to_the_second_narrated_day
    (Kind : Type)
    (command close : Kind)
    (belongsTo : Kind → Nat)
    (sameNarratedUnit : Kind → Kind → Prop)
    (frame : sameNarratedUnit command close)
    (heading : belongsTo close = 2)
    (unit : ∀ x y, sameNarratedUnit x y → belongsTo x = belongsTo y)
    : belongsTo command = 2 ∧ belongsTo command = belongsTo close := by
  have h := unit _ _ frame
  exact ⟨h.trans heading,h⟩

/-- ST I. 68.1, co. Two rules of interpretation. -/
theorem holding_the_scriptural_witness_true_excludes_pinning_its_meaning_to_a_physical_exposition_refuted_by_certain_evidence
    (Kind : Type)
    (scripture proposal : Kind)
    (proposed secured refuted admissible assigned : Kind → Prop)
    (faith : secured scripture)
    (rule : ∀ x, proposed x → admissible x → ¬ refuted x)
    (particular : proposed proposal ∧ refuted proposal)
    (attribution : ∀ x, assigned x → admissible x)
    : (secured scripture ∧ ¬ admissible proposal) ∧ ¬ assigned proposal := by
  have h := discarding_a_reading_contradicted_by_evidence Kind scripture proposed secured refuted admissible faith rule
  have n := h.2 _ particular.1 particular.2
  exact ⟨⟨h.1,n⟩,fun claim => n (attribution _ claim)⟩

/-- ST I. 68.1, co. What a true physical account establishes. -/
theorem proving_a_physical_proposition_true_does_not_choose_its_intended_scriptural_meaning_while_another_true_reading_fits_the_context
    (Kind : Type)
    (physical other : Kind)
    (trueAccount fits uniquelyPicked : Kind → Prop)
    (alternatives : (trueAccount physical ∧ fits physical) ∧ (trueAccount other ∧ fits other))
    (distinct : physical ≠ other)
    (unique : ∀ x, uniquelyPicked x → (∀ y, trueAccount y → fits y → y = x))
    : (trueAccount physical ∧ fits physical) ∧ ¬ uniquelyPicked physical ∧ ¬ uniquelyPicked other := by
  exact ⟨alternatives.1,fun h => distinct (unique _ h _ alternatives.2.1 alternatives.2.2).symm,fun h => distinct (unique _ h _ alternatives.1.1 alternatives.1.2)⟩

/-- ST I. 68.1, co. An assemblage from elements. -/
theorem a_compound_firmament_can_be_formed_after_its_elements_without_another_first_creation_of_those_elements
    (Kind : Type)
    (element whole : Kind)
    (origin : Kind → Nat)
    (isPart : Kind → Kind → Prop)
    (elemental : origin element < 2)
    (assembled : origin whole = 2)
    (constituent : isPart element whole)
    : (isPart element whole ∧ origin element < origin whole) ∧ element ≠ whole := by
  have h : origin element < origin whole := assembled.symm ▸ elemental
  exact ⟨⟨constituent,h⟩,fun e => (Nat.ne_of_lt h) (congrArg origin e)⟩

/-- ST I. 68.1, co. The sky as fire. -/
theorem on_the_simple_fire_reading_a_second_day_formation_can_be_later_than_the_production_of_the_element
    (Kind : Type)
    (fire sky : Kind)
    (substance formedCondition : Kind → Nat)
    (model : sky = fire)
    (elements : substance fire < 2)
    (further : formedCondition sky = 2)
    : (substance sky < formedCondition sky ∧ formedCondition sky = 2) ∧ substance sky ≠ 2 := by
  have h : substance sky < 2 := model.symm ▸ elements
  exact ⟨⟨further.symm ▸ h,further⟩,Nat.ne_of_lt h⟩

/-- ST I. 68.1, co. The Aristotelian fifth body. -/
theorem the_incorruptible_fifth_body_rules_out_earlier_matter_under_an_alien_form_while_leaving_room_for_a_later_condition
    (Kind : Type)
    (heaven : Kind)
    (earlierAlienForm laterSubstantial laterCondition : Kind → Prop)
    (celestial : ¬ earlierAlienForm heaven)
    (change : ∀ x, laterSubstantial x → earlierAlienForm x)
    (narrative : laterSubstantial heaven ∨ laterCondition heaven)
    : (¬ laterSubstantial heaven ∧ laterCondition heaven) ∧ ¬ earlierAlienForm heaven := by
  have n := fun h => celestial (change _ h)
  exact ⟨⟨n,narrative.resolve_left n⟩,celestial⟩

/-- ST I. 68.1, co. When second means an order of nature. -/
theorem reading_the_days_as_a_natural_order_allows_substantial_formation_to_be_second_even_with_one_temporal_origin
    (Kind : Type)
    (source matter substance formation : Kind)
    (prior : Kind → Kind → Prop)
    (date : Kind → Nat)
    (principles : prior source substance ∧ prior matter formation)
    (simultaneous : date source = date substance ∧ date matter = date formation)
    : (prior matter formation ∧ ¬ (date matter < date formation)) ∧ ¬ (∀ x y, prior x y → date x < date y) := by
  have h := priority_in_origin_allows_two_first_principles_to_precede_their_formation_and_time_without_an_earlier_duration Kind source matter formation substance prior date principles simultaneous
  exact ⟨h.2,fun law => h.2.2 (law _ _ h.2.1)⟩

/-- ST I. 68.1, co. The atmospheric firmament. -/
theorem an_atmospheric_division_between_cloud_moisture_and_the_sea_can_be_described_without_deciding_the_substance_of_the_starry_heaven
    (Kind : Type)
    (sky cloud sea : Kind)
    (height : Kind → Nat)
    (calledHeaven : Kind → Prop)
    (upper : height sky < height cloud)
    (lower : height sea < height sky)
    (language : calledHeaven sky)
    : (calledHeaven sky ∧ height sea < height cloud) ∧ (sea ≠ sky ∧ sky ≠ cloud) := by
  exact ⟨⟨language,Nat.lt_trans lower upper⟩,fun e => (Nat.ne_of_lt lower) (congrArg height e),fun e => (Nat.ne_of_lt upper) (congrArg height e)⟩

/-- ST I. 68.1, co. Basil’s use of firm. -/
theorem the_solidity_of_a_physical_medium_requires_more_than_the_three_dimensions_of_a_mathematical_body
    (Kind : Type)
    (air mathematicalBody : Kind)
    (threeDimensions compact saidFirm : Kind → Prop)
    (physical : threeDimensions air ∧ compact air)
    (abstract : threeDimensions mathematicalBody ∧ ¬ compact mathematicalBody)
    (usage : ∀ x, saidFirm x ↔ compact x)
    : (saidFirm air ∧ ¬ saidFirm mathematicalBody) ∧ ¬ (∀ x, threeDimensions x → saidFirm x) := by
  have n := fun h => abstract.2 ((usage _).1 h)
  exact ⟨⟨(usage _).2 physical.2,n⟩,fun law => n (law _ abstract.1)⟩

/-- ST I. 68.1, ad 1 The general account and its parts. -/
theorem a_general_report_of_a_house_and_a_later_mention_of_its_roof_do_not_require_two_houses_or_two_roofs
    (Kind Person : Type)
    (summary detail : Kind)
    (refersTo : Kind → Person)
    (narratesAt : Kind → Nat)
    (reports : narratesAt summary < narratesAt detail)
    (sameHeaven : refersTo summary = refersTo detail)
    : (summary ≠ detail ∧ refersTo summary = refersTo detail) ∧ ¬ (∀ x y, narratesAt x < narratesAt y → refersTo x ≠ refersTo y) := by
  exact ⟨⟨fun e => (Nat.ne_of_lt reports) (congrArg narratesAt e),sameHeaven⟩,fun law => law _ _ reports sameHeaven⟩

/-- ST I. 68.1, ad 1 Four distinct-reference readings. -/
theorem calling_two_realities_heaven_permits_different_identifications_of_the_first_and_second_day_referents
    (Kind Person : Type)
    (readings : Kind → Prop)
    (first second : Kind → Person)
    (calledHeaven : Person → Prop)
    (selected : Kind)
    (list : readings selected)
    (names : ∀ r, readings r → calledHeaven (first r) ∧ calledHeaven (second r))
    (distinct : ∀ r, readings r → first r ≠ second r)
    : (∀ r, readings r → calledHeaven (first r) ∧ calledHeaven (second r) ∧ first r ≠ second r) ∧ ¬ (∀ x y, calledHeaven x → calledHeaven y → x = y) := by
  have h := names _ list
  exact ⟨fun r hr => ⟨(names _ hr).1,(names _ hr).2,distinct _ hr⟩,fun law => distinct _ list (law _ _ h.1 h.2)⟩

/-- ST I. 68.1, ad 1 A sign of equivocal naming. -/
theorem the_dark_interval_within_a_day_illustrates_why_a_divine_naming_formula_can_mark_a_difference_in_the_scope_of_a_name
    (start night finish : Nat)
    (source lit : Nat → Prop)
    (whole : finish = start + 24)
    (hour : start ≤ night ∧ night < finish)
    (lasts : ∀ t, start ≤ t → t < finish → source t)
    (outset : lit start)
    (darkness : ¬ lit night)
    : (∃ t, start ≤ t ∧ t < finish ∧ source t ∧ ¬ lit t) ∧ ¬ (∀ t, start ≤ t → t < finish → lit t) := by
  have h := Lombard.the_first_light_the_air_it_illuminates_and_the_interval_called_one_day_have_different_extensions start night finish source lit whole hour lasts outset darkness
  exact ⟨h.2.1,fun all => darkness (all _ hour.1 hour.2)⟩

end Aquinas.Prima
