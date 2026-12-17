import Scholasticism.Aquinas.AFirstActualityItsPowersAndTheMindThatKnowsItself

namespace Aquinas.Prima

/-- ST I. 77.2, arg. 1 The scope of resemblance. -/
theorem the_resemblance_of_human_intellect_to_god_licenses_one_human_power_only_if_it_transmits_the_numerical_simplicity_of_power
    (Person Kind : Type)
    (human god : Person)
    (first second : Kind)
    (has : Person → Kind → Prop)
    (resembles : Person → Person → Prop)
    (divine : ∀ x y, has god x → has god y → x = y)
    (likeness : resembles human god)
    (carries : ∀ p q f, resembles p q → has p f → has q f)
    (humanPowers : has human first ∧ has human second)
    : first = second ∧ has god first := by
  have f := carries _ _ _ likeness humanPowers.1
  exact ⟨divine _ _ f (carries _ _ _ likeness humanPowers.2),f⟩

/-- ST I. 77.2, arg. 2 The proposed increase in unity. -/
theorem the_rank_of_a_power_yields_a_unique_human_power_only_when_the_comparison_is_allowed_to_ignore_its_range
    (Kind : Type)
    (human other : Kind)
    (rank count : Kind → Nat)
    (higher : rank other < rank human)
    (oneBelow : count other = 1)
    (numerical : ∀ x y, rank x < rank y → count y ≤ count x)
    (existsPower : 0 < count human)
    : count human = 1 ∧ rank other < rank human := by
  have upper := numerical _ _ higher
  omega

/-- ST I. 77.2, arg. 3 The one form behind the grades of life. -/
theorem one_source_of_the_several_grades_of_being_would_identify_their_sources_of_operation_if_both_orders_matched_point_for_point
    (Person Kind : Type)
    (life thought : Kind)
    (substantial operative : Kind → Person)
    (form : substantial life = substantial thought)
    (identification : ∀ g, operative g = substantial g)
    : operative life = operative thought ∧ substantial life = operative thought := by
  exact ⟨(identification _).trans (form.trans (identification _).symm),form.trans (identification _).symm⟩

/-- ST I. 77.2, s. c. Aristotle’s division of the capacities of soul. -/
theorem the_plant_that_nourishes_itself_without_sensing_separates_two_of_the_powers_listed_by_aristotle
    (Person Kind : Type)
    (plant : Person)
    (nutrition perception : Kind)
    (has : Person → Kind → Prop)
    (grows : has plant nutrition)
    (insensible : ¬ has plant perception)
    : nutrition ≠ perception ∧ ¬ (∀ x, has x nutrition ↔ has x perception) := by
  exact ⟨fun e => insensible (e ▸ grows),fun all => insensible ((all _).1 grows)⟩

/-- ST I. 77.2, co. Aristotle’s four cases and Aquinas’s comparison. -/
theorem four_conditions_of_health_distinguish_an_unattained_end_from_the_many_few_or_zero_intermediate_acts_of_its_attainment
    (Kind : Type)
    (limited many few already : Kind)
    (reaches : Kind → Prop)
    (steps : Kind → Nat)
    (failure : ¬ reaches limited)
    (successes : reaches many ∧ reaches few ∧ reaches already)
    (effort : steps few < steps many ∧ 0 < steps few)
    (immediate : steps already = 0)
    (modest : steps limited < steps many)
    : (steps already < steps few ∧ steps few < steps many ∧ reaches many) ∧ (steps limited < steps many ∧ ¬ reaches limited) ∧ ¬ (∀ x y, steps x < steps y → reaches y → reaches x) := by
  exact ⟨⟨immediate ▸ effort.2,effort.1,successes.1⟩,⟨modest,failure⟩,fun all => failure (all _ _ modest successes.1)⟩

/-- ST I. 77.2, co. The reach of the human soul. -/
theorem two_operations_required_for_the_human_end_imply_distinct_powers_when_their_formal_kinds_differ
    (Person Kind : Type)
    (sensing understanding : Kind)
    (requiresAct : Kind → Prop)
    (kind : Kind → Kind)
    (faculty : Kind → Person)
    (determines : Person → Kind)
    (endRequires : requiresAct sensing ∧ requiresAct understanding)
    (distinct : kind sensing ≠ kind understanding)
    (formal : ∀ e, kind e = determines (faculty e))
    : (requiresAct sensing ∧ requiresAct understanding ∧ faculty sensing ≠ faculty understanding) ∧ ¬ (∃ f, ∀ e, requiresAct e → faculty e = f) := by
  have d := diverse_formal_operations_require_more_than_one_power Person Kind sensing understanding kind faculty determines distinct formal
  exact ⟨⟨endRequires.1,endRequires.2,d⟩,fun ⟨f,h⟩ => d ((h _ endRequires.1).trans (h _ endRequires.2).symm)⟩

/-- ST I. 77.2, co. A second ground in human nature. -/
theorem powers_of_both_embodied_and_intellectual_operation_can_belong_to_one_soul_without_every_power_being_exercised_through_an_organ
    (Person Kind : Type)
    (soul : Person)
    (sense intellect : Kind)
    (has : Person → Kind → Prop)
    (organic : Kind → Prop)
    (possesses : has soul sense ∧ has soul intellect)
    (modes : organic sense ∧ ¬ organic intellect)
    : (has soul sense ∧ has soul intellect ∧ sense ≠ intellect) ∧ ¬ (∀ f, has soul f → organic f) := by
  exact ⟨⟨possesses.1,possesses.2,fun e => modes.2 (e ▸ modes.1)⟩,fun all => modes.2 (all _ possesses.2)⟩

/-- ST I. 77.2, ad 1 Likeness in what is attained. -/
theorem the_same_perfect_end_can_be_reached_by_many_acts_in_one_case_and_possessed_without_them_in_another
    (Person Kind : Type)
    (human higher : Person)
    (endGood : Kind)
    (reaches : Person → Kind → Prop)
    (steps : Person → Nat)
    (common : reaches human endGood ∧ reaches higher endGood)
    (greater : steps higher < steps human)
    : (reaches human endGood ∧ reaches higher endGood ∧ steps higher ≠ steps human) ∧ ¬ (∀ x y, reaches x endGood → reaches y endGood → steps x = steps y) := by
  have d := Nat.ne_of_lt greater
  exact ⟨⟨common.1,common.2,d⟩,fun all => d (all _ _ common.2 common.1)⟩

/-- ST I. 77.2, ad 2 Holding the field fixed. -/
theorem the_advantage_of_a_single_power_for_an_equal_field_does_not_order_a_wider_field_below_a_narrower_one
    (Kind : Type)
    (shared further : Kind)
    (narrow wide : Kind → Prop)
    (agreement : narrow shared ∧ wide shared)
    (extendsField : ∀ x, narrow x → wide x)
    (wider : wide further ∧ ¬ narrow further)
    : (∀ x, narrow x → wide x) ∧ (∃ x, wide x ∧ ¬ narrow x) ∧ shared ≠ further ∧ ¬ (∀ x, wide x → narrow x) := by
  exact ⟨extendsField,⟨further,wider⟩,fun e => wider.2 (e ▸ agreement.1),fun all => wider.2 (all _ wider.1)⟩

/-- ST I. 77.2, ad 3 The count of operations and the count of substantial acts. -/
theorem one_substantial_act_in_one_person_is_compatible_with_distinct_principles_of_two_operations
    (Person Kind : Type)
    (soul : Person)
    (sensing thinking : Kind)
    (beingOf : Kind → Person)
    (faculty : Kind → Person)
    (kind : Kind → Kind)
    (determines : Person → Kind)
    (one : beingOf sensing = soul ∧ beingOf thinking = soul)
    (distinct : kind sensing ≠ kind thinking)
    (formal : ∀ e, kind e = determines (faculty e))
    : (beingOf sensing = beingOf thinking ∧ faculty sensing ≠ faculty thinking) ∧ ¬ (∀ x y, beingOf x = beingOf y → faculty x = faculty y) := by
  have h := diverse_formal_operations_require_more_than_one_power Person Kind sensing thinking kind faculty determines distinct formal
  have equal := one.1.trans one.2.symm
  exact ⟨⟨equal,h⟩,fun all => h (all _ _ equal)⟩

end Aquinas.Prima
