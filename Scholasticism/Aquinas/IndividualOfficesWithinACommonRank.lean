import Scholasticism.Lombard.BodiesAndOrdersArguments
import Scholasticism.Aquinas.AWholeOrderItsOfficesAndTheirDegrees

namespace Aquinas.Prima

/-- ST I. 108.3, arg. 1 Equality under which comparison?. -/
theorem lombards_unequal_members_of_one_order_refute_equality_of_all_properties_as_a_criterion_of_membership
    (Angel Order : Type)
    (first second : Angel)
    (rank : Angel → Order)
    (dignity : Angel → Nat)
    (shared : rank first = rank second)
    (inequality : dignity first < dignity second)
    : (rank first = rank second ∧ first ≠ second) ∧ ¬ (∀ a b, rank a = rank b → dignity a = dignity b) := by
  have n := Lombard.one_heavenly_order_can_include_members_with_unequal_dignity first second rank dignity shared inequality
  exact ⟨⟨shared,fun e => Nat.ne_of_lt inequality (congrArg dignity e)⟩,n⟩

/-- ST I. 108.3, arg. 2 What the comparison with the sun assumes. -/
theorem one_agent_sufficient_for_a_specified_task_does_not_imply_one_agent_for_every_distinct_task_of_its_kind
    (Agent Task : Type)
    (first second : Agent)
    (one two : Task)
    (performs : Agent → Task → Prop)
    (singleOne : ∀ a, performs a one ↔ a = first)
    (singleTwo : ∀ a, performs a two ↔ a = second)
    (different : first ≠ second)
    : (performs first one ∧ performs second two) ∧ ¬ (∃ a, performs a one ∧ performs a two) := by
  refine ⟨⟨(singleOne _).mpr rfl,(singleTwo _).mpr rfl⟩,?_⟩
  intro ⟨a,h,k⟩
  exact different (((singleOne _).mp h).symm.trans ((singleTwo _).mp k))

/-- ST I. 108.3, arg. 3 Distance from a numerical boundary. -/
theorem two_neighbours_on_different_sides_of_a_rank_boundary_can_be_closer_than_two_members_of_one_rank
    (nearUpper lastLower firstLower : Nat)
    (positions : nearUpper = 5 ∧ lastLower = 4 ∧ firstLower = 0)
    : nearUpper - lastLower < lastLower - firstLower ∧ lastLower < 5 ∧ firstLower < 5 ∧ ¬ nearUpper < 5 := by
  rcases positions with ⟨rfl,rfl,rfl⟩
  decide

/-- ST I. 108.3, s. c. One seraph calls to another. -/
theorem the_mutual_call_in_isaiah_requires_more_than_one_seraph_under_the_ordinary_reciprocal_reading
    (Angel : Type)
    (caller listener : Angel)
    (seraph : Angel → Prop)
    (calls : Angel → Angel → Prop)
    (names : seraph caller ∧ seraph listener)
    (exchange : calls caller listener)
    (reciprocal : ∀ a, ¬ calls a a)
    : (∃ a b, seraph a ∧ seraph b ∧ a ≠ b) ∧ ¬ (∀ a b, seraph a → seraph b → a = b) := by
  have d : caller ≠ listener := fun e => reciprocal _ (e ▸ exchange)
  exact ⟨⟨caller,listener,names.1,names.2,d⟩,fun all => d (all _ _ names.1 names.2)⟩

/-- ST I. 108.3, co. From broad kinds to individual offices. -/
theorem a_broad_classification_of_two_angels_can_be_correct_even_if_it_does_not_recover_each_members_proper_office
    (Angel Kind : Type)
    (first second : Angel)
    (rank office : Angel → Kind)
    (group : Kind)
    (one : rank first = group)
    (two : rank second = group)
    (tasks : office first ≠ office second)
    : (rank first = rank second ∧ first ≠ second) ∧ ¬ (∀ a b, rank a = rank b → office a = office b) := by
  have h := an_order_can_contain_distinct_angels_with_individual_offices Angel Kind first second rank office group one two tasks
  exact ⟨h,fun all => tasks (all _ _ h.1)⟩

/-- ST I. 108.3, ad 1 Distinctions within a rank. -/
theorem first_middle_and_last_members_of_one_angelic_order_can_retain_a_common_character_without_equal_rank_in_every_respect
    (Angel Kind : Type)
    (first middle last : Angel)
    (name : Angel → Kind)
    (degree : Angel → Nat)
    (common : name first = name middle ∧ name middle = name last)
    (distinctions : degree last < degree middle ∧ degree middle < degree first)
    : (name first = name last ∧ degree last < degree first) ∧ ¬ (∀ a b, name a = name b → degree a = degree b) := by
  have s := common.1.trans common.2
  have d := Nat.lt_trans distinctions.1 distinctions.2
  exact ⟨⟨s,d⟩,fun all => Nat.ne_of_lt d (all _ _ s.symm)⟩

/-- ST I. 108.3, ad 2 Existence and identification. -/
theorem knowing_that_each_angel_has_a_proper_office_does_not_tell_an_observer_which_of_two_offices_belongs_to_a_particular_angel
    (Angel Office : Type)
    (first second : Angel)
    (report : Angel → Office)
    (readingOne readingTwo : Angel → Office)
    (shared : report first = report second)
    (distinct : readingOne first ≠ readingOne second)
    (swapped : readingTwo first = readingOne second ∧ readingTwo second = readingOne first)
    : readingOne first ≠ readingTwo first ∧ readingOne second ≠ readingTwo second ∧ report first = report second := by
  exact ⟨fun e => distinct (e.trans swapped.1),fun e => distinct ((e.trans swapped.2).symm),shared⟩

/-- ST I. 108.3, ad 3 A boundary on a painted surface. -/
theorem greater_spatial_proximity_across_two_colours_is_compatible_with_greater_similarity_of_quality_within_one_colour
    (Point Colour : Type)
    (inner edge adjacent : Point)
    (gap : Point → Point → Nat)
    (colour : Point → Colour)
    (geometry : gap edge adjacent < gap edge inner)
    (appearance : colour edge = colour inner ∧ colour edge ≠ colour adjacent)
    : (gap edge adjacent < gap edge inner ∧ colour edge ≠ colour adjacent) ∧ ¬ (∀ a b c, gap a b < gap a c → colour a = colour c → colour a = colour b) := by
  exact ⟨⟨geometry,appearance.2⟩,fun all => appearance.2 (all _ _ _ geometry appearance.1)⟩

end Aquinas.Prima
