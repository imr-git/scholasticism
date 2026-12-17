import Scholasticism.Aquinas.AdamsSoulTheSixDaysAndAugustinesConditionalProposal

namespace Aquinas.Prima

/-- ST I. 91.1, arg. 1 The unfounded move from power to suitability. -/
theorem the_greater_display_of_power_in_making_without_matter_does_not_decide_which_material_suits_the_work
    (Method : Type)
    (immediate formed : Method)
    (power fitness : Method → Nat)
    (powerOrder : power formed < power immediate)
    (fitnessOrder : fitness immediate < fitness formed)
    : immediate ≠ formed ∧ ¬ (∀ x y, power x < power y → fitness x ≤ fitness y) := by
  refine ⟨fun eq => (Nat.lt_irrefl _) (eq ▸ powerOrder),?_⟩
  intro rule
  have reversed := rule _ _ powerOrder
  omega

/-- ST I. 91.1, arg. 2 The rank of the supposed material. -/
theorem the_rank_assigned_to_the_heavens_does_not_establish_the_suitability_of_their_matter_for_sensation
    (Matter : Type)
    (sky earth : Matter)
    (rank : Matter → Nat)
    (passible suited : Matter → Prop)
    (order : rank earth < rank sky)
    (heaven : ¬ passible sky)
    (organ : ∀ m, suited m → passible m)
    (terrestrial : suited earth)
    : (suited earth ∧ ¬ suited sky) ∧ ¬ (∀ x y, rank x < rank y → suited x → suited y) := by
  have no := fun h => heaven (organ _ h)
  exact ⟨⟨terrestrial,no⟩,fun all => no (all _ _ order terrestrial)⟩

/-- ST I. 91.1, arg. 3 The appeal to fire and air. -/
theorem greater_subtlety_of_two_elements_alone_gives_no_rule_for_their_relative_quantity_in_a_body
    (Element : Type)
    (upper lower : Element)
    (subtle amount : Element → Nat)
    (strength : subtle lower < subtle upper)
    (quantity : amount upper < amount lower)
    : ¬ (∀ x y, subtle x < subtle y → amount x ≤ amount y) := by
  intro law
  have opposite := law _ _ strength
  omega

/-- ST I. 91.1, arg. 4 The four elements and the name of clay. -/
theorem a_name_derived_from_the_abundant_constituents_need_not_list_all_the_ingredients
    (Element : Type)
    (earth air : Element)
    (present named : Element → Prop)
    (earthCase : present earth ∧ named earth)
    (airCase : present air ∧ ¬ named air)
    : (∃ e, present e ∧ named e) ∧ (∃ e, present e ∧ ¬ named e) ∧ ¬ (∀ e, present e → named e) := by
  exact ⟨⟨earth,earthCase⟩,⟨air,airCase⟩,fun all => airCase.2 (all _ airCase.1)⟩

/-- ST I. 91.1, s. c. The earth used to form the human. -/
theorem the_earth_in_genesis_is_attributed_to_the_body_while_the_breath_clause_has_a_different_referent
    (Thing : Type)
    (body soul : Thing)
    (fromEarth madeByGod : Thing → Prop)
    (earth : fromEarth body)
    (creator : madeByGod body ∧ madeByGod soul)
    (spiritual : ¬ fromEarth soul)
    : (madeByGod body ∧ fromEarth body) ∧ body ≠ soul ∧ ¬ (∀ x, madeByGod x → fromEarth x) := by
  exact ⟨⟨creator.1,earth⟩,fun eq => spiritual (eq ▸ earth),fun all => spiritual (all _ creator.2)⟩

/-- ST I. 91.1, co. How a single cause and an angel contain the many. -/
theorem the_one_source_of_many_effects_and_the_minds_distinct_representations_of_them_exemplify_two_senses_of_containing_many_things
    (Effect Ground Form : Type)
    (first second : Effect)
    (cause : Effect → Ground)
    (knownBy : Effect → Form)
    (unity : cause first = cause second)
    (plurality : knownBy first ≠ knownBy second)
    : first ≠ second ∧ ¬ (∀ x y, cause x = cause y → knownBy x = knownBy y) := by
  exact ⟨fun eq => plurality (congrArg knownBy eq),fun all => plurality (all _ _ unity)⟩

/-- ST I. 91.1, co. In what sense the human is a little world. -/
theorem being_a_little_world_uses_material_membership_for_the_elements_and_likeness_for_the_heavens
    (Order : Type)
    (intellectual celestial elemental : Order)
    (shares resembles material : Order → Prop)
    (first : shares intellectual)
    (middle : resembles celestial ∧ ¬ material celestial)
    (last : material elemental)
    : (shares intellectual ∧ resembles celestial ∧ material elemental) ∧ celestial ≠ elemental ∧ ¬ (∀ x, resembles x → material x) := by
  exact ⟨⟨first,middle.1,last⟩,fun eq => middle.2 (eq.symm ▸ last),fun all => middle.2 (all _ middle.1)⟩

/-- ST I. 91.1, co. How the weaker ingredients can predominate in quantity. -/
theorem equal_contributions_to_a_mixture_can_require_unequal_amounts_if_the_constituents_have_unequal_strength_per_unit
    (strongAmount weakAmount : Nat)
    (positive : 0 < strongAmount)
    (balance : strongAmount + strongAmount = weakAmount)
    : strongAmount < weakAmount ∧ ¬ weakAmount ≤ strongAmount := by omega

/-- ST I. 91.1, ad 1 The two works involved in formation. -/
theorem the_formation_of_a_body_from_created_matter_can_manifest_divine_creation_at_the_origin_of_that_matter
    (Work Matter : Type)
    (origin forming : Work)
    (stuff : Matter)
    (produces uses : Work → Matter → Prop)
    (withoutMatter : Work → Prop)
    (creation : produces origin stuff ∧ withoutMatter origin)
    (formation : uses forming stuff)
    (rule : ∀ w m, uses w m → ¬ withoutMatter w)
    : (produces origin stuff ∧ uses forming stuff) ∧ (withoutMatter origin ∧ ¬ withoutMatter forming) ∧ origin ≠ forming := by
  have no := rule _ _ formation
  exact ⟨⟨creation.1,formation⟩,⟨creation.2,no⟩,fun eq => no (eq ▸ creation.2)⟩

/-- ST I. 91.1, ad 2 Light, heavenly matter and its effects. -/
theorem a_celestial_influence_and_a_material_piece_of_a_heavenly_body_are_distinct_in_the_proposed_cosmology
    (Thing : Type)
    (light heaven : Thing)
    (body detachable entersMaterial acts : Thing → Prop)
    (lightCase : ¬ body light)
    (skyCase : ¬ detachable heaven ∧ acts heaven)
    (material : ∀ x, entersMaterial x → body x ∧ detachable x)
    : (¬ entersMaterial light ∧ ¬ entersMaterial heaven) ∧ acts heaven ∧ ¬ (∀ x, acts x → entersMaterial x) := by
  have no := fun h => skyCase.1 (material _ h).2
  exact ⟨⟨fun h => lightCase (material _ h).1,no⟩,skyCase.2,fun all => no (all _ skyCase.2)⟩

/-- ST I. 91.1, ad 3 Two ways to receive contraries. -/
theorem touch_needs_an_interior_degree_of_its_own_quality_although_the_eye_can_be_receptive_without_its_own_color
    (Organ : Type)
    (touch eye : Organ)
    (level : Organ → Nat)
    (upper : Nat)
    (colder hotter hasSensedQuality : Organ → Prop)
    (senses : colder touch ∧ hotter touch)
    (below : ∀ x, colder x → (∃ n, n < level x))
    (above : ∀ x, hotter x → (∃ n, level x < n ∧ n ≤ upper))
    (kinds : hasSensedQuality touch ∧ ¬ hasSensedQuality eye)
    : (0 < level touch ∧ level touch < upper) ∧ touch ≠ eye ∧ ¬ (∀ x, ¬ hasSensedQuality x) := by
  have h := a_tactile_organ_that_must_register_both_directions_of_change_cannot_be_fixed_at_either_extreme Organ touch level upper colder hotter senses below above
  exact ⟨h,fun eq => kinds.2 (eq ▸ kinds.1),fun all => all _ kinds.1⟩

/-- ST I. 91.1, ad 4 Why the account names the clay. -/
theorem relative_abundance_and_accessibility_to_the_first_hearers_offer_distinct_reasons_for_the_selection_of_earth_and_water
    (Element : Type)
    (earth fire : Element)
    (present abundant accessible named : Element → Prop)
    (earthCase : present earth ∧ abundant earth ∧ accessible earth)
    (fireCase : present fire ∧ ¬ abundant fire ∧ ¬ accessible fire)
    (inclusion : ∀ e, abundant e → accessible e → named e)
    (select : ∀ e, named e → abundant e ∨ accessible e)
    : (named earth ∧ ¬ named fire) ∧ (present fire ∧ ¬ (∀ e, present e → named e)) := by
  have no : ¬ named fire := fun h => (select _ h).elim fireCase.2.1 fireCase.2.2
  exact ⟨⟨inclusion _ earthCase.2.1 earthCase.2.2,no⟩,fireCase.1,fun all => no (all _ fireCase.1)⟩

end Aquinas.Prima
