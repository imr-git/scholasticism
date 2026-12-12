import Scholasticism.Lombard.AncestralDisorderArguments
import Scholasticism.Aquinas.TheFirstCompletionOfKindsAndTheCreationOfIndividualSouls

namespace Aquinas.Prima

/-- ST I. 119.1, arg. 1 The scope of the saying about food. -/
theorem excluding_all_nutritional_incorporation_by_matthew_requires_discharge_of_every_portion_of_every_swallowed_food
    (Food Portion : Type)
    (partOf : Portion → Food → Prop)
    (swallowed : Food → Prop)
    (discharged incorporated : Portion → Prop)
    (whole : ∀ f p, swallowed f → partOf p f → discharged p)
    (exclusion : ∀ p, discharged p → ¬ incorporated p)
    : (∀ f p, swallowed f → partOf p f → ¬ incorporated p) ∧ ¬ (∃ f p, swallowed f ∧ partOf p f ∧ incorporated p) := by
  exact Lombard.excluding_food_from_the_transmitted_substance_by_matthew_requires_the_exclusion_to_reach_each_part partOf swallowed discharged incorporated whole exclusion

/-- ST I. 119.1, arg. 2 Flesh considered by species and by matter. -/
theorem changing_material_constituents_would_exclude_real_flesh_only_if_membership_required_the_constituents_permanent_presence
    (Portion : Type)
    (p : Portion)
    (wasFlesh remains : Portion → Prop)
    (incorporated : wasFlesh p)
    (replaced : ¬ remains p)
    : (wasFlesh p ∧ ¬ remains p) ∧ ¬ (∀ x, wasFlesh x → remains x) := by
  exact ⟨⟨incorporated,replaced⟩,fun all => replaced (all _ incorporated)⟩

/-- ST I. 119.1, arg. 3 The radical moisture in the physicians’ objection. -/
theorem failure_to_restore_the_organ_does_not_imply_that_nutrition_cannot_replace_any_of_its_material
    (Loss : Type)
    (portion root : Loss)
    (replaced : Loss → Prop)
    (food : replaced portion)
    (organ : ¬ replaced root)
    : (replaced portion ∧ ¬ replaced root ∧ portion ≠ root) ∧ ¬ (∀ x, ¬ replaced x) := by
  exact ⟨⟨food,organ,fun eq => organ (eq ▸ food)⟩,fun none => none _ food⟩

/-- ST I. 119.1, arg. 4 Food and mortality. -/
theorem the_replacement_of_some_losses_and_the_eventual_loss_of_capacity_do_not_make_death_impossible
    (Stage : Type)
    (early late : Stage)
    (canReplace restored : Stage → Prop)
    (capacity : canReplace early)
    (recovery : ∀ t, canReplace t → restored t)
    (decline : ¬ canReplace late)
    : (restored early ∧ early ≠ late) ∧ ¬ (∀ t, canReplace t) := by
  exact ⟨⟨recovery _ capacity,fun eq => decline (eq ▸ capacity)⟩,fun all => decline (all _)⟩

/-- ST I. 119.1, arg. 5 The identity of a long-lived person. -/
theorem a_requirement_of_permanent_original_material_would_preclude_persistence_across_complete_gradual_replacement
    (Portion : Type)
    (original retained : Portion → Prop)
    (sameIndividual : Prop)
    (continuity : sameIndividual)
    (turnover : ∀ p, original p → ¬ retained p)
    : sameIndividual ∧ ¬ (sameIndividual → (∃ p, original p ∧ retained p)) := by
  exact ⟨continuity,fun rule => (rule continuity).elim (fun p h => turnover _ h.1 h.2)⟩

/-- ST I. 119.1, s. c. Augustine on food and bodily beauty. -/
theorem the_loss_of_the_foods_previous_form_can_be_its_acquisition_as_material_of_the_living_members
    (Portion : Type)
    (suitable waste : Portion)
    (onceFood entersBody sentOut : Portion → Prop)
    (selection : onceFood suitable ∧ entersBody suitable)
    (rejected : onceFood waste ∧ sentOut waste)
    (alternative : ∀ p, sentOut p → ¬ entersBody p)
    : (onceFood suitable ∧ entersBody suitable ∧ suitable ≠ waste) ∧ ¬ (∀ p, onceFood p → sentOut p) := by
  have n := alternative _ rejected.2
  exact ⟨⟨selection.1,selection.2,fun eq => n (eq ▸ selection.2)⟩,fun all => alternative _ (all _ selection.1) selection.2⟩

/-- ST I. 119.1, co. The common nature and the individuated human. -/
theorem peter_and_martin_can_exemplify_one_nature_with_different_designated_bodies
    (Human Body Species : Type)
    (peter martin : Human)
    (body : Human → Body)
    (kind : Human → Species)
    (common : kind peter = kind martin)
    (matter : body peter ≠ body martin)
    : (kind peter = kind martin ∧ peter ≠ martin) ∧ ¬ (∀ x y, kind x = kind y → body x = body y) := by
  exact ⟨⟨common,fun eq => matter (congrArg body eq)⟩,fun all => matter (all _ _ common)⟩

/-- ST I. 119.1, co. What the Master affirms about flesh. -/
theorem restricting_resurrection_to_matter_transmitted_from_adam_differs_from_denying_that_food_can_at_any_time_become_flesh
    (Matter : Type)
    (ancestral dietary : Matter)
    (flesh descended rises : Matter → Prop)
    (inheritance : descended ancestral)
    (formed : flesh dietary)
    (differentOrigin : ¬ descended dietary)
    (criterion : ∀ p, rises p ↔ descended p)
    : (flesh dietary ∧ ¬ rises dietary ∧ rises ancestral) ∧ ¬ (∀ p, flesh p → rises p) := by
  have h := Lombard.lombards_resurrection_criterion_distinguishes_flesh_formed_from_food_from_the_substance_transmitted_by_descent ancestral dietary flesh descended rises inheritance formed differentOrigin criterion
  exact ⟨⟨formed,h.1.2.1,h.1.1⟩,h.2⟩

/-- ST I. 119.1, co. Two tests of exclusive attachment to original matter. -/
theorem the_corruptibility_of_a_living_body_and_the_plurality_of_its_species_exclude_two_restrictions_to_original_matter
    (Human : Type)
    (peter martin : Human)
    (human : Human → Prop)
    (canLeave canEnter confined : Prop)
    (loss : canLeave)
    (reciprocity : canLeave → canEnter)
    (members : human peter ∧ human martin)
    (pair : peter ≠ martin)
    (uniqueness : confined → (∀ x y, human x → human y → x = y))
    : canEnter ∧ ¬ confined := by
  exact ⟨reciprocity loss,fun h => pair (uniqueness h _ _ members.1 members.2)⟩

/-- ST I. 119.1, co. Four tests of the original-matter theory. -/
theorem the_first_theory_of_ancestral_matter_requires_more_than_rarefaction_to_explain_a_real_increase_of_substance
    (Event : Type)
    (growth : Event)
    (rarefies converts newlyCreated : Event → Prop)
    (alternatives : rarefies growth ∨ converts growth ∨ newlyCreated growth)
    (density : ¬ rarefies growth)
    (creation : ¬ newlyCreated growth)
    : converts growth ∧ ¬ (rarefies growth ∨ newlyCreated growth) := by
  exact ⟨(alternatives.resolve_left density).resolve_right creation,fun h => h.elim density creation⟩

/-- ST I. 119.1, co. The consequence for plants and other animals. -/
theorem the_natural_growth_of_a_plant_tests_the_universal_extension_of_the_no_conversion_theory
    (Event : Type)
    (plantGrowth : Event)
    (vegetative natural rarefies converts : Event → Prop)
    (plant : vegetative plantGrowth ∧ natural plantGrowth)
    (bounds : ∀ e, natural e → rarefies e ∨ converts e)
    (increase : ¬ rarefies plantGrowth)
    : (vegetative plantGrowth ∧ converts plantGrowth) ∧ ¬ (∀ e, vegetative e → ¬ converts e) := by
  have h := (bounds _ plant.2).resolve_left increase
  exact ⟨⟨plant.1,h⟩,fun all => all _ plant.1 h⟩

/-- ST I. 119.1, co. The living being and its generative instrument. -/
theorem the_power_communicated_to_a_generative_instrument_supplies_an_argument_for_at_least_that_power_in_the_principal
    (Agent : Type)
    (principal instrument : Agent)
    (acts : Agent → Prop)
    (derives : Agent → Agent → Prop)
    (source : derives instrument principal)
    (effective : acts instrument)
    (bound : ∀ x y, derives x y → acts x → acts y)
    : (acts instrument ∧ acts principal) ∧ ¬ (∀ x, derives x principal → acts x → ¬ acts principal) := by
  have h := bound _ _ source effective
  exact ⟨⟨effective,h⟩,fun all => all _ source effective h⟩

/-- ST I. 119.1, co. The second theory and the third position. -/
theorem the_need_to_restore_an_adults_lost_tissue_refutes_limiting_foods_incorporation_to_increase_in_size
    (Portion : Type)
    (replacement : Portion)
    (restores flesh belongs enlarges : Portion → Prop)
    (loss : restores replacement)
    (change : ∀ p, restores p → flesh p)
    (assimilation : ∀ p, flesh p → belongs p)
    (adult : ¬ enlarges replacement)
    : (belongs replacement ∧ ¬ enlarges replacement) ∧ ¬ (∀ p, belongs p → enlarges p) := by
  have h := nutritive_replacement_is_genuine_bodily_assimilation Portion replacement restores flesh belongs loss change assimilation
  exact ⟨⟨h,adult⟩,fun all => adult (all _ h)⟩

/-- ST I. 119.1, ad 1 Every food and the whole of a food. -/
theorem each_meal_having_a_discharged_part_is_consistent_with_another_part_becoming_flesh
    (Food Portion : Type)
    (meal : Food)
    (retained : Portion)
    (partOf : Portion → Food → Prop)
    (swallowed : Food → Prop)
    (discharged incorporated : Portion → Prop)
    (each : ∀ f, swallowed f → (∃ p, partOf p f ∧ discharged p))
    (eaten : swallowed meal)
    (component : partOf retained meal)
    (retainedPart : incorporated retained)
    (excludes : ∀ p, discharged p → ¬ incorporated p)
    : (∃ p, partOf p meal ∧ discharged p ∧ p ≠ retained) ∧ ¬ (∀ f p, swallowed f → partOf p f → discharged p) := by
  have h := Lombard.a_discharged_part_of_each_food_can_coexist_with_the_incorporation_of_another_part meal retained partOf swallowed discharged incorporated each eaten component retainedPart excludes
  exact ⟨h.1,h.2.1⟩

/-- ST I. 119.1, ad 1 Jerome and eventual departure. -/
theorem a_portion_which_leaves_later_can_have_been_assimilated_in_the_intervening_time
    (Time Portion : Type)
    (now later : Time)
    (p : Portion)
    (belongs : Portion → Time → Prop)
    (assimilated : belongs p now)
    (lost : ¬ belongs p later)
    : (now ≠ later ∧ belongs p now ∧ ¬ belongs p later) ∧ ¬ (∀ x, ¬ belongs x later → ¬ belongs x now) := by
  exact ⟨⟨fun eq => lost (eq ▸ assimilated),assimilated,lost⟩,fun all => all _ lost assimilated⟩

/-- ST I. 119.1, ad 2 Aristotle’s wood, stone and furnace. -/
theorem the_formal_and_material_descriptions_of_the_same_fire_can_persist_and_change_over_the_same_interval
    (Stage Form Matter : Type)
    (first second : Stage)
    (form : Stage → Form)
    (material : Stage → Matter)
    (identity : form first = form second)
    (change : material first ≠ material second)
    : (form first = form second ∧ material first ≠ material second) ∧ ¬ (∀ x y, form x = form y → material x = material y) := by
  exact ⟨⟨identity,change⟩,fun all => change (all _ _ identity)⟩

/-- ST I. 119.1, ad 3 The nutritive material and the root. -/
theorem replacement_of_an_incomplete_nutritional_material_does_not_require_restoration_of_a_lost_root_of_the_species_power
    (Loss : Type)
    (resource lostMember : Loss)
    (restored rootRemains : Loss → Prop)
    (replenishment : restored resource ∧ rootRemains resource)
    (loss : ¬ restored lostMember)
    : (resource ≠ lostMember ∧ restored resource ∧ rootRemains resource) ∧ ¬ (∀ x, restored x) := by
  exact ⟨⟨fun eq => loss (eq ▸ replenishment.1),replenishment⟩,fun all => loss (all _)⟩

/-- ST I. 119.1, ad 4 Growth, maintenance and decline. -/
theorem conversion_exceeding_matching_or_falling_short_of_loss_yields_three_distinct_phases
    (Stage : Type)
    (young mature old : Stage)
    (adds loses : Stage → Nat)
    (growth : loses young < adds young)
    (balance : adds mature = loses mature)
    (decline : adds old < loses old)
    : young ≠ mature ∧ mature ≠ old ∧ young ≠ old := by
  constructor
  · rintro rfl
    exact (Nat.ne_of_lt growth) balance.symm
  constructor
  · rintro rfl
    exact (Nat.ne_of_lt decline) balance
  · rintro rfl
    exact (Nat.not_lt_of_ge (Nat.le_of_lt growth)) decline

/-- ST I. 119.1, ad 5 Continuous renewal of an existing fire. -/
theorem a_chain_of_successive_replacements_can_preserve_one_living_individual_even_with_different_material_at_its_endpoints
    (Stage Being Matter : Type)
    (early middle late : Stage)
    (living : Stage → Being)
    (material : Stage → Matter)
    (first : living early = living middle)
    (next : living middle = living late)
    (consumption : material early ≠ material late)
    : (living early = living late ∧ material early ≠ material late) ∧ ¬ (∀ x y, living x = living y → material x = material y) := by
  have h := first.trans next
  exact ⟨⟨h,consumption⟩,fun all => consumption (all _ _ h)⟩

end Aquinas.Prima
