import Scholasticism.Aquinas.TheSubjectOfThinkingAndTheRangeOfItsObjects

namespace Aquinas.Prima

/-- ST I. 75.3, arg. 1 What follows from the common genus?. -/
theorem transferring_human_subsistence_to_the_other_animals_needs_an_invariance_rule_across_the_genus
    (Kind : Type)
    (human beast : Kind)
    (genus : Kind → Nat)
    (subsistentSoul : Kind → Prop)
    (animals : genus human = genus beast)
    (preceding : subsistentSoul human)
    (uniform : ∀ x y, genus x = genus y → (subsistentSoul x ↔ subsistentSoul y))
    : subsistentSoul beast ∧ (¬ subsistentSoul beast → ¬ (∀ x y, genus x = genus y → (subsistentSoul x ↔ subsistentSoul y))) := by
  exact ⟨(uniform _ _ animals).mp preceding,fun n all => n ((all _ _ animals).mp preceding)⟩

/-- ST I. 75.3, arg. 2 An argument by analogy between powers. -/
theorem the_analogy_of_reception_transfers_independent_exercise_only_if_every_receptive_power_has_the_same_relation_to_an_organ
    (Kind : Type)
    (sense intellect : Kind)
    (receptive independent : Kind → Prop)
    (powers : receptive sense ∧ receptive intellect)
    (prior : independent intellect)
    (common : ∀ x y, receptive x → receptive y → (independent x ↔ independent y))
    : independent sense ∧ (¬ independent sense → ¬ (∀ x y, receptive x → receptive y → (independent x ↔ independent y))) := by
  exact ⟨(common _ _ powers.2 powers.1).mp prior,fun n h => n ((h _ _ powers.2 powers.1).mp prior)⟩

/-- ST I. 75.3, arg. 3 Moving and being moved. -/
theorem the_beasts_movement_would_supply_a_separate_act_if_the_moving_soul_were_the_sole_operating_subject
    (Kind : Type)
    (animalMove : Kind)
    (directedBySoul limbMoved independent : Kind → Prop)
    (motion : directedBySoul animalMove ∧ limbMoved animalMove)
    (transfer : ∀ m, directedBySoul m → limbMoved m → independent m)
    : ∃ m, directedBySoul m ∧ independent m := by
  exact ⟨animalMove,motion.1,transfer _ motion.1 motion.2⟩

/-- ST I. 75.3, s. c. The two clauses from Gennadius. -/
theorem the_two_chapters_of_gennadius_give_opposite_judgments_about_a_souls_life_after_the_death_of_its_body
    (Kind : Type)
    (human beast : Kind)
    (animate survivesBodilyDeath : Kind → Prop)
    (living : animate human ∧ animate beast)
    (outcomes : survivesBodilyDeath human ∧ ¬ survivesBodilyDeath beast)
    : (human ≠ beast ∧ survivesBodilyDeath human ∧ ¬ survivesBodilyDeath beast) ∧ ¬ (∀ x, animate x → survivesBodilyDeath x) := by
  exact ⟨⟨fun e => outcomes.2 (e ▸ outcomes.1),outcomes⟩,fun all => outcomes.2 (all _ living.2)⟩

/-- ST I. 75.3, s. c. What the authority establishes. -/
theorem agreement_about_survival_can_coexist_with_different_uses_of_corporeal_for_a_created_intellectual_nature
    (Kind : Type)
    (soul : Kind)
    (created localized extended broadCorporeal narrowCorporeal : Kind → Prop)
    (spirit : created soul ∧ localized soul ∧ ¬ extended soul)
    (broad : ∀ x, created x → localized x → broadCorporeal x)
    (narrow : ∀ x, narrowCorporeal x → extended x)
    : (broadCorporeal soul ∧ ¬ narrowCorporeal soul) ∧ ¬ (∀ x, broadCorporeal x → narrowCorporeal x) := by
  have br := broad _ spirit.1 spirit.2.1
  have n := fun x => spirit.2.2 (narrow _ x)
  exact ⟨⟨br,n⟩,fun h => n (h _ br)⟩

/-- ST I. 75.3, co. Three accounts of sensory operation. -/
theorem three_positions_on_sensing_and_thinking_differ_in_which_operations_require_a_bodily_organ
    (Kind : Type)
    (earlier platonic aristotelian : Kind)
    (organicSense organicIntellect : Kind → Prop)
    (first : organicSense earlier ∧ organicIntellect earlier)
    (middle : ¬ organicSense platonic ∧ ¬ organicIntellect platonic)
    (last : organicSense aristotelian ∧ ¬ organicIntellect aristotelian)
    : earlier ≠ platonic ∧ earlier ≠ aristotelian ∧ platonic ≠ aristotelian := by
  exact ⟨fun e => middle.1 (e ▸ first.1),fun e => last.2 (e ▸ first.2),fun e => middle.1 (e ▸ last.1)⟩

/-- ST I. 75.3, co. The sensory act belongs to the composite. -/
theorem if_every_operation_of_a_sensitive_soul_depends_on_an_organ_then_it_cannot_supply_the_independent_operation_required_for_subsistence
    (Person Kind : Type)
    (soul : Person)
    (subsists : Person → Prop)
    (performs needs : Person → Kind → Prop)
    (independent : ∀ p, subsists p → (∃ f, performs p f ∧ ¬ needs p f))
    (organic : ∀ f, performs soul f → needs soul f)
    : ¬ subsists soul ∧ ¬ (∃ f, performs soul f ∧ ¬ needs soul f) := by
  have n := the_brute_soul_lacks_an_independent_operation Person Kind soul subsists performs needs independent organic
  exact ⟨n,fun ⟨f,act,nonorganic⟩ => nonorganic (organic _ act)⟩

/-- ST I. 75.3, ad 1 Specific difference and the genus animal. -/
theorem a_difference_of_substantial_form_can_distinguish_species_within_one_animal_genus
    (Kind : Type)
    (human brute : Kind)
    (genus form : Kind → Nat)
    (rational : Nat → Prop)
    (shared : genus human = genus brute)
    (difference : rational (form human) ∧ ¬ rational (form brute))
    : (genus human = genus brute ∧ form human ≠ form brute) ∧ ¬ (∀ x y, genus x = genus y → form x = form y) := by
  have n : form human ≠ form brute := fun e => difference.2 (e ▸ difference.1)
  exact ⟨⟨shared,n⟩,fun all => n (all _ _ shared)⟩

/-- ST I. 75.3, ad 2 An intense sensation and a difficult thought. -/
theorem the_effect_of_a_stronger_object_can_distinguish_sense_and_intellect_despite_their_common_receptivity
    (Kind : Type)
    (sense intellect : Kind)
    (before after : Kind → Nat)
    (receptive : Kind → Prop)
    (reception : receptive sense ∧ receptive intellect)
    (weakened : after sense < before sense)
    (improved : before intellect < after intellect)
    : (sense ≠ intellect ∧ receptive sense ∧ receptive intellect) ∧ ¬ (∀ x, receptive x → after x ≤ before x) := by
  refine ⟨⟨?_,reception⟩,fun all => (Nat.not_le_of_lt improved) (all _ reception.2)⟩
  intro e
  subst sense
  omega

/-- ST I. 75.3, ad 3 Commanding and executing movement. -/
theorem the_bodily_conditions_of_appetite_and_of_executing_a_command_exclude_both_routes_to_an_independent_animal_motion
    (Kind : Type)
    (motion commands executes bodily : Kind → Prop)
    (offices : ∀ m, motion m → commands m ∨ executes m)
    (passion : ∀ m, commands m → bodily m)
    (members : ∀ m, executes m → bodily m)
    : (∀ m, motion m → bodily m) ∧ ¬ (∃ m, motion m ∧ ¬ bodily m) := by
  have h := fun m v => (offices m v).elim (passion m) (members m)
  exact ⟨h,fun ⟨m,v,apart⟩ => apart (h m v)⟩

end Aquinas.Prima
