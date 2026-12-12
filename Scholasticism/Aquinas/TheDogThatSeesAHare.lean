import Scholasticism.Aquinas.MoralHope
import Scholasticism.Aquinas.OneIntentionAndSeveralGoods

namespace Aquinas.TheDogThatSeesAHare

/-- The sign is the contrast in the same animal's conduct. The text
describes distance as the relevant difference between the two cases. -/
theorem approach_to_the_nearer_prey_and_rest_at_the_greater_distance_have_different_grounds
    {G : Type} (near far : G) (pursues appraises : G → Prop) (distance : G → Nat) (reach : Nat)
    (nearby : distance near ≤ reach) (remote : ¬ distance far ≤ reach)
    (start : ∀ g, distance g ≤ reach → pursues g) (limit : ∀ g, appraises g → distance g ≤ reach)
    (sign : ∀ g, pursues g → appraises g) :
    (pursues near ∧ appraises near) ∧ (¬ appraises far ∧ ¬ pursues far) ∧ near ≠ far := by
  have distant := fun h : appraises far => remote (limit far h)
  have contrast := MoralHope.animal_hope_inferred_from_selective_pursuit pursues appraises near far
    (start near nearby) distant sign
  exact ⟨⟨start near nearby,contrast.1⟩,⟨distant,contrast.2⟩,fun eq => remote (eq ▸ nearby)⟩

/-- A captive or resting dog supplies a limit on the inference from
inaction alone. Nothing in a motion's being a sign licenses its converse. -/
theorem absence_of_pursuit_alone_cannot_establish_an_estimate_of_impossibility :
    ∃ pursues appraises : Bool → Prop, (∀ g, pursues g → appraises g) ∧
    (∃ g, pursues g) ∧ (∃ g, ¬ pursues g ∧ appraises g) := by
  exact ⟨fun g => g = true,fun _ => True,fun _ _ => trivial,⟨true,rfl⟩,
    ⟨false,by decide,trivial⟩⟩

/-- The same outcome can be possible under some circumstances while
beyond a particular animal's power in its present circumstances. -/
theorem a_possible_capture_can_exceed_the_present_range_of_this_animal
    (reach far : Nat) (distant : reach < far) :
    (∃ separation : Nat, separation ≤ reach) ∧ ¬ far ≤ reach ∧
    ¬ ((∃ separation : Nat, separation ≤ reach) → far ≤ reach) := by
  have general : ∃ separation : Nat, separation ≤ reach := ⟨reach,Nat.le_refl _⟩
  have limit := Nat.not_le_of_gt distant
  exact ⟨general,limit,fun h => limit (h general)⟩

/-- Seeing the hare now and seeing its eventual capture are distinct.
A seen occasion can prompt pursuit of an outcome that remains unseen. -/
theorem a_present_sight_can_move_appetite_toward_a_distinct_unseen_outcome
    {G : Type} (hare capture : G) (seen sought : G → Prop) (prompts : G → G → Prop)
    (visible : seen hare) (future : ¬ seen capture) (cue : prompts hare capture)
    (appetite : ∀ c e, seen c → prompts c e → sought e) :
    hare ≠ capture ∧ (sought capture ∧ ¬ seen capture) ∧ ¬ (∀ g, sought g → seen g) := by
  have pursuit := appetite hare capture visible cue
  exact ⟨fun eq => future (eq ▸ visible),⟨pursuit,future⟩,fun all => future (all capture pursuit)⟩

/-- For Aquinas the animal's instinct is given by a foreseeing
intellect. An animal can therefore be directed to its food without
directing the means by its own rational foresight. -/
theorem the_foreseeing_director_and_the_animal_which_seeks_food_can_be_distinguished
    {A : Type} (animal director : A) (beast instinct directed principal orders rational seeks : A → Prop)
    (foresees : A → Prop) (instills : A → A → Prop) (creature : beast animal)
    (gift : ∀ x, beast x → instills director x) (knows : foresees director)
    (rule : ∀ x, instills director x → instinct x) (move : ∀ x, instinct x → directed x)
    (plan : ∀ x, principal x → orders x) (reason : ∀ x, orders x → rational x)
    (brute : ∀ x, beast x → ¬ rational x) (anticipation : ∀ x, foresees x → rational x)
    (food : seeks animal) :
    (foresees director ∧ instills director animal) ∧ (directed animal ∧ ¬ principal animal) ∧
    ¬ foresees animal ∧ animal ≠ director := by
  have reads := OneIntentionAndSeveralGoods.aiming_by_instinct_and_ordering_ones_own_means_are_unequal_conditions
    animal beast instinct directed principal orders rational seeks creature
    (fun x b => rule x (gift x b)) move plan reason brute food
  have lacks := fun h : foresees animal => brute animal creature (anticipation animal h)
  exact ⟨⟨knows,gift animal creature⟩,reads.1.2,lacks,fun eq => lacks (eq ▸ knows)⟩

/-- Having the irascible power allows its exercise when an arduous good
is encountered. Possession by itself does not make every moment an act. -/
theorem a_capacity_for_sensitive_hope_can_persist_across_exercise_and_rest :
    ∃ irascible occasion : Bool → Prop, (∀ t, irascible t) ∧
    (∃ t, irascible t ∧ occasion t) ∧ (∃ t, irascible t ∧ ¬ occasion t) := by
  exact ⟨fun _ => True,fun t => t = true,fun _ => trivial,⟨true,trivial,rfl⟩,
    ⟨false,trivial,by decide⟩⟩

/-- Cajetan changes the terrain as the quail comes nearer. Horizontal
distance can decrease at the very moment capture goes out of reach. -/
theorem a_quail_in_a_tree_can_be_nearer_yet_cease_to_be_within_reach
    (near far reach : Nat) (closer : near < far) (onGround : far ≤ reach) :
    let catchable := fun (distance : Nat) (inTree : Bool) => distance ≤ reach ∧ inTree = false
    catchable far false ∧ ¬ catchable near true ∧ near ≤ reach ∧
      ¬ (∀ d e t u, d < e → catchable e t → catchable d u) := by
  dsimp only
  have ground : far ≤ reach ∧ false = false := ⟨onGround,rfl⟩
  exact ⟨ground,fun h => Bool.noConfusion h.2,Nat.le_trans (Nat.le_of_lt closer) onGround,
    fun all => Bool.noConfusion (all near far false true closer ground).2⟩

end Aquinas.TheDogThatSeesAHare
