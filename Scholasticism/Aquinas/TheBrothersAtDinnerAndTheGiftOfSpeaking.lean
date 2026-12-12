import Scholasticism.Aquinas.MoralGifts
import Scholasticism.Aquinas.OrdinaryVirtueAndReadinessForGreatExpenditure

namespace Aquinas.TheBrothersAtDinnerAndTheGiftOfSpeaking

/-- I-II.68.5 arg. 1 and ad 1. Paul's unequal distribution of the word of wisdom and the word of knowledge can hold among people who both have the underlying gifts. -/
theorem a_distribution_of_speech_is_compatible_with_the_same_saving_gifts_in_both_speakers :
    ∃ (word saving : Bool → Bool → Prop),
      (word true true ∧ ¬ word true false) ∧
      (word false false ∧ ¬ word false true) ∧ (∀ person office, saving person office) := by
  exact ⟨fun p g => p = g, fun _ _ => True,
    ⟨rfl, Bool.noConfusion⟩, ⟨rfl, Bool.noConfusion⟩, fun _ _ => trivial⟩

/-- I-II.68.5 arg. 2 and ad 2. Augustine concerns the ability to assist believers and answer adversaries. Its absence in many believers does not imply absence of their personal readiness. -/
theorem a_believer_can_know_what_to_believe_without_being_able_to_defend_it
    {P : Type} (believes knowsContent canTeach canDefend : P → Prop) (learner : P)
    (faith : believes learner) (content : ∀ p, believes p → knowsContent p)
    (limit : ¬ canDefend learner) :
    (knowsContent learner ∧ ¬ (canTeach learner ∧ canDefend learner)) ∧
      ¬ (∀ p, knowsContent p → canDefend p) :=
  ⟨⟨content learner faith, fun both => limit both.2⟩, fun rule => limit (rule learner (content learner faith))⟩

/-- I-II.68.5 arg. 3, s.c. and ad 3. Gregory’s interdependent offices establish coexistence when each support is necessary for a gift to be present as perfect. A counterfactual about a missing support implies no case of isolated possession. -/
theorem the_feast_interpreted_as_mutual_support_needs_a_condition_on_perfect_gifts
    {G : Type} (complete present : G → Prop) (serves : G → G → Prop)
    (support : ∀ g h, complete g → serves h g → present h) (g h : G)
    (helps : serves h g) :
    (complete g → present h) ∧ (¬ present h → ¬ complete g) ∧
      ¬ (complete g ∧ ¬ present h) := by
  have req : complete g → present h := fun whole => support g h whole helps
  exact ⟨req, fun missing whole => missing (req whole), fun both => both.2 (req both.1)⟩

/-- I-II.68.5 co. The two directions rely respectively on no saving gift without charity, and charity bringing the indwelling Spirit with every such gift. -/
theorem one_saving_gift_and_charity_have_the_same_bearers_under_the_indwelling_premises
    {P G : Type} (hasGift : P → G → Prop) (charity dwells : P → Prop) (g : G)
    (needs : ∀ p k, hasGift p k → charity p) (presence : ∀ p, charity p → dwells p)
    (allGifts : ∀ p k, dwells p → hasGift p k) :
    ∀ p, (hasGift p g ↔ charity p) ∧ (hasGift p g → ∀ h, hasGift p h) := by
  intro p
  exact ⟨⟨needs p g, fun love => allGifts p g (presence p love)⟩, fun received =>
    MoralGifts.gifts_are_connected_through_charity hasGift charity dwells p g received needs presence allGifts⟩

/-- I-II.68.5 ad 3. The absence of a partner can leave a recognizable local ability while excluding the fully constituted gift, on the premise that the partner is required for perfection. -/
theorem understanding_in_isolation_can_name_an_ability_without_naming_a_complete_gift
    {P : Type} (grasps wise gift : P → Prop) (p : P)
    (capacity : grasps p) (missing : ¬ wise p) (requires : ∀ x, gift x → wise x) :
    (grasps p ∧ ¬ gift p) ∧ ¬ (∀ x, grasps x → gift x) := by
  have gap : ¬ gift p := fun full => missing (requires p full)
  exact ⟨⟨capacity, gap⟩, fun same => gap (same p capacity)⟩

/-- I-II.68.5 ad 3. Aquinas's final example reuses the argument for
the connection of the cardinal virtues. A measured response in one
matter cannot count as perfect temperance if justice's end is absent. -/
theorem a_measured_response_to_pleasure_can_survive_the_loss_of_the_just_end_required_for_perfect_virtue
    {V : Type} (measured rightEnd perfect : V → Prop) (prudence : Prop)
    (pleasure justice : V) (localAct : measured pleasure) (injustice : ¬ rightEnd justice)
    (rectitude : prudence → ∀ v, rightEnd v) (requires : ∀ v, perfect v → prudence) :
    (measured pleasure ∧ ¬ perfect pleasure) ∧ ¬ (∀ v, measured v → perfect v) := by
  obtain ⟨restraint, _, impaired⟩ :=
    OrdinaryVirtueAndReadinessForGreatExpenditure.disorder_in_one_end_leaves_room_for_local_self_control_but_excludes_perfect_virtue
      measured rightEnd perfect prudence pleasure justice localAct injustice rectitude requires
  exact ⟨⟨restraint, impaired pleasure⟩, fun all => impaired pleasure (all pleasure restraint)⟩

end Aquinas.TheBrothersAtDinnerAndTheGiftOfSpeaking
