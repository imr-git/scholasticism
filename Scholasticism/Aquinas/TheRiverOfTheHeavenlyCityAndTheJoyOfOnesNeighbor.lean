import Scholasticism.Aquinas.MoralGifts
import Scholasticism.Aquinas.ThePurchaseWithinReachAndTheFearThatRemains

namespace Aquinas.TheRiverOfTheHeavenlyCityAndTheJoyOfOnesNeighbor

/-- I-II.68.6 arg. 1, co., ad 1. The gift's ability to protect against evil presupposes an occasion of temptation. Its positive office of following the Spirit to a good end may continue in its absence. -/
theorem cessation_of_temptation_preserves_a_positive_operation_under_the_spirits_motion
    {P : Type} (submits follows tempted repels perfected : P → Prop) (p : P)
    (glory : submits p) (direction : ∀ x, submits x → follows x) (peace : ¬ tempted p)
    (occasion : ∀ x, repels x → tempted x) (good : ∀ x, follows x → perfected x) :
    (follows p ∧ perfected p ∧ ¬ repels p) ∧ ¬ (∀ x, follows x → repels x) := by
  obtain ⟨moved, safe⟩ := MoralGifts.the_essence_of_a_gift_remains_in_glory
    submits follows tempted p glory direction peace
  have noDefense : ¬ repels p := fun h => safe (occasion p h)
  exact ⟨⟨moved, good p moved, noDefense⟩, fun all => noDefense (all p moved)⟩

/-- I-II.68.6 arg. 2, ad 2 and ad 3. The objector has excluded the acts in this life. An act still possible in contemplation defeats the premise that all exercise is impossible. -/
theorem a_new_occurrence_of_an_act_is_enough_to_defeat_the_futility_objection
    {G A : Type} (exercises : G → A → Prop) (earthly contemplative : A → Prop) (gift : G)
    (lost : ∀ a, earthly a → ¬ exercises gift a)
    (present : ∃ a, contemplative a ∧ exercises gift a) :
    (∃ a, exercises gift a ∧ ¬ earthly a) ∧ ¬ (∀ a, ¬ exercises gift a) := by
  obtain ⟨act, _, works⟩ := present
  exact ⟨⟨act, works, fun h => lost act h works⟩, fun none => none act works⟩

/-- I-II.68.6 s.c. Ambrose's sevenfold stream reaches celestial spirits. To derive a conclusion about a human being requires a shared ground of receptivity; the assertion about the angels alone admits a counterexample. -/
theorem the_heavenly_spirits_in_ambroses_image_require_a_bridge_to_the_case_of_blessed_humans
    {P : Type} (angel blessed receptive : P → Prop)
    (referent : ∀ p, angel p → receptive p)
    (shared : ∀ p, blessed p → receptive p) :
    (∀ p, angel p ∨ blessed p → receptive p) ∧
      ∃ (isAngel isBlessed receives : Bool → Prop),
        (∀ p, isAngel p → receives p) ∧ ∃ p, isBlessed p ∧ ¬ receives p := by
  exact ⟨fun p pos => pos.elim (referent p) (shared p),
    fun p => p = false, fun p => p = true, fun p => p = false,
    fun _ h => h, true, rfl, Bool.noConfusion⟩

/-- I-II.68.6 ad 2. Wisdom retains certainty of the eternal good and fear can strengthen a person in the good already attained. Neither requires the same good to remain an object of hope. -/
theorem certainty_and_strength_can_concern_what_is_already_possessed_after_hope_ceases
    {P G : Type} (hopes possesses certain strong : P → G → Prop) (p : P) (g : G)
    (future : ∀ x o, hopes x o → ¬ possesses x o) (here : possesses p g)
    (certainty : certain p g) (strength : strong p g) :
    (certain p g ∧ strong p g ∧ ¬ hopes p g) ∧
      ¬ (∀ o, certain p o → strong p o → hopes p o) := by
  obtain ⟨ended, _⟩ := ThePurchaseWithinReachAndTheFearThatRemains.completion_ends_a_movement_toward_its_own_term
    hopes possesses p g future here
  exact ⟨⟨certainty, strength, ended⟩, fun rule => ended (rule g certainty strength)⟩

/-- I-II.68.6 ad 2. Removing a neighbor's distress removes the occasion for mercy. His good provides another object for the same inward affection, expressed as congratulation. -/
theorem affection_for_a_neighbor_can_issue_in_shared_joy_after_there_is_no_misery_to_relieve
    {P : Type} (cares relieves sharesJoy : P → P → Prop) (distressed happy : P → Prop)
    (p neighbor : P) (affection : cares p neighbor) (peace : ¬ distressed neighbor)
    (joy : happy neighbor) (mercy : ∀ x y, relieves x y → distressed y)
    (piety : ∀ x y, cares x y → happy y → sharesJoy x y) :
    (cares p neighbor ∧ sharesJoy p neighbor ∧ ¬ relieves p neighbor) ∧
      ¬ (∀ x y, cares x y → relieves x y) := by
  have cease : ¬ relieves p neighbor := fun h => peace (mercy _ _ h)
  exact ⟨⟨affection, piety _ _ affection joy, cease⟩, fun all => cease (all _ _ affection)⟩

/-- I-II.68.6 ad 2. Illumination need not require a brother's instruction, rational fullness correction of a rash step, confidence a current danger, or the fullness of knowledge a continuing lack. Each inference fixes its respective object. -/
theorem loss_of_teaching_haste_danger_and_ignorance_leaves_distinct_positive_offices
    {Office : Type} (earthly perfected : Office → Prop) (light reason courage knowledge : Office)
    (former : ¬ earthly light ∧ ¬ earthly reason ∧ ¬ earthly courage ∧ ¬ earthly knowledge)
    (full : perfected light ∧ perfected reason ∧ perfected courage ∧ perfected knowledge) :
    ∀ o, o = light ∨ o = reason ∨ o = courage ∨ o = knowledge → perfected o ∧ ¬ earthly o := by
  intro o h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨full.1, former.1⟩
  · exact ⟨full.2.1, former.2.1⟩
  · exact ⟨full.2.2.1, former.2.2.1⟩
  · exact ⟨full.2.2.2, former.2.2.2⟩

/-- I-II.68.6 arg. 3 and ad 3. In the future condition all the gifts have acts concerning contemplation. Hence a gift formerly exercised in the active life can have another act after its former matter is withdrawn. -/
theorem even_a_gift_previously_active_can_exercise_a_contemplative_office
    {G A : Type} (acts : G → A → Prop) (contemplative activeMatter : A → Prop) (previouslyActive : G → Prop)
    (g : G) (work : previouslyActive g) (everyGift : ∀ h, ∃ a, acts h a ∧ contemplative a)
    (different : ∀ a, contemplative a → ¬ activeMatter a) :
    (∃ a, acts g a ∧ ¬ activeMatter a) ∧
      ¬ (∀ h a, previouslyActive h → acts h a → activeMatter a) := by
  obtain ⟨a, exerc, form⟩ := everyGift g
  exact ⟨⟨a, exerc, different a form⟩, fun all => different a form (all g a work exerc)⟩

/-- I-II.68.6 ad 2. Having put hunger to an end in the earlier state
settles no predicate about the future state until an interpretation of
the image of the belly of the mind and a premise of fulfillment are supplied. -/
theorem the_former_fast_does_not_by_itself_entail_future_fullness_of_knowledge :
    ∃ (overcomesHunger full : Bool → Prop), overcomesHunger false ∧ ¬ full true ∧
      ¬ (∀ p, overcomesHunger p → full true) :=
  ⟨fun p => p = false, fun _ => False, rfl, id, fun rule => rule false rfl⟩

end Aquinas.TheRiverOfTheHeavenlyCityAndTheJoyOfOnesNeighbor
