import Scholasticism.Aquinas.MoralHabitSubjects
import Scholasticism.Aquinas.MemoryUnderstandingAndLearningDisputed

namespace Aquinas.TheTamedAnimalAndThePracticeOfRecollection

/-- I–II.50.3 co. The unit of comparison is the power under a mode of
operation. One determination restricts its exercise under instinct. The same
sensitive faculty can act in alternative ways insofar as it obeys reason. -/
theorem what_is_fixed_under_instinct_can_be_open_to_different_actions_under_command
    {A : Type} (available : Bool → A → Prop) (admitsHabit : Bool → Prop) (p q : A)
    (alternatives : ∀ s, admitsHabit s → ∃ a b, available s a ∧ available s b ∧ a ≠ b)
    (fixed : ∀ a b, available false a → available false b → a = b)
    (choice : available true p ∧ available true q ∧ p ≠ q) :
    ¬ admitsHabit false ∧ ¬ (∀ s a b, available s a → available s b → a = b) := by
  have restricted := MoralHabitSubjects.instinct_fixed_to_one_excludes_operative_habit
    available admitsHabit (fun s => s = false) false alternatives
    (fun s a b e => by subst s; exact fixed a b) rfl
  exact ⟨restricted, fun allFixed => choice.2.2 (allFixed true p q choice.1 choice.2.1)⟩

/-- Nutrition and appetite alike lack reasoning as their proper operation. The
contrast in their susceptibility to command refutes the proposed transfer.
Courage supplies a witness of an excellence belonging to a responsive power. -/
theorem sharing_the_absence_of_reasoning_does_not_transfer_the_nutritive_powers_exclusion_of_virtue
    {P : Type} (reasons obeys : P → Prop) (supportsVirtue : P → Prop) (nutrition appetite : P)
    (shared : ¬ reasons nutrition ∧ ¬ reasons appetite)
    (nutritionFixed : ¬ obeys nutrition) (needed : ∀ p, supportsVirtue p → obeys p)
    (courage : supportsVirtue appetite) :
    ¬ supportsVirtue nutrition ∧ obeys appetite ∧ appetite ≠ nutrition ∧
      ¬ (∀ p, ¬ reasons p → ¬ supportsVirtue p) := by
  have responsive := needed appetite courage
  exact ⟨fun h => nutritionFixed (needed nutrition h), responsive,
    fun e => nutritionFixed (e ▸ responsive), fun h => h appetite shared.2 courage⟩

/-- A trained animal can carry a bodily disposition and act differently as a
result of another's direction. Aquinas requires self-command to use or refrain
for the full account of an operative habit. -/
theorem another_agents_training_can_alter_conduct_without_giving_the_animal_command_over_its_use
    {B : Type} (retainsTraining tamed selfCommands properHabit healthy : B → Prop) (animal : B)
    (retains : retainsTraining animal) (observed : ∀ b, retainsTraining b → tamed b)
    (body : healthy animal) (use : ∀ b, properHabit b → selfCommands b) (sense : ¬ selfCommands animal) :
    healthy animal ∧ tamed animal ∧ ¬ properHabit animal ∧ ¬ (∀ b, tamed b → selfCommands b) := by
  have result := observed animal retains
  exact ⟨body, result, fun h => sense (use animal h), fun h => sense (h animal result)⟩

/-- Augustine's discussion of nurturing charity goes beyond the animal
example. Abstaining under threat and refraining from love of the good
can give the same exterior result with a different motive. -/
theorem the_same_outward_restraint_can_proceed_from_fear_or_from_love_of_the_good :
    ∃ refrains fromFear forLove : Bool → Prop,
      refrains false ∧ refrains true ∧ fromFear false ∧ forLove true ∧ ¬ forLove false ∧
      ¬ (∀ b, refrains b → forLove b) := by
  exact ⟨fun _ => True, fun b => b = false, fun b => b = true, True.intro, True.intro,
    rfl, rfl, Bool.noConfusion, fun h => Bool.noConfusion (h false True.intro)⟩

/-- Failure of the particular apprehensive faculty to know universals does
not entail an inability to form dispositions in appetite, or even an inability
to recall particulars under deliberate direction. -/
theorem knowledge_of_universals_is_not_required_for_every_deliberately_exercised_sensitive_capacity
    {P : Type} (sensitive knowsUniversals practiced : P → Prop) (remember desire : P)
    (cases : sensitive remember ∧ sensitive desire) (abilities : practiced remember ∧ practiced desire)
    (particular : ∀ p, sensitive p → ¬ knowsUniversals p) :
    ¬ knowsUniversals remember ∧ ¬ knowsUniversals desire ∧ practiced desire ∧
    ¬ (∀ p, sensitive p → ¬ knowsUniversals p → ¬ practiced p) := by
  exact ⟨particular remember cases.1, particular desire cases.2, abilities.2,
    fun h => h remember cases.1 (particular remember cases.1) abilities.1⟩

/-- A familiar succession of images can be followed in stages. The example is
conditional on the intervening cues occurring as usual, not a claim that every
attempt at recollection follows the same path without interruption. -/
theorem two_familiar_stages_of_recollection_can_recover_the_season_from_the_initial_image
    {C : Type} (cue : C → C) (milk middle autumn : C) (m n : Nat)
    (first : MemoryUnderstandingAndLearningDisputed.followCue cue m milk = middle)
    (second : MemoryUnderstandingAndLearningDisputed.followCue cue n middle = autumn) :
    MemoryUnderstandingAndLearningDisputed.followCue cue (m+n) milk = autumn := by
  rw [MemoryUnderstandingAndLearningDisputed.a_memorial_sequence_can_recover_a_later_item_by_ordered_recollection,
    first, second]

/-- The eye and ear are determined to their respective sensible objects;
recollecting the sensible thing deliberately need not be a present exercise
of sight or hearing. These two states can therefore differ while the internal
image is retained in both. -/
theorem recollecting_a_color_can_persist_when_the_external_object_is_absent :
    ∃ present remembers sees : Bool → Prop,
      (∀ s, sees s → present s) ∧ sees true ∧ remembers true ∧ remembers false ∧
        ¬ present false ∧ ¬ (∀ s, remembers s → sees s) := by
  exact ⟨fun lit => lit = true, fun _ => True, fun lit => lit = true, fun _ h => h,
    rfl, True.intro, True.intro, Bool.noConfusion, fun h => Bool.noConfusion (h false True.intro)⟩

/-- Aquinas assigns both good and bad dispositions to the powers that admit
direction by reason. In the appetitive case the measure of the disposition is
whether its object and mode conform to right reason. -/
theorem repeated_appetitive_responses_can_give_contrary_dispositions_in_one_responsive_power
    {H P : Type} (seat : H → P) (established : Bool → H → Prop) (conforms : H → Prop) (p : P) (courage rashness : H)
    (trained : established false courage ∧ established true rashness)
    (same : seat courage = p ∧ seat rashness = p) (measure : conforms courage ∧ ¬ conforms rashness) :
    ∃ h k, seat h = p ∧ seat k = p ∧ established false h ∧ established true k ∧ conforms h ∧ ¬ conforms k ∧ h ≠ k := by
  exact ⟨courage,rashness,same.1,same.2,trained.1,trained.2,measure.1,measure.2,
    fun e => measure.2 (e ▸ measure.1)⟩

end Aquinas.TheTamedAnimalAndThePracticeOfRecollection
