import Scholasticism.Aquinas.TheToothacheAndTheStudyOfScripture
import Scholasticism.Aquinas.ContemplationAndItsLimits
import Scholasticism.Aquinas.MoralSorrowRemedies

namespace Aquinas.TheSplendorOfTruthAndTheMartyrsTestimony

/-- The general conclusion gives mitigation. The comparative conclusion
requires two further premises about love of wisdom and its delight. -/
theorem greater_love_of_wisdom_can_strengthen_the_relief_given_by_contemplation
    {T : Type} (m : MoralSorrowRemedies.Account T) (first second : T)
    (contemplates loves : T → Prop) (love delight relief : T → Nat)
    (acts : contemplates first ∧ contemplates second) (lovers : loves first ∧ loves second)
    (wisdom : ∀ t, contemplates t → loves t → m.pleasant t)
    (growth : love first < love second)
    (affinity : ∀ a b, contemplates a → contemplates b → love a < love b → delight a < delight b)
    (efficacy : ∀ a b, delight a < delight b → relief a < relief b) :
    (m.relievesSorrow first ∧ m.relievesSorrow second) ∧ relief first < relief second := by
  exact ⟨⟨MoralSorrowRemedies.contemplation_supports_joy m contemplates loves acts.1 lovers.1 wisdom,
    MoralSorrowRemedies.contemplation_supports_joy m contemplates loves acts.2 lovers.2 wisdom⟩,
    efficacy first second (affinity first second acts.1 acts.2 growth)⟩

/-- A frustrated inquiry and the discovery of an unwelcome fact give
two reasons for grief. Delight at knowing can coexist with the latter. -/
theorem the_difficulty_of_inquiry_and_an_unwelcome_truth_supply_different_reasons_for_sorrow
    {T : Type} (search discovery : T) (frustrated knows unwelcome grieves delights : T → Prop)
    (obstacle : frustrated search ∧ ¬ knows search) (success : knows discovery ∧ unwelcome discovery)
    (effort : ∀ t, frustrated t → grieves t) (content : ∀ t, knows t → unwelcome t → grieves t)
    (act : ∀ t, knows t → delights t) :
    (grieves search ∧ ¬ knows search) ∧ (grieves discovery ∧ delights discovery) ∧
      ¬ (∀ t, grieves t → ¬ delights t) := by
  have grief := content discovery success.1 success.2
  have joy := act discovery success.1
  exact ⟨⟨effort search obstacle.1,obstacle.2⟩,⟨grief,joy⟩,fun all => all discovery grief joy⟩

/-- Cajetan's triangle is a speculative object. Knowing the truth
can perfect the knower even if the theorem commands no pursuit. -/
theorem contemplating_a_triangle_can_please_without_its_object_commanding_any_action
    {T : Type} (counsel triangle : T) (directs possesses perfects movesAppetite : T → Prop)
    (command : directs counsel) (expected : ¬ possesses counsel)
    (known : possesses triangle) (speculative : ¬ directs triangle)
    (truth : ∀ t, possesses t → perfects t) (goodOfAct : ∀ t, perfects t → movesAppetite t) :
    (movesAppetite triangle ∧ ¬ directs triangle) ∧ ¬ (∀ t, directs t → possesses t) := by
  have result := ContemplationAndItsLimits.directing_to_a_good_and_possessing_truth_in_act_have_different_conditions
    counsel triangle directs possesses perfects command expected known truth
  exact ⟨⟨goodOfAct triangle result.1,speculative⟩,result.2.1⟩

/-- The two alternatives in Augustine's conditional leave room for pain
still perceived and lightly borne. Neither alternative establishes that
the illumination occurred on the day when the tooth ached. -/
theorem bearing_a_toothache_lightly_is_a_distinct_outcome_in_augustines_conditional :
    (∃ illuminated feels bearsLightly : Bool → Prop,
      (∀ t, illuminated t → ¬ feels t ∨ bearsLightly t) ∧
      (illuminated true ∧ feels true ∧ bearsLightly true) ∧
      (¬ illuminated false ∧ feels false ∧ ¬ bearsLightly false)) := by
  exact ⟨fun t => t = true,fun _ => True,fun t => t = true,by decide⟩

/-- James commends joy in trial on account of the fruit of testing.
The premise connecting the hoped-for good with delight is distinct
from the continued presence of affliction. -/
theorem hope_of_the_fruit_of_trial_can_sustain_joy_while_bodily_affliction_persists
    {T : Type} (trial : T) (painful hopes enjoys attends aided absorbed : T → Prop)
    (torment : painful trial) (promised : hopes trial) (joy : ∀ t, hopes t → enjoys t)
    (retains : ∀ t, enjoys t → attends t) (helps : ∀ t, attends t → aided t)
    (exclusive : ∀ t, absorbed t → ¬ attends t) :
    (painful trial ∧ enjoys trial ∧ aided trial) ∧ ¬ absorbed trial := by
  have delight := joy trial promised
  have kept := TheToothacheAndTheStudyOfScripture.love_of_study_can_keep_attention_from_being_wholly_absorbed_by_pain
    trial painful enjoys attends aided absorbed torment delight retains helps exclusive
  exact ⟨⟨kept.1.1,delight,kept.1.2⟩,kept.2⟩

/-- Interpret false as the lower faculty and true as the higher.
The reverse reading alone licenses no downward inference.
Reciprocity supplies exactly the missing direction. -/
theorem an_upward_overflow_alone_does_not_carry_contemplative_joy_to_sense :
    (∃ flows : Bool → Bool → Prop, flows false true ∧ ¬ flows true false) ∧
    (∀ flows : Bool → Bool → Prop, flows false true →
      (∀ a b, flows a b → flows b a) → flows true false) := by
  exact ⟨⟨fun a b => a = false ∧ b = true,by decide⟩,fun _ upward reciprocal => reciprocal false true upward⟩

end Aquinas.TheSplendorOfTruthAndTheMartyrsTestimony
