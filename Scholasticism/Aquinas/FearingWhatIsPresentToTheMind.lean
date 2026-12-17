import Scholasticism.Aquinas.MoralFear
import Scholasticism.Aquinas.TheDogThatSeesAHare

namespace Aquinas.FearingWhatIsPresentToTheMind

/-- Each stricter use of "passion" in the article adds a condition to
the preceding use. All four can be said of the same episode of fear. -/
theorem the_harmful_organic_movement_of_fear_meets_each_of_the_four_descriptions
    {E : Type} (e : E) (fear responsive appetite sensitive contracts altered harmful organicPassion : E → Prop)
    (afraid : fear e) (report : ∀ x, fear x → sensitive x ∧ contracts x)
    (body : ∀ x, contracts x → altered x) (proper : ∀ x, sensitive x → altered x → organicPassion x)
    (faculty : ∀ x, sensitive x → appetite x) (reception : ∀ x, appetite x → responsive x)
    (threat : ∀ x, fear x → harmful x) :
    responsive e ∧ appetite e ∧ (sensitive e ∧ altered e ∧ organicPassion e) ∧ harmful e := by
  have movement := report e afraid
  have narrow := MoralFear.fear_is_an_organic_appetitive_passion fear sensitive contracts altered organicPassion
    e report body proper afraid
  exact ⟨reception e (faculty e movement.1),faculty e movement.1,
    ⟨movement.1,body e movement.2,narrow⟩,threat e afraid⟩

/-- In the widest usage even receiving an intelligible object suffices.
The sequence of stricter descriptions is not reversible. -/
theorem receiving_an_object_need_not_be_an_appetitive_or_an_injurious_change :
    ∃ responds desires organic impaired : Nat → Prop,
      (∀ x, impaired x → organic x) ∧ (∀ x, organic x → desires x) ∧
      (∀ x, desires x → responds x) ∧ (responds 0 ∧ ¬ desires 0) ∧
      (desires 1 ∧ ¬ organic 1) ∧ (organic 2 ∧ ¬ impaired 2) ∧ impaired 3 := by
  refine ⟨fun _ => True,fun x => 1 ≤ x,fun x => 2 ≤ x,fun x => 3 ≤ x,?_,?_,fun _ _ => trivial,
    ⟨trivial,by decide⟩,⟨by decide,by decide⟩,⟨by decide,by decide⟩,by decide⟩ <;> omega

/-- In Damascene an interior movement can be a principle of an outward
act. In the Ethics a virtue is a habit. The two extensions come apart. -/
theorem an_interior_passion_can_be_a_principle_of_action_without_being_a_habit
    {E : Type} (recoil departure : E) (passion habit : E → Prop) (moves : E → E → Prop)
    (interior : passion recoil) (act : moves recoil departure) (classification : ∀ x, passion x → ¬ habit x) :
    (∃ x, moves recoil x) ∧ ¬ habit recoil ∧ ¬ (∀ x, (∃ y, moves x y) → habit x) := by
  have episode : ∃ x, moves recoil x := ⟨departure,act⟩
  have apart := classification recoil interior
  exact ⟨episode,apart,fun all => apart (all recoil episode)⟩

/-- An evil can now be apprehended as future while its physical
occurrence is later. The agent's presence has two distinct senses. -/
theorem present_apprehension_of_a_later_evil_can_precede_its_presence_in_reality
    (now arrival : Nat) (later : now < arrival) (represented : Nat → Prop) (noticed : represented now) :
    let physicallyPresent := fun t => arrival ≤ t
    (represented now ∧ ¬ physicallyPresent now) ∧ physicallyPresent arrival ∧
    ¬ (∀ t, represented t → physicallyPresent t) := by
  have absent := Nat.not_le_of_gt later
  exact ⟨⟨noticed,absent⟩,Nat.le_refl _,fun all => absent (all now noticed)⟩

/-- The earlier distinction between a present sensory cue and the unseen
outcome applies equally when instinct initiates avoidance of danger. -/
theorem an_animal_can_shrink_from_an_unseen_danger_on_seeing_a_present_sign
    {G : Type} (sign harm : G) (seen avoids : G → Prop) (prompts : G → G → Prop)
    (visible : seen sign) (future : ¬ seen harm) (cue : prompts sign harm)
    (instinct : ∀ c e, seen c → prompts c e → avoids e) :
    (seen sign ∧ sign ≠ harm) ∧ (avoids harm ∧ ¬ seen harm) ∧ ¬ (∀ g, avoids g → seen g) := by
  have applied := TheDogThatSeesAHare.a_present_sight_can_move_appetite_toward_a_distinct_unseen_outcome
    sign harm seen avoids prompts visible future cue instinct
  exact ⟨⟨visible,applied.1⟩,applied.2⟩

/-- Ranking contact with present harm above contact with future harm
does not rank every individual episode of sorrow above every fear. -/
theorem priority_by_presence_is_compatible_with_a_greater_fear_about_a_different_harm :
    ∃ future present : Nat → Nat, (∀ g, future g < present g) ∧ (∃ a b, present a < future b) := by
  exact ⟨id,fun g => g+1,Nat.lt_succ_self,⟨0,2,by decide⟩⟩

end Aquinas.FearingWhatIsPresentToTheMind
