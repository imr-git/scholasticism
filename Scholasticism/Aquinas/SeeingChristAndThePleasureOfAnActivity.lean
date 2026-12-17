import Scholasticism.Aquinas.DelightAndItsObject

namespace Aquinas.SeeingChristAndThePleasureOfAnActivity

/-- I–II.4.1 arg. 1 and ad 1. Augustine distinguishes the object seen from the mode of seeing. The whole reward gives joy to the recipient. -/
theorem seeing_the_same_christ_in_humility_does_not_make_that_sight_the_promised_reward
    {P O G : Type} (witness recipient : P) (christ : O) (vision : G)
    (earthly faceToFace : P → O → Prop) (awarded : P → G → Prop) (rests delights : P → Prop)
    (saw : earthly witness christ) (otherMode : ¬ faceToFace witness christ)
    (paid : awarded recipient vision) (whole : ∀ g, awarded recipient g → g = vision)
    (promised : ∀ p, awarded p vision → faceToFace p christ)
    (settled : ∀ p, awarded p vision → rests p) (joy : ∀ p, rests p → delights p) :
    (¬ ∀ p, earthly p christ → faceToFace p christ) ∧
      faceToFace recipient christ ∧ delights recipient ∧ ¬ ∃ g, awarded recipient g ∧ g ≠ vision := by
  have result := Aquinas.DelightAndItsObject.payment_of_one_entire_reward_can_entail_repose_without_a_second_payment
    recipient vision awarded rests delights paid whole settled joy
  exact ⟨fun transfer => otherMode (transfer _ saw), promised _ paid, result⟩

/-- I–II.4.1 ad 3. Aristotle’s flute-lover tests whether the hindrance belongs to the pleasure absolutely or in relation to an activity. -/
theorem one_pleasure_can_favor_music_and_divert_attention_from_an_argument
    {J A : Type} (musicJoy : J) (music reasoning : A)
    (proper preferredElsewhere sustains impedes : J → A → Prop)
    (musical : proper musicJoy music) (competes : preferredElsewhere musicJoy reasoning)
    (intensifies : ∀ j a, proper j a → sustains j a)
    (drawsAway : ∀ j a, preferredElsewhere j a → impedes j a)
    (opposed : ∀ j a, sustains j a → ¬ impedes j a) :
    music ≠ reasoning ∧ sustains musicJoy music ∧ impedes musicJoy reasoning ∧
      ¬ ∃ harmful : J → Prop, ∀ j a, impedes j a ↔ harmful j := by
  have strength := intensifies _ _ musical
  have hindrance := drawsAway _ _ competes
  have intact := opposed _ _ strength
  refine ⟨fun same => intact (same.symm ▸ hindrance), strength, hindrance, ?_⟩
  rintro ⟨harmful, absolute⟩
  exact intact ((absolute musicJoy music).mpr ((absolute musicJoy reasoning).mp hindrance))

/-- I–II.4.1 ad 3. Pa omits the comparative words. Nonnegative losses give models of the shortened sentence with opposite comparisons. -/
theorem impairment_of_speculation_leaves_the_comparison_with_prudence_undecided
    : (∃ speculative practical : Nat, 0 < speculative ∧ practical < speculative) ∧
      (∃ speculative practical : Nat, 0 < speculative ∧ speculative < practical) ∧
      (∃ speculative practical : Nat, speculative < practical ∧ ¬ 0 < speculative) := by
  exact ⟨⟨2, 1, by decide, by decide⟩, ⟨1, 2, by decide, by decide⟩,
    ⟨0, 1, by decide, by decide⟩⟩

end Aquinas.SeeingChristAndThePleasureOfAnActivity
