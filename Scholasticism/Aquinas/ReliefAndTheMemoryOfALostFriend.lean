import Scholasticism.Aquinas.MoralSorrowRemedies
import Scholasticism.Aquinas.WhatJoyAndSorrowAreAbout

namespace Aquinas.ReliefAndTheMemoryOfALostFriend

/-- The universal quantifiers in the answer range independently over
pleasures and sorrows of a subject. The bridge is the common condition
of appetite, not the identity of their particular objects. -/
theorem any_actual_repose_in_good_can_mitigate_a_sorrow_from_another_source
    {J S : Type} (pleasant rests : J → Prop) (afflicts : S → Prop) (relieves : J → S → Prop)
    (repose : ∀ j, pleasant j → rests j)
    (restAgainstFatigue : ∀ j s, rests j → afflicts s → relieves j s) :
    ∀ j s, pleasant j → afflicts s → relieves j s := by
  intro j s pleasure sorrow
  let account : MoralSorrowRemedies.Account J :=
    { pleasant := pleasant, repose := rests, relievesSorrow := fun a => relieves a s
      restInGood := repose, restAgainstFatigue := fun a r => restAgainstFatigue a s r sorrow }
  exact MoralSorrowRemedies.pleasure_as_rest account pleasure

/-- The first reply returns to I-II.35.4. Even where the objects do
not make the affects specific contraries, their contrary effects in
the subject let each impede the other. -/
theorem the_contraries_used_in_a_remedy_can_be_opposed_in_the_subject_alone
    {A : Type} (rest flight : A → Prop) (relieves impedes specific : A → A → Prop)
    (joy grief : A) (quiet : rest joy) (repelled : flight grief)
    (support : ∀ a b, rest a → flight b → relieves a b)
    (burden : ∀ a b, flight a → rest b → impedes a b) (different : ¬ specific joy grief) :
    (relieves joy grief ∧ ¬ specific joy grief) ∧ impedes grief joy ∧
      ¬ (∀ a b, relieves a b → specific a b) := by
  have h := WhatJoyAndSorrowAreAbout.relief_and_interference_can_belong_to_the_same_subject_across_different_objects
    rest flight relieves impedes specific joy grief quiet repelled support burden different
  exact ⟨⟨h.1.1,different⟩,h.1.2,h.2⟩

/-- Aristotle's condition on displacing pain is stronger than the
claim about mitigation. Read subtraction as a finite countermodel
to the implication from partial relief to complete expulsion. -/
theorem a_pleasure_can_lessen_a_grief_it_is_not_yet_strong_enough_to_expel
    (pain pleasure : Nat) (effective : 0 < pleasure) (insufficient : pleasure < pain) :
    (0 < pain - pleasure ∧ pain - pleasure < pain) ∧
      (∀ strong, pain ≤ strong → pain - strong = 0) := by
  exact ⟨⟨Nat.sub_pos_of_lt insufficient,Nat.sub_lt (Nat.lt_trans effective insufficient) effective⟩,
    fun _ enough => Nat.sub_eq_zero_of_le enough⟩

/-- The vicious person can enjoy an act when doing it and subsequently
grieve at having done it. The subsequent change of appraisal explains
how a third delight opposed to the wrong can relieve the later grief. -/
theorem later_regret_about_a_pleasure_does_not_cancel_the_relief_it_gave_at_the_time
    {T : Type} (earlier later : T) (enjoyed regrets distressAtAct relief : T → Prop)
    (first : enjoyed earlier ∧ ¬ regrets earlier) (reconsiders : regrets later)
    (contrary : ∀ t, distressAtAct t → regrets t) (repents : ∀ t, regrets t → distressAtAct t)
    (soothes : ∀ t, enjoyed t → relief t)
    (contraryDelight : T → Prop) (amends : contraryDelight later)
    (otherRemedy : ∀ t, contraryDelight t → relief t) :
    (relief earlier ∧ ¬ distressAtAct earlier) ∧ (distressAtAct later ∧ relief later) ∧ earlier ≠ later := by
  have absent : ¬ distressAtAct earlier := fun h => first.2 (contrary earlier h)
  exact ⟨⟨soothes earlier first.1,absent⟩,⟨repents later reconsiders,otherRemedy later amends⟩,
    fun eq => first.2 (eq ▸ reconsiders)⟩

/-- Augustine ceased to look for his friend as often when he left
Thagaste. The move reduces occasions of expectation while leaving the
loss itself and the subject who bears it unchanged. -/
theorem leaving_the_familiar_place_can_reduce_reminders_without_removing_the_loss
    {L : Type} (home away : L) (absent : L → Prop) (cues searching : L → Nat)
    (loss : absent home ∧ absent away) (change : cues away < cues home)
    (habit : ∀ a b, cues a < cues b → searching a < searching b) :
    (absent away ∧ searching away < searching home) ∧
      ¬ (∀ a b, absent a → absent b → searching a = searching b) := by
  have fewer := habit away home change
  exact ⟨⟨loss.2,fewer⟩,fun all => (Nat.ne_of_lt fewer) (all away home loss.2 loss.1)⟩

/-- A finite representation of the two comparisons in the final
reply. If present enjoyment is stronger and lasts longer, its total
over these intervals exceeds the competing movement due to memory.
The multiplication is an illustrative model of those two premises. -/
theorem a_stronger_and_longer_present_delight_can_outlast_a_grief_revived_by_memory
    (felt remembered durationOfJoy durationOfMemory : Nat)
    (stronger : remembered < felt) (timeOfLoss : 0 < durationOfMemory)
    (longer : durationOfMemory < durationOfJoy) :
    remembered * durationOfMemory < felt * durationOfJoy ∧
      remembered * durationOfMemory - felt * durationOfJoy = 0 := by
  have force := Nat.mul_lt_mul_of_pos_right stronger timeOfLoss
  have duration := Nat.mul_le_mul_left felt (Nat.le_of_lt longer)
  have prevails := Nat.lt_of_lt_of_le force duration
  exact ⟨prevails,Nat.sub_eq_zero_of_le (Nat.le_of_lt prevails)⟩

end Aquinas.ReliefAndTheMemoryOfALostFriend
