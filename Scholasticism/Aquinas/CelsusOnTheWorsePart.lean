import Scholasticism.Aquinas.MoralSorrowValue
import Scholasticism.Aquinas.FaultPenaltyAndTheGoodThatEachOpposes

namespace Aquinas.CelsusOnTheWorsePart

/-- The two horns have different worse alternatives. Failing to judge
or reject a real evil is one. Complete estrangement from the true good
which the sufferer takes for evil is the other. -/
theorem either_error_of_appraisal_or_a_further_loss_of_good_prevents_sorrow_from_being_worst
    {T : Type} (state : T) (real apparent lacksJudgment lacksRefusal alienated : T → Prop)
    (worse : T → T → Prop) (division : real state ∨ apparent state)
    (trueCase : ∀ t, real t → ∃ u, (lacksJudgment u ∨ lacksRefusal u) ∧ worse u t)
    (mistakenCase : ∀ t, apparent t → ∃ u, alienated u ∧ worse u t) :
    (∃ u, (lacksJudgment u ∨ lacksRefusal u ∨ alienated u) ∧ worse u state) ∧
      ¬ (∀ u, ¬ worse u state) := by
  have onReal : ∀ t, real t → ∃ u, worse u t := fun t ht =>
    let ⟨u,_,w⟩ := trueCase t ht; ⟨u,w⟩
  have onApparent : ∀ t, apparent t → ∃ u, worse u t := fun t ht =>
    let ⟨u,_,w⟩ := mistakenCase t ht; ⟨u,w⟩
  refine ⟨?_,MoralSorrowValue.sorrow_is_not_the_worst_evil real apparent worse state division onReal onApparent⟩
  rcases division with actual | mistaken
  · obtain ⟨u,c,w⟩ := trueCase state actual
    exact ⟨u,c.elim Or.inl (fun h => Or.inr (Or.inl h)),w⟩
  · obtain ⟨u,c,w⟩ := mistakenCase state mistaken
    exact ⟨u,Or.inr (Or.inr c),w⟩

/-- The useful countercomparison in I.48.6 accepts a penalty to avoid
a fault. Its weight depends on the explicit premise about the ordering
of the losses. -/
theorem a_fault_avoided_even_at_the_cost_of_pain_supplies_a_worse_alternative
    {T : Type} (fault pain : T) (accepted : T → T → Prop) (gravity : T → Nat)
    (cost : accepted pain fault) (priority : ∀ a b, accepted a b → gravity a < gravity b) :
    gravity pain < gravity fault ∧ ¬ (∀ t, gravity t ≤ gravity pain) := by
  have ranked := Prima.a_penalty_chosen_as_a_lesser_loss_to_avert_fault_places_the_avoided_fault_higher_in_the_comparison
    T fault pain accepted gravity cost priority
  exact ⟨ranked.1,fun all => Nat.not_le_of_gt ranked.1 (all fault)⟩

/-- In this example perfect delight is maximal while the sorrow opposed
to it falls above the bottom of the scale. A morally ordered refusal can
remain in sorrow and be removed in a worse state. -/
theorem a_highest_fruition_and_its_contrary_need_not_be_opposite_extremes_of_one_ranking :
    ∃ (value : Fin 3 → Nat) (delight sorrow fault : Fin 3) (opposes : Fin 3 → Fin 3 → Prop),
      (∀ t, value t ≤ value delight) ∧ opposes delight sorrow ∧ value fault < value sorrow := by
  exact ⟨Fin.val,2,1,0,fun a b => a = 2 ∧ b = 1,by decide⟩

/-- An unfulfilled desire and an evil will are distinct failures.
A person who refuses an actual evil can retain rectitude precisely in
the refusal that makes the event unwelcome. -/
theorem a_will_opposed_to_an_actual_evil_can_preserve_a_good_in_its_very_dissent
    {T : Type} (sufferer : T) (opposesEvil grieves ordered fulfilled : T → Prop)
    (refusal : opposesEvil sufferer) (distress : grieves sufferer)
    (good : ∀ t, opposesEvil t → ordered t) (lack : ∀ t, grieves t → ¬ fulfilled t) :
    (ordered sufferer ∧ ¬ fulfilled sufferer) ∧ ¬ (∀ t, ¬ fulfilled t → ¬ ordered t) := by
  have intact := good sufferer refusal
  have missing := lack sufferer distress
  exact ⟨⟨intact,missing⟩,fun all => all sufferer missing intact⟩

/-- Local maxima of harm in two parts leave the order between the
parts' worst injuries undetermined. Aquinas supplies that comparison
by ranking harm to the higher good above harm to the lower. -/
theorem the_worst_injury_of_the_lesser_part_does_not_have_to_be_the_persons_worst_injury :
    (∃ bodily intellectual : Bool → Nat,
      (∀ x, bodily x ≤ bodily true) ∧ (∀ x, intellectual x ≤ intellectual true) ∧
        bodily true < intellectual true) ∧
    (∃ bodily intellectual : Bool → Nat,
      (∀ x, bodily x ≤ bodily true) ∧ (∀ x, intellectual x ≤ intellectual true) ∧
        intellectual true < bodily true) := by
  constructor
  · exact ⟨fun b => if b then 1 else 0,fun b => if b then 2 else 0,by decide⟩
  · exact ⟨fun b => if b then 2 else 0,fun b => if b then 1 else 0,by decide⟩

end Aquinas.CelsusOnTheWorsePart
