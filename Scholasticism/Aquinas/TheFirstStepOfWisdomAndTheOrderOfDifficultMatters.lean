import Scholasticism.Aquinas.MoralGifts

namespace Aquinas.TheFirstStepOfWisdomAndTheOrderOfDifficultMatters

/-- I-II.68.7 arg. 1 and ad 1. The necessity of withdrawal from evil before a good work establishes an order of acquisition. One can be first in that order and lower in achieved perfection. -/
theorem being_required_as_a_first_step_does_not_make_fear_the_greatest_perfection :
    ∃ (stage dignity : Bool → Nat),
      stage false < stage true ∧ dignity false < dignity true ∧
      ¬ (∀ a b, stage a < stage b → dignity b ≤ dignity a) := by
  let rank : Bool → Nat := fun done => if done then 1 else 0
  have before : rank false < rank true := by exact Nat.zero_lt_succ 0
  exact ⟨rank, rank, before, before, fun all => Nat.not_le_of_lt before (all _ _ before)⟩

/-- I-II.68.7 arg. 2 and ad 2. The scriptural quantifier ranges over things piety profits. A comparison with bodily training does not give a comparison with wisdom or every other gift. -/
theorem pietys_use_in_every_matter_and_its_superiority_to_exercise_do_not_rank_it_above_every_gift :
    ∃ (useful : Nat → Bool → Prop) (dignity : Nat → Nat),
      (∀ setting, useful 1 setting) ∧ (useful 0 true ∧ ¬ useful 0 false) ∧
      dignity 0 < dignity 1 ∧ ¬ (∀ g, dignity g ≤ dignity 1) := by
  refine ⟨fun g s => g = 1 ∨ s = true, id, fun _ => Or.inl rfl,
    ⟨Or.inr rfl, ?_⟩, by decide, ?_⟩
  · decide
  · intro rank
    exact (by decide : ¬ (2 : Nat) ≤ 1) (rank 2)

/-- I-II.68.7 s.c. Augustine reads Isaiah's sequence from wisdom to fear and the beatitudes in the other direction. Reversing a sequence preserves its members and reverses its endpoints. -/
theorem a_prophetic_descent_and_an_evangelical_ascent_preserve_the_same_seven_stages :
    let descent : List MoralGifts.Gift := [.wisdom,.understanding,.counsel,.fortitude,.knowledge,.piety,.fear]
    let ascent : List MoralGifts.Gift := [.fear,.piety,.knowledge,.fortitude,.counsel,.understanding,.wisdom]
    descent.reverse = ascent ∧ ∀ g, g ∈ descent ↔ g ∈ ascent := by
  dsimp
  constructor
  · rfl
  · intro g
    cases g <;> decide

/-- I-II.68.7 co. Piety's office has precedence over fortitude while difficult matter reverses them. Identifying the two criteria would contradict the second ordering. -/
theorem ranking_the_office_and_ranking_the_obstacle_do_not_induce_one_order_on_the_gifts
    {G : Type} (office difficult : G → G → Prop) (piety fortitude : G)
    (rank : office piety fortitude) (reversal : difficult fortitude piety)
    (asymmetric : ∀ a b, difficult a b → ¬ difficult b a) :
    ¬ (∀ a b, office a b ↔ difficult a b) ∧ (office piety fortitude ∧ ¬ difficult piety fortitude) := by
  have conflict := MoralGifts.ranking_by_difficulty_can_reverse_ranking_by_office
    office difficult piety fortitude rank reversal asymmetric
  exact ⟨fun same => conflict (fun a b h => (same a b).mp h), rank, asymmetric _ _ reversal⟩

/-- I-II.68.7 arg. 3 and ad 3. The superiority of judgment as an act is compatible with counsel's priority by difficulty of matter. A common uncomplicated case distinguishes their domains. -/
theorem deliberation_confined_to_arduous_cases_and_judgment_in_all_cases_have_different_ranges
    {M : Type} (arduous counsel judges : M → Prop) (ordinary difficult : M)
    (easy : ¬ arduous ordinary) (needs : ∀ x, counsel x → arduous x)
    (universal : ∀ x, judges x) (deliberates : counsel difficult) :
    (judges ordinary ∧ ¬ counsel ordinary) ∧ (judges difficult ∧ counsel difficult) ∧
      ¬ (∀ x, judges x → counsel x) := by
  have separate : ¬ counsel ordinary := fun h => easy (needs _ h)
  exact ⟨⟨universal _, separate⟩, ⟨universal _, deliberates⟩, fun rule => separate (rule _ (universal _))⟩

/-- I-II.68.7 arg. 4 and ad 4. Counsel and fortitude have different functions within a hard case. The same distribution between direction and execution is possible in a common case for knowledge and piety. -/
theorem the_director_of_an_arduous_act_can_be_grouped_with_its_executor
    {G C : Type} (directs executes : G → C → Prop) (hard : C → Prop)
    (counsel fortitude knowledge piety : G) (danger ordinary : C)
    (guide : directs counsel danger ∧ directs knowledge ordinary)
    (act : executes fortitude danger ∧ executes piety ordinary)
    (casesDiffer : hard danger ∧ ¬ hard ordinary) :
    (∃ c, hard c ∧ directs counsel c ∧ executes fortitude c) ∧
      (∃ c, ¬ hard c ∧ directs knowledge c ∧ executes piety c) ∧ danger ≠ ordinary :=
  ⟨⟨danger, casesDiffer.1, guide.1, act.1⟩, ⟨ordinary, casesDiffer.2, guide.2, act.2⟩,
    fun same => casesDiffer.2 (same ▸ casesDiffer.1)⟩

/-- I-II.68.7 co., ad 3 and ad 4. The apparatus attributes a different pair concerning common matters to the codices. With common matter defined as excluding arduousness, an actual common case for counsel conflicts with the final replies. -/
theorem placing_counsel_in_ordinary_matters_would_change_the_premises_of_the_printed_comparison
    {C : Type} (common hard counsel : C → Prop)
    (disjoint : ∀ x, common x → ¬ hard x) (onlyHard : ∀ x, counsel x → hard x) :
    ¬ ∃ x, common x ∧ counsel x := by
  intro witness
  obtain ⟨x, ordinary, deliberates⟩ := witness
  exact disjoint x ordinary (onlyHard x deliberates)

end Aquinas.TheFirstStepOfWisdomAndTheOrderOfDifficultMatters
