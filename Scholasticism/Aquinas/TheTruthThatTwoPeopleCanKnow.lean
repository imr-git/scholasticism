import Scholasticism.Aquinas.MoralLoveEffects

namespace Aquinas.TheTruthThatTwoPeopleCanKnow

/-- I-II.28.4 arg. 1, ad 1. A movement of opposition has an object.
From contention on behalf of a loved good one cannot infer contention
against that good. The persons can acquire different roles in the dispute. -/
theorem contention_with_a_rival_over_a_good_is_compatible_with_love_for_its_beneficiary
    {P : Type} (lover beneficiary rival : P) (loves contends : P → P → Prop)
    (affection : loves lover beneficiary) (conflict : contends lover rival)
    (target : ∀ p, contends lover p → p = rival) (separate : beneficiary ≠ rival) :
    loves lover beneficiary ∧ contends lover rival ∧ ¬ contends lover beneficiary ∧
    ¬ (∀ p, contends lover p → ¬ loves lover beneficiary) := by
  exact ⟨affection, conflict, fun h => separate (target beneficiary h),
    fun rule => rule rival conflict affection⟩

/-- I-II.28.4 arg. 2, co., ad 2. Both know an entire truth at both
stages. When a rival catches up, the exclusive superiority of the first
is lost. This makes the change of the good at stake explicit. -/
theorem the_rivals_catching_up_can_end_preeminence_while_both_keep_the_truth_they_know :
    ∃ knows : Bool → Bool → Prop, ∃ level : Bool → Bool → Nat,
      (∀ person time, knows person time) ∧
      level true false < level false false ∧ ¬ level true true < level false true ∧
      level false false = level false true ∧ level true false < level true true := by
  refine ⟨fun _ _ => True, fun person time => if person && !time then 0 else 1,
    fun _ _ => trivial, ?_⟩
  decide

/-- I-II.28.4 co. The gloss on John's temple saying distinguishes the
scope of zeal from the correction an agent has the power to effect.
At an uncorrectable wrong the concern can still take the form of sorrow. -/
theorem zeal_for_the_same_good_can_include_correction_in_one_case_and_grief_in_another
    {P G E : Type} (lover friend : P) (g : G) (first second : E)
    (ardent : P → G → P → Prop) (intended : P → G → Prop) (harms : E → G → Prop)
    (opposes can corrects bears grieves : P → E → Prop)
    (love : ardent lover g friend) (bad₁ : harms first g) (bad₂ : harms second g)
    (aim : ∀ x a y, ardent x a y → intended x a)
    (resist : ∀ x a e, intended x a → harms e a → opposes x e)
    (able : can lover first) (unable : ¬ can lover second)
    (action : ∀ x e, opposes x e → can x e → corrects x e)
    (sorrow : ∀ x e, opposes x e → ¬ can x e → bears x e ∧ grieves x e)
    (effect : ∀ x e, corrects x e → can x e) :
    corrects lover first ∧ ((bears lover second ∧ grieves lover second) ∧ ¬ corrects lover second) ∧ first ≠ second := by
  obtain ⟨_, _, opp₁⟩ := Aquinas.MoralLoveEffects.zeal_for_a_friend_resists_what_harms_them
    ardent intended harms opposes lover friend g first love bad₁ aim resist
  obtain ⟨_, _, opp₂⟩ := Aquinas.MoralLoveEffects.zeal_for_a_friend_resists_what_harms_them
    ardent intended harms opposes lover friend g second love bad₂ aim resist
  exact ⟨action lover first opp₁ able,
    ⟨sorrow lover second opp₂ unable, fun h => unable (effect lover second h)⟩,
    fun same => unable (same ▸ able)⟩

/-- I-II.28.4 arg. 3, ad 3. An obstacle can be hated because the good
it obstructs is loved. Changing the good at stake can remove that reason
for opposition even while the obstacle itself remains the same. -/
theorem hatred_of_an_impediment_has_its_explanation_in_the_good_to_which_it_is_opposed
    {G E : Type} (g h : G) (obstacle : E) (loved : G → Prop) (impedes : E → G → Prop)
    (opposedFor : E → G → Prop) (first : loved g) (second : loved h)
    (blocks : impedes obstacle g) (harmless : ¬ impedes obstacle h)
    (reason : ∀ e a, opposedFor e a ↔ loved a ∧ impedes e a) :
    (opposedFor obstacle g ∧ ¬ opposedFor obstacle h) ∧ g ≠ h ∧ loved h := by
  exact ⟨⟨(reason obstacle g).mpr ⟨first, blocks⟩, fun x => harmless ((reason obstacle h).mp x).2⟩,
    fun same => harmless (same ▸ blocks), second⟩

/-- I-II.28.4 s.c. In Dionysius the divine zeal can prompt a second
lover of the very same good. Possessive exclusion would make the two
affirmations inconsistent. -/
theorem divine_zeal_that_stirs_another_to_love_admits_a_second_lover_of_the_same_good
    {P G : Type} (god creature : P) (good : G) (loves : P → G → Prop)
    (draws : P → P → G → Prop) (first : loves god good) (other : creature ≠ god)
    (call : draws god creature good) (response : ∀ a b g, draws a b g → loves b g) :
    (loves god good ∧ loves creature good) ∧ ¬ (∀ p, loves p good → p = god) := by
  have second := response god creature good call
  exact ⟨⟨first, second⟩, fun exclusive => other (exclusive creature second)⟩

end Aquinas.TheTruthThatTwoPeopleCanKnow
