import Scholasticism.Aquinas.DanielAndTheGroundsPresentedByTwoAdvocates

namespace Aquinas.Prima

/-- ST I. 114.1, arg. 1 Two conflicting ends. -/
theorem opposite_ends_of_salvation_and_ruin_exclude_one_intention_without_excluding_permission_of_the_assault
    (Agent End : Type)
    (god assailant : Agent)
    (salvation ruin : End)
    (seeks : Agent → End → Prop)
    (permits : Agent → Agent → Prop)
    (good : seeks god salvation)
    (malicious : seeks assailant ruin)
    (conflict : ∀ a, seeks a salvation → ¬ seeks a ruin)
    (tolerated : permits god assailant)
    : (permits god assailant ∧ ¬ seeks god ruin) ∧ god ≠ assailant ∧ ¬ (∀ a b e, permits a b → seeks b e → seeks a e) := by
  have n := conflict _ good
  exact ⟨⟨tolerated,n⟩,fun eq => n (eq ▸ malicious),fun rule => n (rule _ _ _ tolerated malicious)⟩

/-- ST I. 114.1, arg. 2 What counts toward the weaker side?. -/
theorem unequal_unaided_strength_cannot_settle_the_fairness_of_a_trial_when_help_counts_toward_the_strength_of_the_defense
    (human foe aid : Nat)
    (weaker : human < foe)
    (sufficient : foe ≤ human + aid)
    : (human < foe ∧ ¬ human + aid < foe) ∧ 0 < aid := by omega

/-- ST I. 114.1, arg. 3 Sufficiency of the flesh and the world. -/
theorem a_sufficient_occasion_for_exercise_without_a_tempter_excludes_necessity_but_leaves_room_for_an_added_assault
    (Case : Type)
    (ordinary aggravated : Case)
    (exercise tempted : Case → Prop)
    (ordinaryCase : exercise ordinary ∧ ¬ tempted ordinary)
    (otherCase : exercise aggravated ∧ tempted aggravated)
    : ¬ (∀ c, exercise c → tempted c) ∧ ¬ (∀ c, exercise c → ¬ tempted c) ∧ ordinary ≠ aggravated := by
  exact ⟨fun rule => ordinaryCase.2 (rule _ ordinaryCase.1),fun rule => rule _ otherCase.1 otherCase.2,fun eq => ordinaryCase.2 (eq ▸ otherCase.2)⟩

/-- ST I. 114.1, s. c. Whose adversaries does Paul include?. -/
theorem the_existence_of_a_spiritual_adversary_refutes_an_exhaustive_bodily_reading_without_excluding_struggles_with_bodily_desires
    (Source : Type)
    (desire spirit : Source)
    (bodily spiritual encountered : Source → Prop)
    (inner : bodily desire ∧ encountered desire)
    (outer : spiritual spirit ∧ encountered spirit)
    (incorporeal : ∀ x, spiritual x → ¬ bodily x)
    : (∃ x, bodily x ∧ encountered x) ∧ (∃ x, spiritual x ∧ encountered x ∧ ¬ bodily x) ∧ ¬ (∀ x, encountered x → bodily x) := by
  have n := incorporeal _ outer.1
  exact ⟨⟨desire,inner⟩,⟨spirit,outer.1,outer.2,n⟩,fun rule => n (rule _ outer.2)⟩

/-- ST I. 114.1, co. Who intends which end?. -/
theorem the_envious_assailant_can_supply_the_harmful_design_of_an_act_that_another_orders_toward_the_good_of_the_assailed
    (Agent Event : Type)
    (devil god : Agent)
    (trial : Event)
    (aimsAtHarm ordersToGood malicious provident : Agent → Event → Prop)
    (hostile : aimsAtHarm devil trial)
    (order : ordersToGood god trial)
    (vice : ∀ a e, aimsAtHarm a e → malicious a e)
    (providence : ∀ a e, ordersToGood a e → provident a e)
    (upright : ¬ malicious god trial)
    : (malicious devil trial ∧ provident god trial) ∧ god ≠ devil ∧ ¬ (∀ a e, provident a e → malicious a e) := by
  have h := malice_in_the_assailant_differs_from_the_order_of_permission Agent Event devil god trial aimsAtHarm ordersToGood malicious provident hostile order vice providence
  exact ⟨h,fun eq => upright (eq ▸ h.1),fun rule => upright (rule _ _ h.2)⟩

/-- ST I. 114.1, ad 1 Micaiah’s vision concerning Ahab. -/
theorem a_spirit_commissioned_to_execute_a_penalty_can_act_out_of_hatred_without_its_hatred_being_the_judges_justice
    (Agent : Type)
    (judge spirit : Agent)
    (just placedJustly hostile : Agent → Prop)
    (commissions : Agent → Agent → Prop)
    (judgeJust : just judge)
    (sentence : commissions judge spirit)
    (order : ∀ a b, just a → commissions a b → placedJustly b)
    (malice : ¬ just spirit)
    (motive : hostile spirit)
    : (placedJustly spirit ∧ hostile spirit ∧ ¬ just spirit) ∧ judge ≠ spirit ∧ ¬ (∀ x, placedJustly x → just x) := by
  have h := a_just_governing_order_can_assign_a_place_to_an_unjust_spirit_without_making_that_spirit_just Agent judge spirit just commissions placedJustly judgeJust sentence order malice
  exact ⟨⟨h.1.1,motive,h.1.2⟩,fun eq => malice (eq ▸ judgeJust),h.2⟩

/-- ST I. 114.1, ad 2 What the servant lacked before his eyes were opened. -/
theorem the_forces_revealed_to_elishas_servant_change_his_comparison_of_sides_without_changing_their_prior_presence
    (seenAlly wholeAlly opposing : Nat)
    (appearance : seenAlly < opposing)
    (assurance : opposing < wholeAlly)
    : (seenAlly < wholeAlly ∧ ¬ wholeAlly ≤ opposing) ∧ seenAlly ≠ wholeAlly := by omega

/-- ST I. 114.1, ad 3 The exercise and the aggressor’s use of it. -/
theorem a_tempter_can_use_the_desire_that_already_supplies_exercise_without_becoming_its_necessary_source
    (Source : Type)
    (flesh world : Source)
    (natural usable madeByTempter : Source → Prop)
    (occasions : natural flesh ∧ natural world)
    (used : usable flesh ∧ usable world)
    (origin : ∀ x, natural x → ¬ madeByTempter x)
    : (usable flesh ∧ ¬ madeByTempter flesh) ∧ (usable world ∧ ¬ madeByTempter world) ∧ ¬ (∀ x, usable x → madeByTempter x) := by
  have f := origin _ occasions.1
  exact ⟨⟨used.1,f⟩,⟨used.2,origin _ occasions.2⟩,fun law => f (law _ used.1)⟩

end Aquinas.Prima
