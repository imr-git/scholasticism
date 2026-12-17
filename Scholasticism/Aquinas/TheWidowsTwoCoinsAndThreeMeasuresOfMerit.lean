import Scholasticism.Aquinas.BrightnessInTheHomilyAndTheHabitsWhoseOccasionsWereAbsent

namespace Aquinas.Prima

/-- ST I. 95.4, arg. 1 The scope of need. -/
theorem needing_grace_for_more_purposes_does_not_entail_a_higher_degree_of_grace_for_the_end_common_to_both_states
    (State Purpose : Type)
    (original fallen : State)
    (endOfLife healing : Purpose)
    (needs : State → Purpose → Prop)
    (gift : State → Nat)
    (shared : needs original endOfLife ∧ needs fallen endOfLife)
    (added : needs fallen healing ∧ ¬ needs original healing)
    (comparison : gift fallen ≤ gift original)
    : (∃ p, needs fallen p ∧ ¬ needs original p) ∧ endOfLife ≠ healing ∧ ¬ (gift original < gift fallen) := by
  exact ⟨⟨healing,added⟩,fun e => added.2 (e ▸ shared.1),Nat.not_lt_of_ge comparison⟩

/-- ST I. 95.4, arg. 2 The law of the contest. -/
theorem a_crown_awarded_to_one_who_strives_lawfully_does_not_order_all_rewards_by_increasing_difficulty
    (Act : Type)
    (easier harder : Act)
    (lawful crowned : Act → Prop)
    (difficulty charity : Act → Nat)
    (rule : ∀ x, crowned x → lawful x)
    (pair : crowned easier ∧ crowned harder)
    (struggle : difficulty easier < difficulty harder)
    (love : charity easier = charity harder)
    : (lawful easier ∧ lawful harder) ∧ ¬ (∀ x y, difficulty x < difficulty y → charity x < charity y) := by
  exact ⟨⟨rule _ pair.1,rule _ pair.2⟩,fun h => (Nat.ne_of_lt (h _ _ struggle)) love⟩

/-- ST I. 95.4, arg. 3 The inferred advance. -/
theorem lombards_denial_of_merit_for_mere_original_resistance_turns_on_the_middle_step_from_resistance_to_merit
    (Stage : Type)
    (first : Stage)
    (stands advances further merits resists : Stage → Prop)
    (original : stands first)
    (alone : ¬ further first)
    (needed : ∀ s, advances s → further s)
    (merit : ∀ s, merits s → advances s)
    (resistance : ∀ s, stands s → resists s)
    : (resists first ∧ ¬ merits first) ∧ ¬ (∀ s, resists s → merits s) := by
  have h := Lombard.the_objection_from_resistance_to_meritorious_progress_fails_at_the_claim_that_every_resistance_is_a_merit first stands advances further merits resists original alone needed merit resistance
  exact ⟨⟨h.2.1,fun m => h.2.2.1 (merit _ m)⟩,h.2.2.2⟩

/-- ST I. 95.4, s. c. In what sense a state is better. -/
theorem the_principal_comparison_rules_out_an_unqualified_superiority_of_the_fallen_state_without_settling_every_subordinate_measure
    (State : Type)
    (original fallen : State)
    (better principal relativeMerit : State → State → Prop)
    (premise : ¬ better fallen original)
    (consequence : ∀ x y, principal x y → better x y)
    (subordinate : relativeMerit fallen original)
    : (¬ principal fallen original ∧ relativeMerit fallen original) ∧ ¬ (∀ x y, relativeMerit x y → better x y) := by
  exact ⟨⟨fun h => premise (consequence _ _ h),subordinate⟩,fun h => premise (h _ _ subordinate)⟩

/-- ST I. 95.4, co. Two coins and the fraction of one’s resources. -/
theorem the_widows_smaller_gift_can_take_a_larger_share_of_what_she_has_than_a_greater_gift_takes_from_surplus
    (widowGift widowMeans richGift richMeans : Nat)
    (twoCoins : widowGift = 2)
    (livelihood : widowMeans = widowGift)
    (larger : widowGift < richGift)
    (surplus : richGift < richMeans)
    : (widowGift < richGift ∧ richGift * widowMeans < widowGift * richMeans) ∧ ¬ (widowGift * richMeans ≤ richGift * widowMeans) := by
  rw [livelihood,twoCoins] at *
  omega

/-- ST I. 95.4, co. The hierarchy among the measures. -/
theorem the_root_in_charity_the_size_of_the_act_and_its_relative_difficulty_can_yield_different_rankings_of_the_same_two_states
    (State : Type)
    (original fallen : State)
    (moreGrace harder rootRank relativeRank : State → State → Prop)
    (work : State → Nat)
    (grace : moreGrace original fallen)
    (difficulty : harder fallen original)
    (root : ∀ x y, moreGrace x y → rootRank x y)
    (proportion : ∀ x y, harder x y → relativeRank x y)
    (actualWork : work fallen < work original)
    : (rootRank original fallen ∧ work fallen < work original) ∧ relativeRank fallen original ∧ original ≠ fallen := by
  have h := merit_can_be_compared_by_grace_and_by_relative_difficulty State original fallen moreGrace harder rootRank relativeRank grace difficulty root proportion
  exact ⟨⟨h.1,actualWork⟩,h.2,fun e => (Nat.ne_of_lt actualWork) (congrArg work e.symm)⟩

/-- ST I. 95.4, ad 1 A wider range of purposes. -/
theorem remission_and_support_after_the_fall_extend_the_number_of_needs_without_displacing_eternal_life_as_the_principal_need
    (Purpose : Type)
    (life pardon support : Purpose)
    (before after : Purpose → Prop)
    (lifeNeed : before life ∧ after life)
    (remission : after pardon ∧ ¬ before pardon)
    (remedy : after support ∧ ¬ before support)
    (inclusion : ∀ p, before p → after p)
    : (∀ p, before p → after p) ∧ ¬ (∀ p, after p → before p) ∧ (life ≠ pardon ∧ life ≠ support) := by
  exact ⟨inclusion,fun h => remission.2 (h _ remission.1),⟨fun e => remission.2 (e ▸ lifeNeed.1),fun e => remedy.2 (e ▸ lifeNeed.1)⟩⟩

/-- ST I. 95.4, ad 2 What a struggle can be evidence of. -/
theorem equal_promptitude_in_an_easy_and_a_difficult_action_can_coexist_with_unequal_actual_cost
    (Agent : Type)
    (readyAgent striver : Agent)
    (willingIfHard actualDifficulty : Agent → Nat)
    (bearsPenalty : Agent → Prop)
    (readiness : willingIfHard readyAgent = willingIfHard striver)
    (cost : actualDifficulty readyAgent < actualDifficulty striver)
    (penal : bearsPenalty striver)
    : (willingIfHard readyAgent = willingIfHard striver ∧ bearsPenalty striver) ∧ ¬ (∀ x y, actualDifficulty x < actualDifficulty y → willingIfHard x < willingIfHard y) := by
  exact ⟨⟨readiness,penal⟩,fun h => (Nat.ne_of_lt (h _ _ cost)) readiness⟩

/-- ST I. 95.4, ad 3 The lack of an inward incentive. -/
theorem greater_ease_of_resisting_a_temptation_without_grace_does_not_decide_whether_resistance_informed_by_grace_merits
    (Case : Type)
    (early later christ : Case)
    (lacksIncentive resists graced merits : Case → Prop)
    (history : (lacksIncentive early ∧ resists early ∧ ¬ graced early) ∧ (¬ lacksIncentive later ∧ resists later))
    (christCase : lacksIncentive christ ∧ resists christ ∧ merits christ)
    (ground : ∀ x, merits x → graced x)
    : (resists early ∧ ¬ merits early) ∧ (graced christ ∧ merits christ) ∧ ¬ (∀ c, lacksIncentive c → resists c → ¬ merits c) := by
  have n := fun m => history.1.2.2 (ground _ m)
  exact ⟨⟨history.1.2.1,n⟩,⟨ground _ christCase.2.2,christCase.2.2⟩,fun h => h _ christCase.1 christCase.2.1 christCase.2.2⟩

/-- ST I. 95.4, ad 3 Lombard’s comparison and its Augustinian source. -/
theorem the_mere_avoidance_of_a_fall_and_the_positive_will_to_persevere_remain_distinct_grounds_in_the_comparison_with_the_angels
    (Case Ground : Type)
    (angel later : Case)
    (avoidance perseverance : Ground)
    (resists inclined escapes chosen : Case → Prop)
    (credited : Case → Ground → Prop)
    (innocent : ¬ inclined angel)
    (firm : resists angel)
    (occasion : ∀ x, credited x avoidance → inclined x)
    (safe : ∀ x, resists x → escapes x)
    (choice : chosen angel)
    (positive : ∀ x, chosen x → credited x perseverance)
    (laterCase : resists later ∧ credited later avoidance)
    : (escapes angel ∧ credited angel perseverance ∧ ¬ credited angel avoidance) ∧ avoidance ≠ perseverance ∧ ¬ (∀ x, resists x → credited x avoidance) := by
  have h := Lombard.the_original_resistance_compared_with_the_angels_has_distinct_rewards_under_perseverance_and_under_the_mere_absence_of_a_fall angel later avoidance perseverance resists inclined escapes chosen credited innocent firm occasion safe choice positive laterCase
  exact ⟨⟨h.1.1,h.1.2.2,h.1.2.1⟩,h.2.1,h.2.2.2⟩

end Aquinas.Prima
