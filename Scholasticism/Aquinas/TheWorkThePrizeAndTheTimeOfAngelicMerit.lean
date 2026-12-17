import Scholasticism.Aquinas.HeavenLightAndTheSeedOfAngelicGlory
import Scholasticism.Lombard.AngelicGraceAndPowerArguments

namespace Aquinas.Prima

/-- ST I. 62.4, arg. 1 Must there be resistance for merit?. -/
theorem an_unopposed_good_operation_fails_to_merit_only_if_merit_requires_felt_or_resisted_difficulty
    (Kind : Type)
    (work : Kind)
    (good resisted meritorious : Kind → Prop)
    (act : good work ∧ ¬ resisted work)
    (proposed : ∀ a, meritorious a → resisted a)
    : (good work ∧ ¬ meritorious work) ∧ ¬ (∀ a, good a → meritorious a) := by
  have n : ¬ meritorious work := fun m => act.2 (proposed _ m)
  exact ⟨⟨act.1,n⟩,fun f => n (f _ act.1)⟩

/-- ST I. 62.4, arg. 2 Is the conversion wholly natural?. -/
theorem excluding_merit_from_conversion_as_natural_excludes_merit_from_charity_only_if_the_two_acts_are_identified
    (Kind : Type)
    (naturalTurn charityTurn : Kind)
    (byNature merits : Kind → Prop)
    (natural : byNature naturalTurn)
    (exclusion : ∀ a, byNature a → ¬ merits a)
    (identity : charityTurn = naturalTurn)
    : ¬ merits naturalTurn ∧ ¬ merits charityTurn := by
  have n := exclusion _ natural
  exact ⟨n,identity ▸ n⟩

/-- ST I. 62.4, arg. 3 The proposed temporal dilemma. -/
theorem if_merit_is_excluded_both_before_glory_and_ever_afterward_the_temporal_dilemma_rules_it_out_everywhere
    (Kind : Type)
    (beforeGlory afterOrAt merits hasGrace reachesHigher : Kind → Prop)
    (division : ∀ t, beforeGlory t ∨ afterOrAt t)
    (earlier : ∀ t, beforeGlory t → ¬ hasGrace t)
    (necessary : ∀ t, merits t → hasGrace t)
    (later : ∀ t, afterOrAt t → merits t → reachesHigher t)
    (fixedGrade : ∀ t, ¬ reachesHigher t)
    : ¬ (∃ t, merits t) := by
  rintro ⟨t,m⟩
  rcases division t with e | l
  · exact earlier _ e (necessary _ m)
  · exact fixedGrade _ (later _ l m)

/-- ST I. 62.4, s. c. The measure of the wall. -/
theorem a_common_measure_in_the_city_transfers_a_condition_for_attainment_only_if_the_measure_represents_a_common_order_of_reward
    (Person Kind : Type)
    (human angel : Person)
    (measure : Person → Kind)
    (needsMerit : Person → Prop)
    (verse : measure human = measure angel)
    (humanRule : needsMerit human)
    (interpretation : ∀ x y, measure x = measure y → needsMerit x → needsMerit y)
    : needsMerit human ∧ needsMerit angel := by
  exact ⟨humanRule,interpretation _ _ verse humanRule⟩

/-- ST I. 62.4, co. An action can lead to what it cannot produce. -/
theorem a_creatures_action_can_be_ordered_to_an_end_given_by_another_although_its_power_cannot_produce_that_end
    (Kind : Type)
    (treatment love health vision : Kind)
    (leads produces merits : Kind → Kind → Prop)
    (withinPower : Kind → Kind → Prop)
    (cure : produces treatment health)
    (route : leads love vision)
    (alternatives : ∀ a e, leads a e → produces a e ∨ merits a e)
    (proportion : ∀ a e, produces a e → withinPower a e)
    (excess : ¬ withinPower love vision)
    : (produces treatment health ∧ withinPower treatment health) ∧ (merits love vision ∧ ¬ produces love vision) := by
  have n : ¬ produces love vision := fun h => excess (proportion _ _ h)
  exact ⟨⟨cure,proportion _ _ cure⟩,(alternatives _ _ route).resolve_left n,n⟩

/-- ST I. 62.4, co. The first grace and the prize of virtue. -/
theorem an_unmerited_first_gift_and_an_end_received_as_the_prize_of_a_prior_act_cannot_be_identified_under_the_same_account_of_reward
    (Kind : Type)
    (firstGift beatitude : Kind)
    (prize : Kind → Prop)
    (merits : Kind → Kind → Prop)
    (gratuity : ¬ (∃ a, merits a firstGift))
    (consummation : prize beatitude)
    (reward : ∀ e, prize e → (∃ a, merits a e))
    : (∃ a, merits a beatitude) ∧ firstGift ≠ beatitude := by
  have e := reward _ consummation
  exact ⟨e,fun h => gratuity (h ▸ e)⟩

/-- ST I. 62.4, co. The reward and subsequent service. -/
theorem later_ministry_can_be_later_than_an_already_given_reward_without_having_preceded_that_reward_as_its_meritorious_way
    (reward simultaneousAct ministry : Nat)
    (earnsOriginally : Nat → Prop)
    (same : simultaneousAct = reward)
    (afterward : reward < ministry)
    (route : ∀ t, earnsOriginally t → t < reward)
    : ¬ earnsOriginally simultaneousAct ∧ ¬ earnsOriginally ministry := by
  have t := Lombard.a_reward_given_before_later_service_is_not_temporally_earned_by_that_service reward simultaneousAct ministry same afterward
  exact ⟨fun h => t.1 (route _ h),fun h => t.2 (route _ h)⟩

/-- ST I. 62.4, co. Why the Summa rejects a previously entertained solution. -/
theorem the_one_act_proposal_cannot_simultaneously_realize_both_merit_and_fruition_if_their_graced_principles_are_incompatible_at_one_stage
    (Kind : Type)
    (before finalStage : Kind)
    (merits enjoys initialGrace fullGrace : Kind → Prop)
    (earlierAct : merits before)
    (blessed : enjoys finalStage)
    (meritRule : ∀ t, merits t → initialGrace t)
    (enjoyment : ∀ t, enjoys t → fullGrace t)
    (opposed : ∀ t, initialGrace t → ¬ fullGrace t)
    : (¬ enjoys before ∧ before ≠ finalStage) ∧ ¬ (∃ t, merits t ∧ enjoys t) := by
  have p := merit_requires_grace_before_fruition Kind merits enjoys initialGrace fullGrace meritRule enjoyment opposed
  have n := (p _ earlierAct).2
  exact ⟨⟨n,fun e => n (e ▸ blessed)⟩,fun ⟨t,m,j⟩ => (p _ m).2 j⟩

/-- ST I. 62.4, ad 1 Which difficulty is relevant?. -/
theorem an_innocent_angel_can_need_help_for_the_good_work_above_nature_without_having_any_fault_to_be_healed
    (Person : Type)
    (angel : Person)
    (vicious needsHealing attains aided difficultEnd : Person → Prop)
    (innocence : ¬ vicious angel)
    (healing : ∀ x, needsHealing x → vicious x)
    (love : attains angel)
    (cooperation : ∀ x, attains x → aided x)
    (higher : ∀ x, attains x → difficultEnd x)
    : (aided angel ∧ ¬ needsHealing angel) ∧ difficultEnd angel := by
  have h := Lombard.an_innocent_angel_can_need_assistance_without_needing_to_be_restored_from_fault angel vicious needsHealing attains aided innocence healing love cooperation
  exact ⟨h,higher _ love⟩

/-- ST I. 62.4, ad 2 Two acts with a common object. -/
theorem the_angel_can_turn_to_the_same_god_in_natural_love_and_in_charity_while_only_the_graced_conversion_merits_vision
    (Person Kind : Type)
    (god : Person)
    (naturalTurn charityTurn : Kind)
    (object : Kind → Person)
    (byCharity merits : Kind → Prop)
    (objectOfEach : object naturalTurn = god ∧ object charityTurn = god)
    (modes : ¬ byCharity naturalTurn ∧ byCharity charityTurn)
    (criterion : ∀ a, merits a ↔ byCharity a)
    : object naturalTurn = object charityTurn ∧ (¬ merits naturalTurn ∧ merits charityTurn) := by
  exact ⟨objectOfEach.1.trans objectOfEach.2.symm,fun m => modes.1 ((criterion _).mp m),(criterion _).mpr modes.2⟩

/-- ST I. 62.4, ad 3 Resolving the third objection by the principal answer. -/
theorem grace_present_before_fruition_supplies_a_time_of_merit_without_requiring_continued_merit_after_fruition
    (before finalStage : Nat)
    (graced charity merits possesses : Nat → Prop)
    (dates : before < finalStage)
    (early : graced before ∧ charity before)
    (act : ∀ t, graced t → charity t → merits t)
    (endState : possesses finalStage)
    (stable : ∀ t, possesses t → ¬ merits t)
    : (merits before ∧ ¬ merits finalStage) ∧ ¬ (∀ t, t < finalStage → ¬ graced t) := by
  exact ⟨⟨act _ early.1 early.2,stable _ endState⟩,fun f => f _ dates early.1⟩

end Aquinas.Prima
