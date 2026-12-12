import Scholasticism.Aquinas.TheWorkThePrizeAndTheTimeOfAngelicMerit
import Scholasticism.Aquinas.SupplementSeparatedSouls

namespace Aquinas.Prima

/-- ST I. 62.5, arg. 1 An argument from the harder human case. -/
theorem delaying_the_harder_human_case_entails_delaying_the_easier_angelic_case_only_if_greater_difficulty_cannot_lengthen_the_way
    (Person : Type)
    (human angel : Person)
    (burden : Person → Nat)
    (firstActReward : Person → Prop)
    (harder : burden angel < burden human)
    (way : ¬ firstActReward human)
    (comparison : ∀ x y, burden x < burden y → firstActReward x → firstActReward y)
    : ¬ firstActReward angel ∧ ¬ firstActReward human := by
  exact ⟨fun a => way (comparison _ _ harder a),way⟩

/-- ST I. 62.5, arg. 2 Does immediately after mean at the same instant?. -/
theorem the_conclusion_of_glory_in_the_first_instant_requires_identifying_immediate_succession_with_the_very_date_of_the_first_act
    (creation merit reward : Nat)
    (withoutIntervening : Nat → Nat → Prop)
    (start : merit = creation)
    (immediate : withoutIntervening merit reward)
    (identification : ∀ t s, withoutIntervening t s → t = s)
    : reward = creation := by
  exact (identification _ _ immediate).symm.trans start

/-- ST I. 62.5, arg. 3 A difference in perfection and a count of acts. -/
theorem a_great_difference_of_states_requires_several_meritorious_acts_only_when_the_number_of_acts_must_track_the_difference
    (distance acts : Nat)
    (large : 1 < distance)
    (bridge : distance ≤ acts)
    : 1 < acts ∧ acts ≠ 1 := by
  have h := Nat.lt_of_lt_of_le large bridge
  exact ⟨h,Nat.ne_of_gt h⟩

/-- ST I. 62.5, s. c. The equality promised in Luke. -/
theorem the_parity_with_a_separated_soul_requires_both_merit_and_the_absence_of_a_further_impediment
    (Person : Type)
    (soul angel : Person)
    (deserves owesPurification immediatelyReceives eventuallyReceives : Person → Prop)
    (merits : deserves soul ∧ deserves angel)
    (debt : owesPurification soul)
    (clear : ¬ owesPurification angel)
    (endRule : ∀ x, deserves x → eventuallyReceives x)
    (obstacle : ∀ x, owesPurification x → ¬ immediatelyReceives x)
    (ready : ∀ x, deserves x → ¬ owesPurification x → immediatelyReceives x)
    : (eventuallyReceives soul ∧ ¬ immediatelyReceives soul) ∧ immediatelyReceives angel ∧ ¬ (∀ x, deserves x → immediatelyReceives x) := by
  have s := Aquinas.Supplement.an_outstanding_impediment_qualifies_immediate_reception Person soul deserves owesPurification immediatelyReceives eventuallyReceives merits.1 debt endRule obstacle
  exact ⟨s,ready _ merits.2 clear,fun f => s.2 (f _ merits.1)⟩

/-- ST I. 62.5, co. The merit of an act and the time of its reward. -/
theorem a_single_act_of_charity_can_merit_for_a_human_and_an_angel_even_if_the_human_does_not_immediately_receive_the_end
    (Person Kind : Type)
    (angel human : Person)
    (firstAct : Kind)
    (charity merits rewardedAfter : Person → Kind → Prop)
    (acts : charity angel firstAct ∧ charity human firstAct)
    (meritorious : ∀ x t, charity x t → merits x t)
    (angelicMode : ∀ t, merits angel t → rewardedAfter angel t)
    (continuing : ¬ rewardedAfter human firstAct)
    : (merits angel firstAct ∧ rewardedAfter angel firstAct) ∧ (merits human firstAct ∧ ¬ rewardedAfter human firstAct) := by
  have a := one_act_of_charity_and_immediate_fruition Person Kind angel firstAct charity merits rewardedAfter acts.1 meritorious angelicMode
  exact ⟨a,meritorious _ _ acts.2,continuing⟩

/-- ST I. 62.5, ad 1 The longer human way. -/
theorem a_longer_way_for_the_human_recipient_can_follow_the_recipients_mode_without_requiring_more_than_one_act_for_merit
    (Person : Type)
    (human angel : Person)
    (requiredForMerit wayLength : Person → Nat)
    (oneAct : requiredForMerit human = 1 ∧ requiredForMerit angel = 1)
    (duration : wayLength angel < wayLength human)
    : requiredForMerit human = requiredForMerit angel ∧ wayLength human ≠ wayLength angel ∧ ¬ (∀ x y, requiredForMerit x = requiredForMerit y → wayLength x = wayLength y) := by
  have e := oneAct.1.trans oneAct.2.symm
  have d := Nat.ne_of_gt duration
  exact ⟨e,d,fun f => d (f _ _ e)⟩

/-- ST I. 62.5, ad 2 Instants measured by the succession of acts. -/
theorem successive_angelic_acts_can_occupy_distinct_instants_without_any_intermediate_act_between_them
    (Kind : Type)
    (act fruition : Kind)
    (position : Kind → Nat)
    (merits enjoys initialGrace fullGrace : Kind → Prop)
    (earned : merits act)
    (endState : enjoys fruition)
    (meritRule : ∀ t, merits t → initialGrace t)
    (joyRule : ∀ t, enjoys t → fullGrace t)
    (exclusive : ∀ t, initialGrace t → ¬ fullGrace t)
    (successive : position fruition = position act + 1)
    : (act ≠ fruition ∧ position act < position fruition) ∧ ¬ (∃ other, position act < position other ∧ position other < position fruition) := by
  have earlier := the_one_act_proposal_cannot_simultaneously_realize_both_merit_and_fruition_if_their_graced_principles_are_incompatible_at_one_stage Kind act fruition merits enjoys initialGrace fullGrace earned endState meritRule joyRule exclusive
  refine ⟨⟨earlier.1.2,?_⟩,?_⟩
  · omega
  · rintro ⟨t,h,k⟩
    omega

/-- ST I. 62.5, ad 3 One medium in the order to an end. -/
theorem a_single_intermediate_act_can_suffice_for_ordination_to_glory_without_another_intermediate_merit
    (Kind : Type)
    (charity glory : Kind)
    (ordersTo immediatelyBefore : Kind → Kind → Prop)
    (between : Kind → Kind → Kind → Prop)
    (orientation : ordersTo charity glory)
    (immediate : immediatelyBefore charity glory)
    (successor : ∀ a e, immediatelyBefore a e → ¬ (∃ m, between a m e))
    : (∃ a, ordersTo a glory) ∧ ¬ (∃ m, between charity m glory) := by
  exact ⟨⟨charity,orientation⟩,successor _ _ immediate⟩

end Aquinas.Prima
