import Scholasticism.Aquinas.MoralVoluntary
import Scholasticism.Lombard.GraceVirtueAndExerciseArguments
import Scholasticism.Aquinas.TheIntellectualLightTheReceivedLikenessAndTheActOfKnowing

namespace Aquinas.Prima

/-- ST I. 105.4, arg. 1 The objection from coercion. -/
theorem external_origin_would_exclude_a_voluntary_act_if_every_external_source_were_coercive
    (Act : Type)
    (chosen : Act)
    (voluntary externalSource coerced : Act → Prop)
    (will : voluntary chosen)
    (opposition : ∀ a, voluntary a → ¬ coerced a)
    (transfer : ∀ a, externalSource a → coerced a)
    : ¬ externalSource chosen := by
  exact fun e => opposition _ will (transfer _ e)

/-- ST I. 105.4, arg. 2 The alleged contradiction. -/
theorem an_act_from_an_internal_principle_conflicts_with_an_external_origin_only_when_both_are_predicated_of_the_same_explanatory_role
    (Act Principle : Type)
    (deed : Act)
    (inclination : Principle)
    (fromWithin : Act → Principle → Prop)
    (received : Principle → Prop)
    (movement : fromWithin deed inclination)
    (gift : received inclination)
    : (∃ p, fromWithin deed p ∧ received p) ∧ ¬ (∀ a p, fromWithin a p → ¬ received p) := by
  exact ⟨⟨inclination,movement,gift⟩,fun all => all _ _ movement gift⟩

/-- ST I. 105.4, arg. 3 The agent and the instrument. -/
theorem the_imputability_of_an_act_to_an_agent_who_chooses_it_does_not_pass_to_an_instrument_which_has_no_choice
    (Being : Type)
    (person tool : Being)
    (acted chooses responsible : Being → Prop)
    (act : acted person ∧ chooses person)
    (instrument : acted tool ∧ ¬ chooses tool)
    (requirement : ∀ p, responsible p → chooses p)
    (assessment : ∀ p, acted p → chooses p → responsible p)
    : (responsible person ∧ ¬ responsible tool) ∧ person ≠ tool := by
  exact ⟨⟨assessment _ act.1 act.2,fun r => instrument.2 (requirement _ r)⟩,fun e => instrument.2 (e ▸ act.2)⟩

/-- ST I. 105.4, s. c. Paul’s command and its stated ground. -/
theorem the_command_to_work_and_the_divine_work_in_willing_and_accomplishing_in_philippians_can_concern_the_same_people
    (Person : Type)
    (believer : Person)
    (addressed divineWilling divineDoing : Person → Prop)
    (command : addressed believer)
    (aid : divineWilling believer ∧ divineDoing believer)
    : (addressed believer ∧ divineWilling believer ∧ divineDoing believer) ∧ ¬ (∀ p, addressed p → ¬ divineWilling p) := by
  exact ⟨⟨command,aid⟩,fun all => all _ command aid.1⟩

/-- ST I. 105.4, co. An attractive good and a sufficient good. -/
theorem a_particular_good_can_attract_the_will_without_filling_the_whole_range_of_its_appetite
    (Object Need : Type)
    (created divine : Object)
    (unmet : Need)
    (attractive : Object → Prop)
    (fills : Object → Need → Prop)
    (appeal : attractive created)
    (limit : ¬ fills created unmet)
    (universal : ∀ n, fills divine n)
    : (attractive created ∧ ¬ (∀ n, fills created n)) ∧ created ≠ divine := by
  exact ⟨⟨appeal,fun all => limit (all _)⟩,fun e => limit (e ▸ universal _)⟩

/-- ST I. 105.4, co. The object and the giver of inclination. -/
theorem the_good_to_which_the_will_is_ordered_and_the_cause_of_its_power_to_will_give_two_distinct_grounds_for_divine_motion
    (Being : Type)
    (god : Being)
    (universalGood givesAppetite asObject withinWill : Being → Prop)
    (endRule : universalGood god)
    (origin : givesAppetite god)
    (attractive : ∀ a, universalGood a → asObject a)
    (interior : ∀ a, givesAppetite a → withinWill a)
    : (asObject god ∧ withinWill god) ∧ givesAppetite god := by
  have h := movement_of_the_will_as_object_and_as_intrinsic_inclination Being god universalGood givesAppetite asObject withinWill endRule origin attractive interior
  exact ⟨h,origin⟩

/-- ST I. 105.4, ad 1 The direction of the motion. -/
theorem giving_the_will_its_own_inclination_and_moving_it_according_to_that_inclination_leave_no_ground_for_coercion_in_the_source_alone
    (Act : Type)
    (deed : Act)
    (elicited fromInclination coercive sourced : Act → Prop)
    (own : elicited deed)
    (nature : ∀ a, elicited a → fromInclination a)
    (violent : ∀ a, coercive a → ¬ fromInclination a)
    (origin : sourced deed)
    : (sourced deed ∧ ¬ coercive deed) ∧ ¬ (∀ a, sourced a → coercive a) := by
  have n := Aquinas.MoralVoluntary.elicited_willing_excludes_coercion elicited fromInclination coercive deed nature violent own
  exact ⟨⟨origin,n⟩,fun all => n (all _ origin)⟩

/-- ST I. 105.4, ad 2 Two relations in voluntary motion. -/
theorem acting_from_an_intrinsic_source_is_compatible_with_that_sources_being_received_from_another
    (Person Principle Act : Type)
    (giver agent : Person)
    (power : Principle)
    (deed : Act)
    (gives : Person → Person → Principle → Prop)
    (uses : Person → Principle → Act → Prop)
    (grant : gives giver agent power)
    (choice : uses agent power deed)
    (two : giver ≠ agent)
    : (∃ p, uses agent p deed ∧ gives giver agent p) ∧ ¬ (∀ g p, gives g agent p → g = agent) := by
  exact ⟨⟨power,choice,grant⟩,fun all => two (all _ _ grant)⟩

/-- ST I. 105.4, ad 3 Merit and secondary agency. -/
theorem divine_aid_and_a_persons_own_act_can_jointly_ground_merit_under_the_stated_conditions_for_imputation
    (Act : Type)
    (believing : Act)
    (aided human merits : Act → Prop)
    (gift : aided believing)
    (own : human believing)
    (reward : ∀ a, aided a → human a → merits a)
    : (∃ a, merits a ∧ aided a ∧ human a) ∧ ¬ (∀ a, aided a → ¬ human a) := by
  exact Lombard.grace_as_principal_source_and_the_wills_cooperation_do_not_compete_for_the_same_role believing aided human merits gift own reward

end Aquinas.Prima
