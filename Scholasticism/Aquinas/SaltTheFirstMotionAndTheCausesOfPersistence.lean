import Scholasticism.Aquinas.TheStandingHouseTheHeatedWaterAndTheIlluminatedAir

namespace Aquinas.Prima

/-- ST I. 104.2, arg. 1 One act, two relations among creatures. -/
theorem identity_of_the_divine_act_does_not_force_every_created_relation_to_be_identical_at_creation_and_during_preservation
    (Phase Act : Type)
    (creation preservation : Phase)
    (divineAct : Phase → Act)
    (secondary : Phase → Prop)
    (one : divineAct creation = divineAct preservation)
    (unmediated : ¬ secondary creation)
    (ordered : secondary preservation)
    : (divineAct creation = divineAct preservation ∧ creation ≠ preservation) ∧ ¬ (∀ x y, divineAct x = divineAct y → (secondary x ↔ secondary y)) := by
  have d : creation ≠ preservation := fun e => unmediated (e ▸ ordered)
  exact ⟨⟨one,d⟩,fun h => unmediated ((h _ _ one).2 ordered)⟩

/-- ST I. 104.2, arg. 2 The self and the other. -/
theorem the_impossibility_of_a_creature_being_its_own_preserver_does_not_remove_every_case_of_preserving_another
    (Being : Type)
    (agent beneficiary : Being)
    (preserves : Being → Being → Prop)
    (work : preserves agent beneficiary)
    (prior : ∀ a, ¬ preserves a a)
    : agent ≠ beneficiary ∧ ¬ (∀ a b, ¬ preserves a b) := by
  exact ⟨fun e => prior _ (e ▸ work),fun h => h _ _ work⟩

/-- ST I. 104.2, arg. 3 Does every created cause only bring something into being?. -/
theorem a_cause_acting_on_a_subject_in_motion_can_remain_relevant_to_its_received_form_after_the_process_of_acquisition_ends
    (Stage : Type)
    (onset later : Stage)
    (newAcquisition lit illuminatedByLamp : Stage → Prop)
    (beginning : newAcquisition onset ∧ lit onset)
    (steady : ¬ newAcquisition later ∧ lit later)
    (dependent : ∀ t, lit t → illuminatedByLamp t)
    : onset ≠ later ∧ (illuminatedByLamp later ∧ ¬ newAcquisition later) := by
  exact ⟨fun e => steady.1 (e ▸ beginning.1),dependent _ steady.2,steady.1⟩

/-- ST I. 104.2, s. c. The contrary’s causal criterion. -/
theorem an_intermediate_cause_on_which_an_effect_depends_in_being_meets_the_same_dependence_criterion_for_preservation
    (Agent Effect : Type)
    (principal minister : Agent)
    (beneficiary : Effect)
    (givesBeing conserves : Agent → Effect → Prop)
    (primary : givesBeing principal beneficiary)
    (proximate : givesBeing minister beneficiary)
    (two : minister ≠ principal)
    (criterion : ∀ a e, givesBeing a e → conserves a e)
    : (conserves principal beneficiary ∧ conserves minister beneficiary) ∧ (∃ c, c ≠ principal ∧ conserves c beneficiary) := by
  exact ⟨⟨criterion _ _ primary,criterion _ _ proximate⟩,⟨minister,two,criterion _ _ proximate⟩⟩

/-- ST I. 104.2, co. The mechanism ascribed to salt. -/
theorem salt_counts_as_an_indirect_preserver_of_the_meat_when_blocking_rot_is_what_prevents_its_loss
    (Case : Type)
    (untreated salted : Case)
    (activeThreat spoiled survives : Case → Prop)
    (risk : activeThreat untreated)
    (shield : ¬ activeThreat salted)
    (specificCause : ∀ c, spoiled c ↔ activeThreat c)
    (preserved : ∀ c, ¬ spoiled c → survives c)
    : (spoiled untreated ∧ ¬ spoiled salted ∧ survives salted) ∧ untreated ≠ salted := by
  have n := fun h => shield ((specificCause _).1 h)
  exact ⟨⟨(specificCause _).2 risk,n,preserved _ n⟩,fun e => shield (e ▸ risk)⟩

/-- ST I. 104.2, co. First and intermediate causes. -/
theorem an_ordered_chain_can_make_the_first_and_intermediate_causes_preservers_of_the_same_effect_in_different_positions
    (Being : Type)
    (first upper near effect : Being)
    (conserves sustains : Being → Being → Prop)
    (nearby : conserves near effect)
    (links : sustains first upper ∧ sustains upper near)
    (hierarchy : ∀ x y z, sustains x y → conserves y z → conserves x z)
    : conserves first effect ∧ conserves upper effect ∧ conserves near effect := by
  have u := secondary_preservation_presupposes_the_first_preserving_cause Being upper near effect conserves sustains nearby links.2 hierarchy
  have f := secondary_preservation_presupposes_the_first_preserving_cause Being first upper effect conserves sustains u.1 links.1 hierarchy
  exact ⟨f.1,u⟩

/-- ST I. 104.2, co. A regular series with differing members. -/
theorem the_continuity_of_a_series_and_the_difference_of_its_successive_members_call_for_distinct_explanatory_roles_in_the_celestial_example
    (Stage Outcome : Type)
    (summer winter : Stage)
    (primaryActive : Stage → Bool)
    (result : Stage → Outcome)
    (steady : primaryActive summer = primaryActive winter)
    (variation : result summer ≠ result winter)
    : ¬ (∃ f: Bool → Outcome, ∀ t, result t = f (primaryActive t)) := by
  rintro ⟨f,h⟩
  exact variation ((h _).trans ((congrArg f steady).trans (h _).symm))

/-- ST I. 104.2, ad 1 The order instituted in creation. -/
theorem immediate_creation_of_the_minister_and_its_beneficiary_is_compatible_with_the_beneficiarys_secondary_dependence
    (Being : Type)
    (first minister beneficiary : Being)
    (created : Being → Prop)
    (conserves sustains : Being → Being → Prop)
    (origin : created minister ∧ created beneficiary)
    (localWork : conserves minister beneficiary)
    (power : sustains first minister)
    (hierarchy : ∀ x y z, sustains x y → conserves y z → conserves x z)
    : (created minister ∧ created beneficiary) ∧ (conserves first beneficiary ∧ conserves minister beneficiary) := by
  exact ⟨origin,secondary_preservation_presupposes_the_first_preserving_cause Being first minister beneficiary conserves sustains localWork power hierarchy⟩

/-- ST I. 104.2, ad 1 Cajetan on the first ox. -/
theorem cajetans_first_ox_and_a_later_ox_distinguish_institution_of_the_causal_order_from_the_work_of_its_later_parents
    (Animal : Type)
    (firstOx laterOx : Animal)
    (hasAnimalParent createdByGod dependsOnOrder : Animal → Prop)
    (first : ¬ hasAnimalParent firstOx ∧ createdByGod firstOx)
    (later : hasAnimalParent laterOx)
    (institution : ∀ x, createdByGod x → dependsOnOrder x)
    : (¬ hasAnimalParent firstOx ∧ dependsOnOrder firstOx) ∧ firstOx ≠ laterOx ∧ ¬ (∀ x, dependsOnOrder x → hasAnimalParent x) := by
  have d := institution _ first.2
  exact ⟨⟨first.1,d⟩,fun e => first.1 (e ▸ later),fun h => first.1 (h _ d)⟩

/-- ST I. 104.2, ad 2 Communicated causality. -/
theorem a_received_power_to_preserve_another_need_never_be_a_power_to_preserve_oneself
    (Being : Type)
    (agent other : Being)
    (given preserves : Being → Being → Prop)
    (received : given agent other)
    (effective : ∀ x y, given x y → preserves x y)
    (irreflexive : ∀ x, ¬ preserves x x)
    : preserves agent other ∧ ¬ preserves agent agent ∧ agent ≠ other := by
  have p := effective _ _ received
  exact ⟨p,irreflexive _,fun e => irreflexive _ (e ▸ p)⟩

/-- ST I. 104.2, ad 3 New illumination and continuing light. -/
theorem the_new_illumination_requires_a_change_in_the_air_while_the_continuation_of_its_light_requires_no_second_change
    (Stage : Type)
    (dark onset later : Stage)
    (lit sourcePresent : Stage → Prop)
    (darkness : ¬ lit dark)
    (light : lit onset ∧ lit later)
    (dependence : ∀ t, lit t → sourcePresent t)
    : (¬ (lit dark ↔ lit onset) ∧ (lit onset ↔ lit later)) ∧ sourcePresent later := by
  exact ⟨⟨fun h => darkness (h.2 light.1),⟨fun _ => light.2,fun _ => light.1⟩⟩,dependence _ light.2⟩

end Aquinas.Prima
