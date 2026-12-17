import Scholasticism.Aquinas.SupplementInstantAndDuration

namespace Aquinas.Supplement

/-- ST Suppl. 78.1. The living and the dead in the creed (objection 1). -/
theorem a_distinction_between_living_and_dead_before_judgment_is_compatible_with_all_being_alive_at_judgment
    (E : Type)
    (atSigns earlierDead : E)
    (livingBefore livingAtJudgment : E → Prop)
    (contrast : livingBefore atSigns ∧ ¬ livingBefore earlierDead)
    (common : ∀ x, livingAtJudgment x)
    : (∃ x, livingBefore x ∧ livingAtJudgment x) ∧ (∃ x, ¬ livingBefore x ∧ livingAtJudgment x) := ⟨⟨atSigns,contrast.1,common atSigns⟩,⟨earlierDead,contrast.2,common earlierDead⟩⟩

/-- ST Suppl. 78.1. Being clothed over in 2 Corinthians 5:4 (objection 2). -/
theorem a_common_wish_conditional_on_possibility_does_not_ensure_that_someone_actually_obtains_its_object
    (E : Type)
    (person : E)
    (wishes obtainsOutcome : E → Prop)
    (common : ∀ x, wishes x)
    (unmet : ∀ x, ¬ obtainsOutcome x)
    : wishes person ∧ ¬ (∃ x, obtainsOutcome x) := ⟨common person,fun ⟨x,h⟩ => unmet x h⟩

/-- ST Suppl. 78.1. The Lord’s Prayer and original debt (objection 3). -/
theorem from_an_answered_petition_for_release_one_cannot_infer_that_the_petitioner_never_contracted_the_debt
    (E : Type)
    (debtor : E)
    (incurred released : E → Prop)
    (debtorCase : incurred debtor ∧ released debtor)
    : ¬ (∀ x, released x → ¬ incurred x) := fun h => h debtor debtorCase.2 debtorCase.1

/-- ST Suppl. 78.1. Wisdom and a shorter route (objection 4). -/
theorem the_shortest_route_is_required_only_if_shortness_controls_the_comparison_of_fitness_for_the_end
    (E : Type)
    (short long : E)
    (lengthOf fitness : E → Nat)
    (economy : lengthOf short < lengthOf long)
    (contrary : fitness short < fitness long)
    : ¬ (∀ x y, lengthOf x < lengthOf y → fitness y ≤ fitness x) := by
  intro h
  have bounded := h short long economy
  omega

/-- ST Suppl. 78.1. The seed in 1 Corinthians 15:36 (contrary argument 1). -/
theorem the_seed_analogy_supplies_a_prior_death_if_its_condition_is_taken_to_extend_to_bodily_rising
    (E : Type)
    (person : E)
    (rises previouslyDied : E → Prop)
    (rising : rises person)
    (paulineAnalogy : ∀ x, rises x → previouslyDied x)
    : previouslyDied person := paulineAnalogy person rising

/-- ST Suppl. 78.1. All in Adam and in Christ (contrary argument 2). -/
theorem universal_vivification_and_the_asserted_adam_christ_correspondence_give_universal_prior_death
    (E : Type)
    (madeAlive died : E → Prop)
    (vivified : ∀ x, madeAlive x)
    (parallel : ∀ x, madeAlive x → died x)
    : ∀ x, died x := fun x => parallel x (vivified x)

/-- ST Suppl. 78.1. Why the text prefers universal death (co.). -/
theorem universal_prior_death_follows_on_the_proper_rising_reading_and_the_continuing_reliance_of_present_life_on_a_ceasing_source
    (E : Type)
    (inGeneralRising properlyRises fallsBefore livesPresently mustLeavePresent : E → Prop)
    (scope : ∀ x, inGeneralRising x → properlyRises x ∧ livesPresently x)
    (properMeaning : ∀ x, properlyRises x → fallsBefore x)
    (cease : ∀ x, livesPresently x → mustLeavePresent x)
    : ∀ x, inGeneralRising x → fallsBefore x ∧ mustLeavePresent x := fun x h => ⟨properMeaning x (scope x h).1,cease x (scope x h).2⟩

/-- ST Suppl. 78.1. A restricted reference time (reply 1). -/
theorem the_same_person_can_be_living_at_the_appearance_of_signs_dead_in_an_intermediate_interval_and_living_at_judgment
    (signs death rising verdict : Nat)
    (order : signs < death ∧ death < rising ∧ rising ≤ verdict)
    : signs < rising ∧ death < verdict := by omega

/-- ST Suppl. 78.1. Perfect desire and conditional willingness (reply 2). -/
theorem conditional_desire_can_remain_unsatisfied_if_its_condition_is_absent
    (possible realized : Prop)
    (conditional : possible → realized)
    (unmet : ¬ realized)
    : ¬ possible := fun h => unmet (conditional h)

/-- ST Suppl. 78.1. Liability, remission and a historical theological limit (reply 3). -/
theorem the_remission_of_a_penalty_need_not_entail_absence_of_prior_liability_to_that_penalty
    (E : Type)
    (forgiven : E)
    (liable punished : E → Prop)
    (mercy : liable forgiven ∧ ¬ punished forgiven)
    : ¬ (∀ x, ¬ punished x → ¬ liable x) := fun h => h forgiven mercy.2 mercy.1

/-- ST Suppl. 78.1. Qualification on the choice of means (reply 4). -/
theorem a_shorter_option_can_be_rejected_when_it_is_less_suitable_for_the_end
    (shortFit longFit : Nat)
    (fitness : shortFit < longFit)
    : ¬ longFit ≤ shortFit := by omega

/-- ST Suppl. 78.2. Christ’s body and Psalm 15:10 (objection 1). -/
theorem the_exemplar_of_the_end_need_not_share_the_starting_condition_of_all_who_follow_it
    (E : Type)
    (christ other : E)
    (incorruptStart restored : E → Prop)
    (pattern : incorruptStart christ ∧ restored christ)
    (follower : ¬ incorruptStart other ∧ restored other)
    : (∃ x, incorruptStart x ∧ restored x) ∧ ¬ (∀ x, restored x → incorruptStart x) := ⟨⟨christ,pattern⟩,fun h => follower.1 (h other follower.2)⟩

/-- ST Suppl. 78.2. A lexical argument about ashes (objection 2). -/
theorem ashes_in_the_restricted_sense_of_cremated_matter_cannot_describe_every_body_when_some_bodies_were_not_cremated
    (E : Type)
    (unburnt : E)
    (ashes cremated : E → Prop)
    (caseOfBurial : ¬ cremated unburnt)
    (lexical : ∀ x, ashes x → cremated x)
    : ¬ (∀ x, ashes x) := fun h => caseOfBurial (lexical unburnt (h unburnt))

/-- ST Suppl. 78.2. The interval after death (objection 3). -/
theorem a_minimum_delay_to_disintegration_would_exclude_an_earlier_restoration_if_it_were_uniform_across_all_cases
    (usual earliest : Nat)
    (late : earliest < usual)
    : ¬ usual ≤ earliest := by omega

/-- ST Suppl. 78.2. A common beginning and unequal future states (objection 4). -/
theorem a_rule_associating_one_end_with_each_origin_is_incompatible_with_two_different_ends_from_a_common_origin
    (E : Type)
    (just unjust : E)
    (origin destination : E → Nat)
    (start : origin just = origin unjust)
    (ends : destination just ≠ destination unjust)
    : ¬ (∀ x y, origin x = origin y → destination x = destination y) := fun h => ends (h just unjust start)

/-- ST Suppl. 78.2. Genesis 3:19 in the argument attributed to Haymo (contrary argument 1). -/
theorem a_universal_return_to_earth_follows_only_for_the_population_to_which_the_given_genesis_sentence_is_applied
    (E : Type)
    (counted hasOriginalDebt returnsToEarth : E → Prop)
    (scope : ∀ x, counted x → hasOriginalDebt x)
    (haymo : ∀ x, hasOriginalDebt x → returnsToEarth x)
    : ∀ x, counted x → returnsToEarth x := fun x h => haymo x (scope x h)

/-- ST Suppl. 78.2. Removing what is extraneous to human nature (contrary argument 2). -/
theorem removal_of_every_body_part_outside_the_required_integrity_presupposes_dissolution_only_under_the_stated_condition_on_removal
    (E : Type)
    (body : E)
    (containsExtraneous purged dissolves : E → Prop)
    (mixture : containsExtraneous body)
    (integrity : ∀ x, containsExtraneous x → purged x)
    (process : ∀ x, purged x → dissolves x)
    : dissolves body := process body (integrity body mixture)

/-- ST Suppl. 78.2. The ordinary case and the express exception (co.). -/
theorem the_common_rule_about_prior_dissolution_leaves_logical_room_for_a_special_privilege
    (E : Type)
    (participant privileged reformed dissolved : E → Prop)
    (ordinary : ∀ x, participant x → ¬ privileged x → reformed x)
    (prerequisite : ∀ x, reformed x → dissolved x)
    : ∀ x, participant x → ¬ privileged x → dissolved x := fun x p h => prerequisite x (ordinary x p h)

/-- ST Suppl. 78.2. Exemplarity with respect to the terminus (reply 1). -/
theorem matching_a_goal_is_compatible_with_unequal_initial_states
    (E : Type)
    (exemplar follower : E)
    (start finish : E → Nat)
    (pattern : finish exemplar = finish follower)
    (difference : start exemplar ≠ start follower)
    : ¬ (∀ x y, finish x = finish y → start x = start y) := fun h => difference (h exemplar follower pattern)

/-- ST Suppl. 78.2. The source’s two reasons for figurative naming (reply 2). -/
theorem all_mortal_remains_can_fall_under_the_broader_use_of_ashes_while_only_some_are_products_of_cremation
    (E : Type)
    (unburnt : E)
    (remains burned namedAshes : E → Prop)
    (caseOfBurial : remains unburnt ∧ ¬ burned unburnt)
    (usage : ∀ x, remains x → namedAshes x)
    : ∃ x, namedAshes x ∧ ¬ burned x := ⟨unburnt,usage unburnt caseOfBurial.1,caseOfBurial.2⟩

/-- ST Suppl. 78.2. The causal condition of rapid dissolution (reply 3). -/
theorem an_extraordinary_case_of_rapid_dissolution_invalidates_a_universal_delay_taken_from_ordinary_decomposition
    (E : Type)
    (finalCase : E)
    (dissolves delayed : E → Prop)
    (exceptional : dissolves finalCase ∧ ¬ delayed finalCase)
    : ¬ (∀ x, dissolves x → delayed x) := fun h => exceptional.2 (h finalCase exceptional.1)

/-- ST Suppl. 78.2. Specification by the terminus (reply 4). -/
theorem two_changes_can_have_one_initial_colour_and_different_final_colours
    (E : Type)
    (pale white : E)
    (origin destination : E → Nat)
    (black : origin pale = origin white)
    (contrary : destination pale ≠ destination white)
    : (∃ x y, origin x = origin y ∧ destination x ≠ destination y) := ⟨pale,white,black,contrary⟩

/-- ST Suppl. 78.3. Why these remains and not others? (objection 1). -/
theorem the_choice_of_particular_material_requires_an_intrinsic_tendency_only_if_no_external_rule_can_select_it
    (E : Type)
    (original replacement : E)
    (selected intrinsic : E → Prop)
    (selection : selected original ∧ ¬ selected replacement)
    (assumedRule : ∀ x, selected x → intrinsic x)
    : intrinsic original ∧ ¬ selected replacement := ⟨assumedRule original selection.1,selection.2⟩

/-- ST Suppl. 78.3. Asymmetrical survival (objection 2). -/
theorem a_tendency_preserved_on_the_souls_side_transfers_to_the_materials_only_if_both_sides_retain_the_relevant_nature
    (E : Type)
    (soul dust : E)
    (sameNature inclined : E → Prop)
    (soulPersists : sameNature soul ∧ inclined soul)
    (dissolved : ¬ sameNature dust)
    : ¬ (∀ x y, sameNature x → inclined x → sameNature y) := fun h => dissolved (h soul dust soulPersists.1 soulPersists.2)

/-- ST Suppl. 78.3. Bones and vice in Job 20:11 (objection 3). -/
theorem ascribing_a_persons_prior_vices_to_dust_does_not_entail_that_an_inanimate_subject_currently_has_a_vice
    (E : Type)
    (dust : E)
    (associated bearsVice : E → Prop)
    (reading : associated dust ∧ ¬ bearsVice dust)
    : ¬ (∀ x, associated x → bearsVice x) := fun h => reading.2 (h dust reading.1)

/-- ST Suppl. 78.3. Augustine on transformed bodily material (contrary argument 1). -/
theorem homogeneity_excludes_a_distinctive_tendency_in_a_part_if_its_homogeneous_comparator_has_none
    (E : Type)
    (original other : E)
    (likeInNature : E → E → Prop)
    (tends : E → Prop)
    (material : likeInNature original other)
    (uniformity : ∀ x y, likeInNature x y → (tends x ↔ tends y))
    (absence : ¬ tends other)
    : ¬ tends original := fun h => absence ((uniformity original other material).mp h)

/-- ST Suppl. 78.3. A corresponding natural agent (contrary argument 2). -/
theorem the_articles_correspondence_rule_and_absence_of_any_natural_agent_exclude_a_natural_inclination_toward_reunion
    (E : Type)
    (dust : E)
    (inclination : E → Prop)
    (naturallyReunites : E → E → Prop)
    (correspondence : ∀ x, inclination x → ∃ a, naturallyReunites a x)
    (noAgent : ∀ a, ¬ naturallyReunites a dust)
    : ¬ inclination dust := fun h => (correspondence dust h).elim (fun a ha => noAgent a ha)

/-- ST Suppl. 78.3. Three proposals about the identity of the remains (co.). -/
theorem two_homogeneous_portions_can_differ_in_providential_assignment_while_sharing_the_same_absence_of_an_intrinsic_individual_mark
    (E : Type)
    (prior other : E)
    (assigned naturalMark : E → Prop)
    (choice : assigned prior ∧ ¬ assigned other)
    (equalInNature : naturalMark prior ↔ naturalMark other)
    (unmarked : ¬ naturalMark other)
    : (assigned prior ∧ ¬ naturalMark prior) ∧ ¬ (∀ x y, (naturalMark x ↔ naturalMark y) → (assigned x ↔ assigned y)) := ⟨⟨choice.1,fun h => unmarked (equalInNature.mp h)⟩,fun h => choice.2 ((h prior other equalInNature).mp choice.1)⟩

/-- ST Suppl. 78.3. The nature of the separated soul and the nature of the remains (reply 2). -/
theorem the_persistence_of_the_souls_nature_and_the_change_of_the_bodys_nature_make_the_cases_asymmetrical
    (E : Type)
    (soul remains : E)
    (retains : E → Prop)
    (contrast : retains soul ∧ ¬ retains remains)
    : soul ≠ remains ∧ ¬ (∀ x, retains x) := ⟨fun h => contrast.2 (h ▸ contrast.1),fun h => contrast.2 (h remains)⟩

/-- ST Suppl. 78.3. The prospective reading of Job (reply 3). -/
theorem material_prospectively_assigned_to_reconstitution_for_judgment_need_not_itself_be_the_subject_of_a_vice
    (E : Type)
    (dust : E)
    (appointed culpable : E → Prop)
    (justice : appointed dust)
    (inanimate : ¬ culpable dust)
    : ∃ x, appointed x ∧ ¬ culpable x := ⟨dust,justice,inanimate⟩

end Aquinas.Supplement
