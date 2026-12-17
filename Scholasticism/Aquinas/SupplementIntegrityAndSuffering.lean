import Scholasticism.Aquinas.SupplementBrightnessAndVisibility
import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments

namespace Aquinas.Supplement

/-- ST Suppl. 86.1, arg. 1 Duration of an earthly penalty. -/
theorem an_unremitted_fault_would_require_retention_of_the_same_defect_only_if_its_removal_entailed_remission
    (Person Kind : Type)
    (subject : Person)
    (loss : Kind)
    (earthly removed : Person → Kind → Prop)
    (forgiven : Person → Prop)
    (history : earthly subject loss)
    (liability : ¬ forgiven subject)
    (rule : ∀ x f, earthly x f → removed x f → forgiven x)
    : ¬ removed subject loss := fun h => liability (rule _ _ history h)

/-- ST Suppl. 86.1, arg. 2 Does the last end preserve every previous hardship?. -/
theorem the_symmetry_with_complete_felicity_requires_preserving_each_individual_contributor_to_misery
    (Kind : Type)
    (defect : Kind)
    (contributes retained : Kind → Prop)
    (finalMisery : Prop)
    (endState : finalMisery)
    (contributesHere : contributes defect)
    (analogy : ∀ f, finalMisery → contributes f → retained f)
    : retained defect := analogy _ endState contributesHere

/-- ST Suppl. 86.1, arg. 3 Slow movement and acquired impairment. -/
theorem retention_of_slowness_transfers_to_an_impairment_only_under_the_proposed_common_treatment_of_defects
    (Kind : Type)
    (slowness impairment : Kind)
    (defect remains : Kind → Prop)
    (classed : defect slowness ∧ defect impairment)
    (exampleHere : remains slowness)
    (transfer : ∀ x y, defect x → defect y → remains x → remains y)
    : remains impairment := transfer _ _ classed.1 classed.2 exampleHere

/-- ST Suppl. 86.1, s. c. 1 Which dead rise incorrupt in 1 Corinthians 15.52?. -/
theorem a_gloss_applying_incorruption_to_all_the_dead_restores_every_member_required_for_integrity
    (Kind : Type)
    (member : Kind)
    (necessary present : Kind → Prop)
    (deadSinner covered : Prop)
    (status : deadSinner)
    (scopeReading : deadSinner → covered)
    (gloss : covered → (∀ m, necessary m → present m))
    (essential : necessary member)
    : present member := perfect_restoration_requires_the_presence_of_each_member_counted_as_necessary_to_integrity Kind member necessary present (gloss (scopeReading status)) essential

/-- ST Suppl. 86.1, s. c. 2 The second contrary’s appeal to sensation. -/
theorem a_requirement_of_sensation_in_every_member_excludes_a_defect_that_would_prevent_sensation_in_some_member
    (Kind : Type)
    (impaired : Prop)
    (senses : Kind → Prop)
    (universal : ∀ m, senses m)
    (hindrance : impaired → (∃ m, ¬ senses m))
    : ¬ impaired := fun h => (hindrance h).elim (fun m k => k (universal m))

/-- ST Suppl. 86.1, co. The lesser fault and the greater prior impairment. -/
theorem retaining_prior_impairments_as_an_extra_penalty_can_reverse_the_order_required_by_proportion_to_fault
    (Person : Type)
    (lesser graver : Person)
    (fault formerBurden finalBurden : Person → Nat)
    (rank : fault lesser < fault graver)
    (history : formerBurden graver < formerBurden lesser)
    (proportional : ∀ x y, fault x < fault y → finalBurden x ≤ finalBurden y)
    : ¬ (∀ x, finalBurden x = formerBurden x) := by
  intro retained
  have ordered := proportional lesser graver rank
  rw [retained lesser, retained graver] at ordered
  exact (Nat.not_le_of_lt history) ordered

/-- ST Suppl. 86.1, co. Which features are to be restored?. -/
theorem an_integral_repair_can_remove_defects_of_weakened_nature_while_retaining_properties_of_natural_principles
    (Kind : Type)
    (fever weight : Kind)
    (weakened followsNature remains : Kind → Prop)
    (examples : weakened fever ∧ followsNature weight)
    (repair : ∀ x, weakened x → ¬ remains x)
    (naturalState : ∀ x, followsNature x → remains x)
    : ¬ remains fever ∧ remains weight ∧ fever ≠ weight := ⟨repair _ examples.1,naturalState _ examples.2,fun h => (h ▸ repair _ examples.1) (naturalState _ examples.2)⟩

/-- ST Suppl. 86.1, ad 1 Different fora and durations. -/
theorem temporal_jurisdiction_sets_an_endpoint_for_its_penalty_even_if_the_underlying_fault_remains
    (before after bound : Nat)
    (temporal finalLiability : Nat → Prop)
    (during : temporal before)
    (later : bound < after)
    (limitForForum : ∀ t, temporal t → t ≤ bound)
    (persists : finalLiability after)
    : temporal before ∧ ¬ temporal after ∧ finalLiability after := ⟨during,fun h => (Nat.not_le_of_lt later) (limitForForum _ h),persists⟩

/-- ST Suppl. 86.1, ad 2 A privation needs a subject. -/
theorem misery_as_a_privation_presupposes_a_subject_still_good_in_some_respect
    (Person Kind : Type)
    (person : Person)
    (due : Kind)
    (evil capacity : Person → Kind → Prop)
    (goodSubject : Person → Prop)
    (privationHere : evil person due)
    (privationRule : ∀ x f, evil x f → capacity x f)
    (receptiveGood : ∀ x f, capacity x f → goodSubject x)
    : goodSubject person ∧ ¬ (∀ x f, evil x f → ¬ goodSubject x) := by
  have good := Aquinas.Prima.the_subject_of_a_privation_is_good_in_a_respect Person Kind evil capacity goodSubject privationRule receptiveGood person due privationHere
  exact ⟨good,fun h => h person due privationHere good⟩

/-- ST Suppl. 86.1, ad 3 What the two instances share. -/
theorem the_reply_to_the_slowness_analogy_uses_its_distinct_ground_in_natural_principles
    (Kind : Type)
    (impairment slowness : Kind)
    (weakened intrinsic remains : Kind → Prop)
    (examples : weakened impairment ∧ intrinsic slowness)
    (repair : ∀ x, weakened x → ¬ remains x)
    (naturalState : ∀ x, intrinsic x → remains x)
    : remains slowness ∧ ¬ remains impairment := by
  have h := an_integral_repair_can_remove_defects_of_weakened_nature_while_retaining_properties_of_natural_principles Kind impairment slowness weakened intrinsic remains examples repair naturalState
  exact ⟨h.2.1,h.1⟩

/-- ST Suppl. 86.2, arg. 1 Does a mixture of contraries have to decay?. -/
theorem the_inference_from_numerical_identity_to_corruptibility_depends_on_an_unconditional_rule_about_contraries
    (sameIndividual sameSpecies contraryComposition decays : Prop)
    (restored : sameIndividual)
    (specific : sameIndividual → sameSpecies)
    (constitution : sameSpecies → contraryComposition)
    (inevitable : contraryComposition → decays)
    : sameSpecies ∧ decays := ⟨specific restored,inevitable (constitution (specific restored))⟩

/-- ST Suppl. 86.2, arg. 2 The alleged exhaustive list of causes. -/
theorem eliminating_intrinsic_nature_and_glory_would_settle_incorruptibility_only_if_the_two_were_exhaustive
    (incorrupt intrinsic glory : Prop)
    (exhaustive : incorrupt → intrinsic ∨ glory)
    (unchangedNature : ¬ intrinsic)
    (noGift : ¬ glory)
    : ¬ incorrupt := fun h => (exhaustive h).elim unchangedNature noGift

/-- ST Suppl. 86.2, arg. 3 Death as the gravest deprivation. -/
theorem the_ranking_of_death_as_the_greatest_penalty_requires_a_further_principle_to_make_it_occur
    (Kind : Type)
    (death : Kind)
    (gravity : Kind → Nat)
    (occurs : Kind → Prop)
    (greatest : ∀ x, gravity x ≤ gravity death)
    (assigned : ∀ p, (∀ x, gravity x ≤ gravity p) → occurs p)
    : occurs death := assigned death greatest

/-- ST Suppl. 86.2, s. c. 1 Revelation 9.6. -/
theorem a_futile_search_for_death_provides_a_counterinstance_to_mortality_on_demand
    (Person : Type)
    (witness : Person)
    (seeks reachesEnd : Person → Prop)
    (revelation : seeks witness ∧ ¬ reachesEnd witness)
    : ¬ (∀ x, seeks x → reachesEnd x) := fun h => revelation.2 (h _ revelation.1)

/-- ST Suppl. 86.2, s. c. 2 Matthew 25.46 and the persisting subject. -/
theorem perpetual_bodily_punishment_excludes_a_time_after_which_its_bodily_subject_is_absent
    (suffers existsAt : Nat → Prop)
    (matthewReading : ∀ t, suffers t)
    (corporealSubject : ∀ t, suffers t → existsAt t)
    : ¬ (∃ t, ∀ n, t < n → ¬ existsAt n) := fun ⟨t,h⟩ => h (t+1) (Nat.lt_succ_self t) (corporealSubject _ (matthewReading _))

/-- ST Suppl. 86.2, co. Cessation of the first alterer. -/
theorem the_loss_of_the_first_alterer_blocks_every_corruption_that_requires_an_active_secondary_cause
    (Kind : Type)
    (firstMoves : Prop)
    (secondary alters : Kind → Prop)
    (corruption : Prop)
    (cessation : ¬ firstMoves)
    (dependence : ∀ k, secondary k → firstMoves)
    (efficient : ∀ k, alters k → secondary k)
    (terminus : corruption → (∃ k, alters k))
    : (∀ k, ¬ alters k) ∧ ¬ corruption := by
  have still : ∀ k, ¬ alters k := fun k h => cessation (dependence k (efficient k h))
  exact ⟨still,fun h => (terminus h).elim (fun k move => still k move)⟩

/-- ST Suppl. 86.2, co. The damned, Adam and the glorified. -/
theorem cessation_of_the_mover_and_restraint_of_contraries_are_distinct_sufficient_ways_of_blocking_decay
    (moving restrained decays : Prop)
    (cause : decays → moving)
    (freeExercise : decays → ¬ restrained)
    : (¬ moving → ¬ decays) ∧ (restrained → ¬ decays) := ⟨fun stopped h => stopped (cause h),fun guard h => freeExercise h guard⟩

/-- ST Suppl. 86.2, ad 1 The scope of a natural generalization. -/
theorem the_conditional_rule_about_contraries_preserves_both_the_philosophers_case_and_the_eschatological_exception
    (Kind : Type)
    (current future : Kind)
    (moving contrary unrestrained decays : Kind → Prop)
    (ordinaryCase : moving current ∧ contrary current ∧ unrestrained current)
    (efficient : ∀ k, moving k → contrary k → unrestrained k → decays k)
    (futureContraries : contrary future)
    (cessation : ¬ moving future)
    (needed : ∀ k, decays k → moving k)
    : decays current ∧ contrary future ∧ ¬ decays future := ⟨efficient _ ordinaryCase.1 ordinaryCase.2.1 ordinaryCase.2.2,futureContraries,fun h => cessation (needed _ h)⟩

/-- ST Suppl. 86.2, ad 2 In what sense can incorruption be called natural?. -/
theorem an_external_absence_explaining_actual_preservation_does_not_supply_an_intrinsic_gift
    (Kind : Type)
    (body : Kind)
    (firstAbsent preserved innerGift : Kind → Prop)
    (cessation : firstAbsent body)
    (causal : ∀ x, firstAbsent x → preserved x)
    (naturalCondition : ¬ innerGift body)
    : preserved body ∧ ¬ (∀ x, preserved x → innerGift x) := by
  have safe := causal body cessation
  exact ⟨safe,the_same_external_prevention_can_occur_without_the_intrinsic_gift_it_is_supposed_to_explain Kind body preserved innerGift ⟨safe,naturalCondition⟩⟩

/-- ST Suppl. 86.2, ad 3 A loss considered absolutely and as relief. -/
theorem death_can_remove_the_subjects_life_and_terminate_its_pain_under_two_different_orderings
    (Kind : Type)
    (endNow continueOn : Kind)
    (life pain : Kind → Nat)
    (privation : life endNow < life continueOn)
    (relief : pain endNow < pain continueOn)
    : ¬ (∀ x y, life x < life y → pain y ≤ pain x) := fun h => (Nat.not_le_of_lt relief) (h _ _ privation)

/-- ST Suppl. 86.3, arg. 1 The objection from repeated subtraction. -/
theorem a_finite_stock_cannot_lose_a_fixed_positive_unit_at_every_stage_without_exhaustion
    (initial : Nat)
    (stock : Nat → Nat)
    (lossAccount : ∀ n, stock n + n ≤ initial)
    : False := by
  have late := lossAccount (initial + 1)
  omega

/-- ST Suppl. 86.3, arg. 2 From likeness to dissolution. -/
theorem assimilation_to_fire_predicts_consumption_only_when_the_likeness_is_materially_realized
    (affected likeness material consumed : Prop)
    (causation : affected → likeness)
    (sameMode : likeness → material)
    (dissolution : material → consumed)
    (incorrupt : ¬ consumed)
    : ¬ affected := fun h => incorrupt (dissolution (sameMode (causation h)))

/-- ST Suppl. 86.3, arg. 3 The reported salamander in fire. -/
theorem the_salamander_analogy_needs_an_injury_condition_for_all_bodily_affliction
    (Kind : Type)
    (animal raised : Kind)
    (injured afflicted : Kind → Prop)
    (uninjured : ¬ injured animal ∧ ¬ injured raised)
    (commonRule : ∀ x, afflicted x → injured x)
    : ¬ afflicted animal ∧ ¬ afflicted raised := ⟨fun h => uninjured.1 (commonRule _ h),fun h => uninjured.2 (commonRule _ h)⟩

/-- ST Suppl. 86.3, arg. 4 The objection from the intensity of pain. -/
theorem transferring_a_fatal_pain_threshold_across_states_conflicts_with_continued_bodily_union
    (threshold present future : Nat)
    (separates : Nat → Prop)
    (presentCase : threshold ≤ present)
    (increased : present < future)
    (uniformRule : ∀ n, threshold ≤ n → separates n)
    (unionRemains : ¬ separates future)
    : False := unionRemains (uniformRule future (Nat.le_trans presentCase (Nat.le_of_lt increased)))

/-- ST Suppl. 86.3, s. c. 1 The scope of Paul’s we. -/
theorem a_restriction_to_the_good_in_the_gloss_excludes_the_gift_of_glorious_impassibility_in_a_different_subject
    (Person : Type)
    (subject : Person)
    (good gloriousImmunity incorrupt : Person → Prop)
    (scope : ∀ x, gloriousImmunity x → good x)
    (classed : ¬ good subject)
    (preceding : incorrupt subject)
    : incorrupt subject ∧ ¬ gloriousImmunity subject := ⟨preceding,fun h => classed (scope _ h)⟩

/-- ST Suppl. 86.3, s. c. 2 Participation in action and in recompense. -/
theorem bodily_cooperation_yields_susceptibility_to_punishment_only_if_the_body_itself_shares_the_recompense
    (Kind : Type)
    (body : Kind)
    (participated penalized canSuffer : Kind → Prop)
    (agency : participated body)
    (corresponding : ∀ x, participated x → penalized x)
    (experienced : ∀ x, penalized x → canSuffer x)
    : penalized body ∧ canSuffer body := ⟨corresponding _ agency,experienced _ (corresponding _ agency)⟩

/-- ST Suppl. 86.3, co. Two modes of receiving a form. -/
theorem the_cessation_of_material_alteration_leaves_intentional_reception_and_felt_affliction_logically_available
    (Kind : Type)
    (event : Kind)
    (firstMoves corrupts : Prop)
    (secondary alters receives disproportionate pains : Kind → Prop)
    (stopped : ¬ firstMoves)
    (depends : ∀ k, secondary k → firstMoves)
    (causes : ∀ k, alters k → secondary k)
    (endOfChange : corrupts → (∃ k, alters k))
    (reception : receives event ∧ disproportionate event)
    (affliction : ∀ k, receives k → disproportionate k → pains k)
    : ¬ corrupts ∧ ¬ alters event ∧ pains event := by
  obtain ⟨still,intact⟩ := the_loss_of_the_first_alterer_blocks_every_corruption_that_requires_an_active_secondary_cause Kind firstMoves secondary alters corrupts stopped depends causes endOfChange
  exact ⟨intact,still event,affliction event reception.1 reception.2⟩

/-- ST Suppl. 86.3, ad 1 Aristotle’s statement restricted to its subject. -/
theorem a_rule_requiring_substantial_loss_from_material_alteration_cannot_be_extended_to_intentional_reception_alone
    (Kind : Type)
    (event : Kind)
    (afflicts alters losesSubstance : Kind → Prop)
    (sensible : afflicts event)
    (stable : ¬ alters event)
    (lossNeedsChange : ∀ k, losesSubstance k → alters k)
    : ¬ (∀ k, afflicts k → losesSubstance k) := fun h => stable (lossNeedsChange _ (h _ sensible))

/-- ST Suppl. 86.3, ad 2 The builder, the wall and the pupil. -/
theorem a_shared_likeness_can_pass_from_a_material_agent_to_a_recipient_in_another_mode
    (Kind : Type)
    (plan house wall pupil : Kind)
    (conveys : Kind → Kind → Prop)
    (material : Kind → Prop)
    (construction : conveys plan house ∧ ¬ material plan ∧ material house)
    (sight : conveys wall pupil ∧ material wall ∧ ¬ material pupil)
    : (∃ x y, conveys x y ∧ ¬ material x ∧ material y) ∧ (∃ x y, conveys x y ∧ material x ∧ ¬ material y) ∧ ¬ (∀ x y, conveys x y → (material x ↔ material y)) := ⟨⟨plan,house,construction⟩,⟨wall,pupil,sight⟩,fun h => sight.2.2 ((h _ _ sight.1).mp sight.2.1)⟩

/-- ST Suppl. 86.3, ad 3 Two failures of the salamander comparison. -/
theorem surviving_for_a_time_does_not_establish_permanent_resistance_and_discord_can_offend_without_corrupting_an_organ
    (untilTime : Nat)
    (survives : Nat → Prop)
    (Kind : Type)
    (discord : Kind)
    (offends damagesOrgan : Kind → Prop)
    (interim : survives untilTime)
    (eventual : ∃ t, untilTime < t ∧ ¬ survives t)
    (hearing : offends discord ∧ ¬ damagesOrgan discord)
    : survives untilTime ∧ ¬ (∀ t, survives t) ∧ ¬ (∀ k, offends k → damagesOrgan k) := by
  obtain ⟨t,_,endurance⟩ := eventual
  exact ⟨interim,fun h => endurance (h t),fun h => hearing.2 (h _ hearing.1)⟩

/-- ST Suppl. 86.3, ad 4 A causal condition beyond intensity. -/
theorem the_absence_of_a_required_somatic_change_blocks_separation_at_every_degree_of_felt_pain
    (alters separates : Nat → Prop)
    (requiresChange : ∀ intensity, separates intensity → alters intensity)
    (equilibrium : ∀ intensity, ¬ alters intensity)
    : ¬ (∃ intensity, separates intensity) := fun ⟨n,h⟩ => equilibrium n (requiresChange n h)

/-- Supplement 86.1 co. cites Lombard IV.44.4 (SCTA pl-l4d44c4-d1e121).
    Own flesh and punishment leave retention open. The further premise of
    integral repair excludes a fever caused by weakened nature, while leaving weight. -/
theorem restoration_of_nature_excludes_a_retention_account_that_resurrection_and_punishment_alone_leave_open
    {Description Feature : Type}
    (retained repaired actual : Description) (fever weight : Feature)
    (ownFlesh punished : Description → Prop) (remains : Description → Feature → Prop)
    (weakened followsNature : Feature → Prop)
    (flesh : ownFlesh retained ∧ ownFlesh repaired)
    (sentence : punished retained ∧ punished repaired)
    (difference : remains retained fever ∧ ¬ remains repaired fever)
    (examples : weakened fever ∧ followsNature weight)
    (restoration : ∀ f, weakened f → ¬ remains actual f)
    (properties : ∀ f, followsNature f → remains actual f) :
    ¬ (∀ d, ownFlesh d → punished d → ¬ remains d fever) ∧
      (¬ remains actual fever ∧ remains actual weight) ∧ actual ≠ retained := by
  have reservation := Lombard.rising_in_ones_own_flesh_and_certainty_of_punishment_leave_a_former_bodily_defect_undetermined
    retained repaired ownFlesh punished (fun d => remains d fever) flesh sentence difference
  have verdict := an_integral_repair_can_remove_defects_of_weakened_nature_while_retaining_properties_of_natural_principles
    Feature fever weight weakened followsNature (remains actual) examples restoration properties
  refine ⟨reservation.2.2.2, ⟨verdict.1, verdict.2.1⟩, ?_⟩
  intro identity
  exact verdict.1 (identity ▸ difference.1)

end Aquinas.Supplement
