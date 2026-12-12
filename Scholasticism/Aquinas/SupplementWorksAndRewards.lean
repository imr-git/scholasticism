import Scholasticism.Aquinas.SupplementReparationAndCharity

namespace Aquinas.Supplement

/-- ST Suppl. 14.3. Dating the fruits of conversion (objection 1). -/
theorem reckoning_a_work_done_before_conversion_requires_retrospective_credit_on_the_objectors_reading
    (workTime conversion : Nat)
    (counted effectiveAfterConversion : Nat → Prop)
    (earlier : workTime < conversion)
    (glossReadThus : counted workTime)
    (criterion : ∀ t, t < conversion → counted t → effectiveAfterConversion t)
    : effectiveAfterConversion workTime := criterion workTime earlier glossReadThus

/-- ST Suppl. 14.3. The removal of an obstacle to baptism (objection 2). -/
theorem baptisms_deferred_effect_extends_to_satisfaction_only_under_the_analogy_proposed
    (E : Type)
    (baptism work : E)
    (becomesEffective : E → Prop)
    (samePersistence : E → E → Prop)
    (baptismal : becomesEffective baptism)
    (assumedParallel : samePersistence baptism work)
    (transfer : ∀ x y, samePersistence x y → becomesEffective x → becomesEffective y)
    : becomesEffective work := transfer baptism work assumedParallel baptismal

/-- ST Suppl. 14.3. Penance imposed at a later confession (objection 3). -/
theorem omitting_a_second_fast_entails_prior_efficacy_only_if_every_inefficacious_fast_must_be_repeated
    (E : Type)
    (fast : E)
    (mustRepeat settled : E → Prop)
    (practice : ¬ mustRepeat fast)
    (repeatRule : ∀ x, ¬ settled x → mustRepeat x)
    : ¬ ¬ settled fast := fun unsettled => practice (repeatRule fast unsettled)

/-- ST Suppl. 14.3. What it would mean to revive a work (contrary argument 1). -/
theorem a_work_that_remains_dead_does_not_acquire_the_efficacy_reserved_to_living_works
    (E : Type)
    (work : E)
    (deadWhenDone livingAfterward countsAfterward : E → Prop)
    (past : deadWhenDone work)
    (persists : ∀ x, deadWhenDone x → ¬ livingAfterward x)
    (condition : ∀ x, countsAfterward x → livingAfterward x)
    : ¬ countsAfterward work := fun h => persists work past (condition work h)

/-- ST Suppl. 14.3. An act’s originating cause (contrary argument 2). -/
theorem later_charity_cannot_supply_the_original_cause_of_a_completed_work
    (E : Type)
    (work : E)
    (fromCharity laterSatisfactory restoredCharity : E → Prop)
    (origin : ¬ fromCharity work)
    (restoration : restoredCharity work)
    (acceptance : ∀ x, laterSatisfactory x → fromCharity x)
    : restoredCharity work ∧ ¬ laterSatisfactory work := later_charity_does_not_change_the_origin_of_a_completed_work E work fromCharity laterSatisfactory restoredCharity origin restoration acceptance

/-- ST Suppl. 14.3. Three readings of the gloss (reply 1). -/
theorem a_better_present_disposition_can_warrant_a_smaller_imposed_penalty_without_retroactive_credit
    (E : Type)
    (work : E)
    (doneDuringSin preparesForGrace meritsDiscretion creditedAsPastSatisfaction : E → Prop)
    (stateAtWork : doneDuringSin work)
    (disposition : preparesForGrace work)
    (pastoralMeasure : ∀ x, preparesForGrace x → meritsDiscretion x)
    (origin : ∀ x, doneDuringSin x → ¬ creditedAsPastSatisfaction x)
    : meritsDiscretion work ∧ ¬ creditedAsPastSatisfaction work := ⟨pastoralMeasure work disposition, origin work stateAtWork⟩

/-- ST Suppl. 14.3. A sacramental character that endures (reply 2). -/
theorem the_persistence_of_the_baptismal_character_defeats_the_analogy_with_an_elapsed_satisfactory_act
    (E : Type)
    (baptism satisfaction : E)
    (leavesCharacter : E → Prop)
    (character : leavesCharacter baptism)
    (ephemeral : ¬ leavesCharacter satisfaction)
    : baptism ≠ satisfaction ∧ ¬ (∀ x y, leavesCharacter x → leavesCharacter y) := ⟨fun h => ephemeral (h ▸ character), fun h => ephemeral (h baptism satisfaction character)⟩

/-- ST Suppl. 14.3. A completed act and its remaining cost (reply 3). -/
theorem an_enduring_effect_and_an_entirely_elapsed_act_can_require_different_treatment_after_conversion
    (E : Type)
    (fast prayer : E)
    (leavesCost repeatAfterConversion : E → Prop)
    (bodilyEffect : leavesCost fast)
    (elapsed : ¬ leavesCost prayer)
    (ruleWhenCostRemains : ∀ x, leavesCost x → ¬ repeatAfterConversion x)
    (ruleWhenGone : ∀ x, ¬ leavesCost x → repeatAfterConversion x)
    : ¬ repeatAfterConversion fast ∧ repeatAfterConversion prayer := ⟨ruleWhenCostRemains fast bodilyEffect, ruleWhenGone prayer elapsed⟩

/-- ST Suppl. 14.4. From the punishment of evil to the reward of good (objection 1). -/
theorem a_universal_rule_of_punishment_yields_a_reward_rule_only_under_a_further_symmetry
    (E : Type)
    (evil good punished rewarded : E → Prop)
    (noImpunity : ∀ x, evil x → punished x)
    (symmetry : (∀ x, evil x → punished x) → (∀ x, good x → rewarded x))
    : ∀ x, good x → rewarded x := symmetry noImpunity

/-- ST Suppl. 14.4. They have received their reward (objection 2). -/
theorem calling_human_glory_a_reward_implies_strict_merit_only_if_every_reward_entails_an_entitlement
    (E : Type)
    (ostentatiousWork : E)
    (receivesReward entitles : E → Prop)
    (matthew : receivesReward ostentatiousWork)
    (disputed : ∀ x, receivesReward x → entitles x)
    : entitles ostentatiousWork := disputed ostentatiousWork matthew

/-- ST Suppl. 14.4. Disposition and the giving of good things (objection 3). -/
theorem different_dispositions_can_support_different_fitting_gifts_without_yet_proving_entitlement
    (E : Type)
    (active inactive : E)
    (disposition fittingGift : E → Nat)
    (better : disposition inactive < disposition active)
    (fit : ∀ x y, disposition x < disposition y → fittingGift x < fittingGift y)
    : fittingGift inactive < fittingGift active := fit inactive active better

/-- ST Suppl. 14.4. Daily bread and a strict claim (contrary argument 1). -/
theorem failure_of_worthiness_even_for_bread_rebuts_a_claim_to_every_temporal_good
    (E : Type)
    (bread : E)
    (temporal rightlyClaimed : E → Prop)
    (dailyGood : temporal bread)
    (augustine : ¬ rightlyClaimed bread)
    : ¬ (∀ x, temporal x → rightlyClaimed x) := fun h => augustine (h bread dailyGood)

/-- ST Suppl. 14.4. Being nothing in the spiritual order (contrary argument 2). -/
theorem the_lack_of_spiritual_life_excludes_strict_merit_on_the_contrarys_reading_of_paul
    (E : Type)
    (agent : E)
    (hasCharity spiritualLife canMerit : E → Prop)
    (loveless : ¬ hasCharity agent)
    (paul : ∀ x, spiritualLife x → hasCharity x)
    (meritRequiresLife : ∀ x, canMerit x → spiritualLife x)
    : ¬ canMerit agent := fun h => loveless (paul agent (meritRequiresLife agent h))

/-- ST Suppl. 14.4. Prior gifts and the asymmetry of wrongdoing (reply 1). -/
theorem a_good_work_with_no_strict_credit_and_an_evil_work_with_a_due_penalty_disprove_the_suggested_symmetry
    (E : Type)
    (goodWork offense : E)
    (good evil earnsReward incursPunishment : E → Prop)
    (goodness : good goodWork)
    (noEntitlement : ¬ earnsReward goodWork)
    (fault : evil offense)
    (liability : incursPunishment offense)
    : (∃ x, evil x ∧ incursPunishment x) ∧ ¬ (∀ x, good x → earnsReward x) := ⟨⟨offense, fault, liability⟩, fun h => noEntitlement (h goodWork goodness)⟩

/-- ST Suppl. 14.4. Two senses of merit (reply 2). -/
theorem a_good_work_can_support_fitting_recognition_without_entitling_its_agent_to_a_reward
    (E : Type)
    (work : E)
    (fitting strictMerit charity : E → Prop)
    (congruity : fitting work)
    (lack : ¬ charity work)
    (entitlement : ∀ x, strictMerit x → charity x)
    : fitting work ∧ ¬ strictMerit work := a_habit_of_good_acts_can_grow_without_strict_merit E work fitting strictMerit charity congruity lack entitlement

/-- ST Suppl. 14.5. An unchanged measure of guilt (objection 1). -/
theorem equal_guilt_yields_equal_intensity_of_punishment_under_the_assumed_measure
    (E : Type)
    (before after : E)
    (guilt penalty : E → Nat)
    (unchanged : guilt before = guilt after)
    (measure : ∀ x y, guilt x = guilt y → penalty x = penalty y)
    : penalty before = penalty after := measure before after unchanged

/-- ST Suppl. 14.5. Finite intensity and repeated subtraction (objection 2). -/
theorem a_fixed_positive_reduction_repeatable_as_often_as_the_initial_finite_intensity_would_exhaust_it
    (initialIntensity : Nat)
    (positivePermanentPenalty : Nat → Prop)
    (permanence : ∀ n, positivePermanentPenalty n → 0 < n)
    : ¬ positivePermanentPenalty (initialIntensity - initialIntensity) := by
  intro h
  have hz := permanence _ h
  simp at hz

/-- ST Suppl. 14.5. A comparison with the Church’s suffrages (objection 3). -/
theorem the_failure_of_suffrages_for_the_damned_reaches_lesser_works_under_a_monotonicity_assumption
    (E : Type)
    (suffrage work : E)
    (atLeastAsEffective : E → E → Prop)
    (relieves : E → Prop)
    (superiority : atLeastAsEffective suffrage work)
    (augustine : ¬ relieves suffrage)
    (comparison : ∀ x y, atLeastAsEffective x y → relieves y → relieves x)
    : ¬ relieves work := fun h => augustine (comparison suffrage work superiority h)

/-- ST Suppl. 14.5. The alternative in the Enchiridion (contrary argument 1). -/
theorem excluding_full_release_from_an_augustinian_alternative_leaves_greater_tolerability
    (E : Type)
    (caseAtIssue : E)
    (fullRelease moreTolerable : E → Prop)
    (augustinianAlternative : fullRelease caseAtIssue ∨ moreTolerable caseAtIssue)
    (noRelease : ¬ fullRelease caseAtIssue)
    : moreTolerable caseAtIssue := augustinianAlternative.resolve_left noRelease

/-- ST Suppl. 14.5. Avoidance of an additional punishment (contrary argument 2). -/
theorem good_action_that_prevents_an_offense_prevents_the_corresponding_new_liability
    (E : Type)
    (act : E)
    (avoidsWrong avertsAddedDebt : E → Prop)
    (prevention : avoidsWrong act)
    (connection : ∀ x, avoidsWrong x → avertsAddedDebt x)
    : avertsAddedDebt act := connection act prevention

end Aquinas.Supplement
