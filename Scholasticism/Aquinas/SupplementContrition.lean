import Scholasticism.Aquinas.Contrition

namespace Aquinas.Supplement

/-- ST Suppl. 2.1. Fault and punishment as objects of sorrow. -/
theorem sorrow_for_punishment_can_lack_the_object_of_contrition
    (E : Type)
    (penalty : E)
    (suffered sorrowsOver selfWilledFault contriteAbout : E → Prop)
    (pain : suffered penalty)
    (response : ∀ x, suffered x → sorrowsOver x)
    (distinct : ¬ selfWilledFault penalty)
    (object : ∀ x, contriteAbout x → selfWilledFault x)
    : sorrowsOver penalty ∧ ¬ contriteAbout penalty := ⟨response penalty pain, fun h => distinct (object penalty h)⟩

/-- ST Suppl. 2.2. Original sin and one’s own earlier will. -/
theorem inherited_fault_and_personal_contrition_have_different_origins
    (E : Type)
    (inherited : E)
    (personallyIntroduced regretted strictContrition : E → Prop)
    (origin : ¬ personallyIntroduced inherited)
    (sorrow : regretted inherited)
    (ownWill : ∀ x, strictContrition x → personallyIntroduced x)
    : regretted inherited ∧ ¬ strictContrition inherited := ⟨sorrow, fun h => origin (ownWill inherited h)⟩

/-- ST Suppl. 2.3. Actual fault and the will’s resistance. -/
theorem the_cure_of_each_actual_fault_requires_reversal_of_its_resistance
    (E : Type)
    (actualFault resistsLaw cured willReversed : E → Prop)
    (hardness : ∀ f, actualFault f → resistsLaw f)
    (remedy : ∀ f, resistsLaw f → cured f → willReversed f)
    : ∀ f, actualFault f → cured f → willReversed f := fun f fault healed => remedy f (hardness f fault) healed

/-- ST Suppl. 2.4. The past object and future caution. -/
theorem contrition_and_prudent_precaution_have_different_temporal_objects
    (E : Type)
    (past future : E)
    (committed prospective eligibleForContrition objectOfCaution : E → Prop)
    (deed : committed past)
    (openFuture : prospective future)
    (eligible : ∀ x, eligibleForContrition x → committed x)
    (notYet : ∀ x, prospective x → ¬ committed x)
    (caution : ∀ x, prospective x → objectOfCaution x)
    : committed past ∧ objectOfCaution future ∧ ¬ eligibleForContrition future := ⟨deed, caution future openFuture, fun h => notYet future openFuture (eligible future h)⟩

/-- ST Suppl. 2.5. Another person’s fault. -/
theorem contrition_reverses_the_resistance_of_the_same_agent
    (E F : Type)
    (actor other : E)
    (fault : F)
    (authoredBy : F → E)
    (contriteFor : E → F → Prop)
    (distinct : other ≠ actor)
    (past : authoredBy fault = actor)
    (sameSubject : ∀ p f, contriteFor p f → authoredBy f = p)
    : ¬ contriteFor other fault := fun h => distinct ((sameSubject other fault h).symm.trans past)

/-- ST Suppl. 2.6. Particular examination and one consummating act. -/
theorem one_formed_act_can_include_the_preceding_particular_dispositions
    (E F : Type)
    (finalAct : F)
    (remembered considered : E → Prop)
    (includedIn : E → F → Prop)
    (attention : ∀ f, remembered f → considered f)
    (completion : ∀ f, considered f → includedIn f finalAct)
    : ∀ f, remembered f → includedIn f finalAct := fun f recall => completion f (attention f recall)

/-- ST Suppl. 3.1. The will’s estimate and the intensity of feeling. -/
theorem priority_in_rational_displeasure_does_not_measure_sensible_intensity
    (E F : Type)
    (offense wound : E)
    (evaluation passion : E → F)
    (exceeds : F → F → Prop)
    (priority : exceeds (evaluation offense) (evaluation wound))
    (sensible : ¬ exceeds (passion offense) (passion wound))
    : ¬ (∀ x y, exceeds (evaluation x) (evaluation y) → exceeds (passion x) (passion y)) := fun transfer => sensible (transfer offense wound priority)

/-- ST Suppl. 3.2. How a sorrow can be excessive. -/
theorem sensible_affliction_has_a_measure_in_the_preservation_of_the_subject
    (E : Type)
    (degree : E)
    (impairsDuties suitableSensibleMeasure safeguardsDuties : E → Prop)
    (excess : impairsDuties degree)
    (sufficiency : ∀ d, suitableSensibleMeasure d → safeguardsDuties d)
    (obstruction : ∀ d, impairsDuties d → ¬ safeguardsDuties d)
    : ¬ suitableSensibleMeasure degree := fun h => obstruction degree excess (sufficiency degree h)

/-- ST Suppl. 3.3. Greater fault and greater rational displeasure. -/
theorem rational_detestation_can_preserve_a_difference_among_faults
    (E F : Type)
    (graver lesser : E)
    (bitterness : E → F)
    (moreGrievous : E → E → Prop)
    (greater : F → F → Prop)
    (comparison : moreGrievous graver lesser)
    (measuredJudgment : ∀ x y, moreGrievous x y → greater (bitterness x) (bitterness y))
    (strict : ∀ d, ¬ greater d d)
    : bitterness graver ≠ bitterness lesser := fun same => strict (bitterness lesser) (same ▸ measuredJudgment graver lesser comparison)

/-- ST Suppl. 4.1. The lasting disposition toward a past fault. -/
theorem remitted_guilt_is_compatible_with_lasting_detestation
    (E : Type)
    (deed : E)
    (remitted timeLost continuesToReject : E → Prop)
    (pardon : remitted deed)
    (loss : timeLost deed)
    (reason : ∀ x, timeLost x → continuesToReject x)
    : remitted deed ∧ continuesToReject deed := ⟨pardon, reason deed loss⟩

/-- ST Suppl. 4.2. The duration of an exercise of sorrow. -/
theorem another_present_duty_can_limit_continued_exercise_of_sorrow
    (E : Type)
    (occasion : E)
    (moreUrgentDuty precludesContinuedSorrow oughtToContinue : E → Prop)
    (priority : moreUrgentDuty occasion)
    (competition : ∀ t, moreUrgentDuty t → precludesContinuedSorrow t)
    (measure : ∀ t, precludesContinuedSorrow t → ¬ oughtToContinue t)
    : ¬ oughtToContinue occasion := measure occasion (competition occasion priority)

/-- ST Suppl. 4.3. Conditions for contrition after death. -/
theorem grace_in_purgatorial_sorrow_does_not_establish_further_merit
    (E : Type)
    (purgatorial : E)
    (sorrow grace merit stateOfMerit : E → Prop)
    (pain : sorrow purgatorial)
    (charity : grace purgatorial)
    (endOfWay : ¬ stateOfMerit purgatorial)
    (condition : ∀ x, merit x → stateOfMerit x)
    : sorrow purgatorial ∧ grace purgatorial ∧ ¬ merit purgatorial := ⟨pain, charity, fun h => endOfWay (condition purgatorial h)⟩

/-- ST Suppl. 5.1. Two causal roles of contrition. -/
theorem disposition_of_the_recipient_differs_from_the_sacramental_instrument
    (E : Type)
    (contrition : E)
    (preparesRecipient sacramentalPart materialCause instrument : E → Prop)
    (disposition : preparesRecipient contrition)
    (part : sacramentalPart contrition)
    (material : ∀ x, preparesRecipient x → materialCause x)
    (efficient : ∀ x, sacramentalPart x → instrument x)
    : materialCause contrition ∧ instrument contrition := ⟨material contrition disposition, efficient contrition part⟩

/-- ST Suppl. 5.2. How far the effects of contrition can extend. -/
theorem complete_remission_of_penalty_is_possible_under_sufficient_charity
    (E : Type)
    (occasion : E)
    (intenseCharity guiltRemitted penaltyRemitted : E → Prop)
    (possibility : intenseCharity occasion)
    (guilt : ∀ x, intenseCharity x → guiltRemitted x)
    (fuller : ∀ x, intenseCharity x → penaltyRemitted x)
    : ∃ x, guiltRemitted x ∧ penaltyRemitted x := ⟨occasion, guilt occasion possibility, fuller occasion possibility⟩

/-- ST Suppl. 5.3. The lower limit for the relevant kind of sorrow. -/
theorem weak_sensible_sorrow_can_accompany_sufficient_rational_contrition
    (E : Type)
    (act : E)
    (rationallySufficient slightPassion genuine removesGuilt : E → Prop)
    (will : rationallySufficient act)
    (feeling : slightPassion act)
    (essence : ∀ x, rationallySufficient x → genuine x)
    (effect : ∀ x, genuine x → removesGuilt x)
    : slightPassion act ∧ removesGuilt act := ⟨feeling, effect act (essence act will)⟩

end Aquinas.Supplement
