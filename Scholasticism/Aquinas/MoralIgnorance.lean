import Scholasticism.Aquinas.MoralSinCauses

namespace Aquinas.MoralIgnorance

/-- I-II.76.1. If recognition would not have restrained the agent, lack of recognition did not remove an effective restraint. -/
theorem concomitant_ignorance_does_not_explain_the_choice
    {A : Type}
    (stillActsIfKnows knowledgeWouldPrevent ignoranceCauses : A → Prop)
    (a : A)
    (resolution : stillActsIfKnows a)
    (contrast : ∀ x, stillActsIfKnows x → ¬ knowledgeWouldPrevent x)
    (causalTest : ∀ x, ignoranceCauses x → knowledgeWouldPrevent x) :
    ¬ ignoranceCauses a := fun h => contrast a resolution (causalTest a h)

/-- I-II.76.2. Failure to acquire knowledge presupposes both a duty and a capacity before it can be imputed as negligent. -/
theorem invincible_ignorance_is_not_negligence
    {A : Type}
    (invincible canLearn duty negligent : A → Prop)
    (a : A)
    (limit : invincible a)
    (ability : ∀ x, invincible x → ¬ canLearn x)
    (responsibility : ∀ x, negligent x → duty x ∧ canLearn x) :
    ¬ negligent a := fun h => ability a limit (responsibility a h).2

/-- I-II.76.3. Ignorance that wholly removes voluntariness excuses the act through the established condition of imputation. -/
theorem involuntary_causal_ignorance_can_excuse_entirely
    {A : Type}
    (causalInvoluntaryIgnorance whollyInvoluntary voluntary culpable : A → Prop)
    (a : A)
    (defect : causalInvoluntaryIgnorance a)
    (ignorance : ∀ x, causalInvoluntaryIgnorance x → whollyInvoluntary x)
    (control : ∀ x, whollyInvoluntary x → ¬ voluntary x)
    (imputation : ∀ x, culpable x → voluntary x) :
    ¬ culpable a := Aquinas.MoralSinGravity.complete_involuntariness_excludes_sin culpable voluntary whollyInvoluntary a (ignorance a defect) control imputation

/-- I-II.76.4. Deliberately avoiding knowledge to act more freely fails the condition for mitigation through ignorance. -/
theorem sought_ignorance_does_not_mitigate_as_an_involuntary_defect
    {A : Type}
    (choosesIgnorance diminishedWill mitigatedByIgnorance : A → Prop)
    (a : A)
    (intention : choosesIgnorance a)
    (evasion : ∀ x, choosesIgnorance x → ¬ diminishedWill x)
    (ruleOfImputation : ∀ x, mitigatedByIgnorance x → diminishedWill x) :
    ¬ mitigatedByIgnorance a := fun h => evasion a intention (ruleOfImputation a h)

end Aquinas.MoralIgnorance
