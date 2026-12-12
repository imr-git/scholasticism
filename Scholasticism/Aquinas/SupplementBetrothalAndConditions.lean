import Scholasticism.Aquinas.SupplementMarriageGraceAndPerfection

namespace Aquinas.Supplement

/-- ST Suppl. 43.1. Isidore on pledging and sponsors (objection 1). -/
theorem the_etymology_from_sureties_excludes_a_simple_promise_only_if_the_name_denotes_a_required_part
    (E : Type)
    (barePromise : E)
    (involvesSurety betrothal : E → Prop)
    (bare : ¬ involvesSurety barePromise)
    (restrictiveMeaning : ∀ x, betrothal x → involvesSurety x)
    : ¬ betrothal barePromise := fun h => bare (restrictiveMeaning barePromise h)

/-- ST Suppl. 43.1. Enforcing an undertaking (objection 2). -/
theorem the_absence_of_judicial_compulsion_defeats_promissory_character_only_if_every_promise_is_enforced_that_way
    (E : Type)
    (betrothal : E)
    (promise enforcedByCourt : E → Prop)
    (practice : ¬ enforcedByCourt betrothal)
    (universalEnforcement : ∀ x, promise x → enforcedByCourt x)
    : ¬ promise betrothal := fun h => practice (universalEnforcement betrothal h)

/-- ST Suppl. 43.1. Oaths and earnest money (objection 3). -/
theorem additional_security_excludes_definition_as_promise_only_if_the_definition_forbids_every_confirmation
    (E : Type)
    (swornBetrothal : E)
    (hasConfirmation simplyPromise : E → Prop)
    (oathOrEarnest : hasConfirmation swornBetrothal)
    (exclusive : ∀ x, simplyPromise x → ¬ hasConfirmation x)
    : ¬ simplyPromise swornBetrothal := fun h => exclusive swornBetrothal h oathOrEarnest

/-- ST Suppl. 43.1. Conditions and freedom (objection 4). -/
theorem a_condition_on_a_betrothal_rules_out_a_free_future_marriage_only_if_every_condition_impairs_free_consent
    (E : Type)
    (undertaking : E)
    (conditional freePromiseOfMarriage : E → Prop)
    (exampleOfCondition : conditional undertaking)
    (incompatibility : ∀ x, freePromiseOfMarriage x → ¬ conditional x)
    : ¬ freePromiseOfMarriage undertaking := fun h => incompatibility undertaking h exampleOfCondition

/-- ST Suppl. 43.1. James on speaking about the future (objection 5). -/
theorem jamess_critique_would_exclude_betrothal_if_every_statement_about_a_future_act_were_blameworthy
    (E : Type)
    (promise : E)
    (concernsFuture blameworthy fittingToSacrament : E → Prop)
    (future : concernsFuture promise)
    (blanketReading : ∀ x, concernsFuture x → blameworthy x)
    (standard : ∀ x, fittingToSacrament x → ¬ blameworthy x)
    : ¬ fittingToSacrament promise := fun h => standard promise h (blanketReading promise future)

/-- ST Suppl. 43.1. Use of the title after marriage (objection 6). -/
theorem use_of_one_title_after_a_present_marriage_challenges_a_future_only_definition_if_the_title_has_one_sense
    (E : Type)
    (alreadyMarried : E)
    (calledBetrothed stillPromisesUnion : E → Prop)
    (usualName : calledBetrothed alreadyMarried)
    (presentBond : ¬ stillPromisesUnion alreadyMarried)
    : ¬ (∀ x, calledBetrothed x → stillPromisesUnion x) := fun h => presentBond (h alreadyMarried usualName)

inductive BetrothalCondition where
  | unconditional | lawful | againstMarriageGoods | unrelatedWrong
  deriving DecidableEq

inductive BetrothalDisposition where
  | stands | dependsUnfulfilled | void | standsAfterRemoval
  deriving DecidableEq

def assessBetrothalCondition (condition : BetrothalCondition) (fulfilled : Bool) : BetrothalDisposition :=
  match condition with
  | .unconditional => .stands
  | .lawful => if fulfilled then .stands else .dependsUnfulfilled
  | .againstMarriageGoods => .void
  | .unrelatedWrong => .standsAfterRemoval

theorem the_condition_model_distinguishes_lawful_dependence_void_betrothal_and_a_promise_purged_of_an_unrelated_wrong
    (condition : BetrothalCondition) (fulfilled : Bool) :
    (assessBetrothalCondition condition fulfilled = .void ↔ condition = .againstMarriageGoods) ∧
    (assessBetrothalCondition condition fulfilled = .standsAfterRemoval ↔ condition = .unrelatedWrong) ∧
    (assessBetrothalCondition condition true ≠ assessBetrothalCondition condition false ↔ condition = .lawful) := by
  cases condition <;> cases fulfilled <;> decide

/-- ST Suppl. 43.1. A name taken from a more complete form (reply 1). -/
theorem confirmation_by_sureties_presupposes_a_promise_without_being_identical_with_the_promise
    (E : Type)
    (guaranty promise : E)
    (confirms : E → E → Prop)
    (underlyingPromise : E → Prop)
    (surety : confirms guaranty promise)
    (dependence : ∀ x y, confirms x y → underlyingPromise y)
    (distinctThings : guaranty ≠ promise)
    : underlyingPromise promise ∧ guaranty ≠ promise := ⟨dependence guaranty promise surety, distinctThings⟩

/-- ST Suppl. 43.1. Obligation and two forums (reply 2). -/
theorem penitential_accountability_for_breaking_a_promise_does_not_entail_contentious_compulsion_to_perform_a_marriage
    (E : Type)
    (caseAtIssue : E)
    (brokenWithoutImpediment accountable compelledInCourt : E → Prop)
    (breach : brokenWithoutImpediment caseAtIssue)
    (moralRule : ∀ x, brokenWithoutImpediment x → accountable x)
    (forum : ¬ compelledInCourt caseAtIssue)
    : accountable caseAtIssue ∧ ¬ compelledInCourt caseAtIssue := ⟨moralRule caseAtIssue breach, forum⟩

/-- ST Suppl. 43.1. Things added to secure the same promise (reply 3). -/
theorem earnest_and_an_oath_may_strengthen_the_same_promise_while_leaving_its_promissory_object_fixed
    (E F : Type)
    (oath earnest : E)
    (futureMarriage : F)
    (confirms : E → F → Prop)
    (promised : F → Prop)
    (additions : confirms oath futureMarriage ∧ confirms earnest futureMarriage)
    (priorUndertaking : ∀ x y, confirms x y → promised y)
    : promised futureMarriage ∧ (∃ y, confirms oath y ∧ confirms earnest y) := ⟨priorUndertaking oath futureMarriage additions.1, ⟨futureMarriage, additions⟩⟩

/-- ST Suppl. 43.1. Money as dowry or penalty (reply 4). -/
theorem promising_a_dowry_and_exacting_a_penalty_for_refusal_have_distinct_consequences_for_free_consent
    (E : Type)
    (dowry penalty : E)
    (transfersProperty burdensRefusal compatibleWithFreedom : E → Prop)
    (payment : transfersProperty dowry ∧ ¬ burdensRefusal dowry)
    (threat : burdensRefusal penalty)
    (legitimatePurpose : ∀ x, transfersProperty x → ¬ burdensRefusal x → compatibleWithFreedom x)
    (coercion : ∀ x, burdensRefusal x → ¬ compatibleWithFreedom x)
    : compatibleWithFreedom dowry ∧ ¬ compatibleWithFreedom penalty := ⟨legitimatePurpose dowry payment.1 payment.2, coercion penalty threat⟩

/-- ST Suppl. 43.1. James’s implied condition (reply 5). -/
theorem a_future_promise_which_defers_to_divine_will_can_escape_the_charge_of_presumption
    (E : Type)
    (promise : E)
    (concernsFuture presumesLife defersToDivineWill : E → Prop)
    (undertaking : concernsFuture promise)
    (condition : defersToDivineWill promise)
    (restraint : ∀ p, defersToDivineWill p → ¬ presumesLife p)
    : ¬ (∀ p, concernsFuture p → presumesLife p) := fun h => restraint promise condition (h promise undertaking)

/-- ST Suppl. 43.1. A promise of union and a promise of its act (reply 6). -/
theorem a_present_union_may_leave_a_future_operation_to_be_promised_without_leaving_the_union_itself_future
    (E : Type)
    (couple : E)
    (presentUnion futureOperation stillPromisesUnion : E → Prop)
    (present : presentUnion couple)
    (laterExercise : futureOperation couple)
    (constituted : ∀ x, presentUnion x → ¬ stillPromisesUnion x)
    : futureOperation couple ∧ ¬ stillPromisesUnion couple := ⟨laterExercise, constituted couple present⟩

end Aquinas.Supplement
