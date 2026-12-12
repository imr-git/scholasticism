import Scholasticism.Aquinas.SupplementChoiceAndGraveFear

namespace Aquinas.Supplement

/-- ST Suppl. 47.4. Unrequited love and a union (objection 1). -/
theorem one_sided_love_supports_a_one_sided_bond_only_if_the_signified_union_requires_no_reciprocal_response
    (E : Type)
    (first second : E)
    (loves bonded : E → E → Prop)
    (asymmetry : loves first second ∧ ¬ loves second first)
    (transfer : ∀ x y, loves x y → bonded x y)
    : bonded first second ∧ ¬ loves second first := ⟨transfer first second asymmetry.1, asymmetry.2⟩

/-- ST Suppl. 47.4. The time at which a reciprocal bond arises (objection 2). -/
theorem a_later_marriage_implies_an_earlier_unilateral_bond_only_if_the_earlier_consent_cannot_remain_effective_until_a_later_free_assent
    (E : Type)
    (first : E)
    (laterBond wasBoundEarlier continuedAssent : E → Prop)
    (eventual : laterBond first)
    (alternatives : ∀ x, laterBond x → wasBoundEarlier x ∨ continuedAssent x)
    (excludedAlternative : ¬ continuedAssent first)
    : wasBoundEarlier first := (alternatives first eventual).elim id (fun h => False.elim (excludedAlternative h))

/-- ST Suppl. 47.4. A reciprocal relation (contrary argument 1). -/
theorem symmetry_of_spousal_status_transfers_an_impediment_at_either_term_to_its_reciprocal
    (E : Type)
    (first second : E)
    (spouseOf : E → E → Prop)
    (equalRelation : ∀ x y, spouseOf x y ↔ spouseOf y x)
    (impediment : ¬ spouseOf second first)
    : ¬ spouseOf first second := fun h => impediment ((equalRelation first second).mp h)

/-- ST Suppl. 47.4. Friendship requires love returned (reply 1). -/
theorem a_person_can_love_without_friendship_when_the_other_does_not_return_the_love
    (E : Type)
    (first second : E)
    (loves friends : E → E → Prop)
    (unreturned : loves first second ∧ ¬ loves second first)
    (friendship : ∀ x y, friends x y → loves y x)
    : loves first second ∧ ¬ friends first second := ⟨unreturned.1, fun h => unreturned.2 (friendship first second h)⟩

/-- ST Suppl. 47.4. Later assent and persistence (reply 2). -/
theorem later_free_assent_works_only_if_the_other_consent_still_stands_at_that_moment
    (E : Type)
    (laterTime : E)
    (newlyFree formerStillAssents validBond : E → Prop)
    (newAssent : newlyFree laterTime)
    (constitution : ∀ t, validBond t ↔ newlyFree t ∧ formerStillAssents t)
    : validBond laterTime ↔ formerStillAssents laterTime := ⟨fun h => ((constitution laterTime).mp h).2, fun h => (constitution laterTime).mpr ⟨newAssent, h⟩⟩

/-- ST Suppl. 47.5. Conditional expression and unqualified assertion (objection 1). -/
theorem all_conditions_would_block_present_consent_if_valid_words_had_to_exclude_every_conditional_expression
    (E : Type)
    (words : E)
    (conditional unqualified valid : E → Prop)
    (condition : conditional words)
    (opposed : ∀ x, conditional x → ¬ unqualified x)
    (requirement : ∀ x, valid x → unqualified x)
    : ¬ valid words := fun h => opposed words condition (requirement words h)

/-- ST Suppl. 47.5. Certainty and conditions (objection 2). -/
theorem uncertainty_excludes_a_bond_only_when_the_condition_actually_leaves_the_undertaking_undetermined
    (E : Type)
    (consent : E)
    (underCondition uncertain sufficient : E → Prop)
    (qualification : underCondition consent)
    (blanket : ∀ x, underCondition x → uncertain x)
    (certainty : ∀ x, sufficient x → ¬ uncertain x)
    : ¬ sufficient consent := fun h => certainty consent h (blanket consent qualification)

/-- ST Suppl. 47.5. An analogy with other contracts (contrary argument 1). -/
theorem an_operative_condition_in_another_contract_supports_the_possibility_of_conditioned_obligation
    (E : Type)
    (contract : E)
    (conditioned fulfilled effective : E → Prop)
    (caseOfContract : conditioned contract ∧ fulfilled contract)
    (contractRule : ∀ x, conditioned x → fulfilled x → effective x)
    : ∃ x, conditioned x ∧ effective x := ⟨contract, caseOfContract.1, contractRule contract caseOfContract.1 caseOfContract.2⟩

inductive MarriageConditionInTime where
  | presentCompatible | presentAgainstGoods | futureNecessary | futureContingent
  deriving DecidableEq

def conditionMakesPresentBond (c : MarriageConditionInTime) (fulfilled : Bool) : Bool :=
  match c with
  | .presentCompatible => fulfilled
  | .presentAgainstGoods | .futureContingent => false
  | .futureNecessary => true

theorem a_present_condition_a_future_necessity_and_a_future_contingency_have_different_effects_on_present_consent
    (c : MarriageConditionInTime) (fulfilled : Bool) :
    (conditionMakesPresentBond c fulfilled = true ↔
      (c = .presentCompatible ∧ fulfilled = true) ∨ c = .futureNecessary) ∧
    (conditionMakesPresentBond c true ≠ conditionMakesPresentBond c false ↔ c = .presentCompatible) := by
  cases c <;> cases fulfilled <;> decide

/-- ST Suppl. 47.6. The scope of all things in Colossians (objection 1). -/
theorem an_unrestricted_reading_of_colossians_would_extend_parental_commands_to_the_childs_choice_to_marry
    (E : Type)
    (marriage : E)
    (parentCommands mustObey : E → Prop)
    (particular : parentCommands marriage)
    (allThings : ∀ x, parentCommands x → mustObey x)
    : mustObey marriage := allThings marriage particular

/-- ST Suppl. 47.6. Isaac’s command to Jacob (objection 2). -/
theorem isaacs_instruction_would_establish_unrestricted_parental_authority_only_if_every_such_command_were_independent_of_other_reasons
    (E : Type)
    (isaacsCommand : E)
    (authoritative independentPower : E → Prop)
    (genesis : authoritative isaacsCommand)
    (reading : ∀ x, authoritative x → independentPower x)
    : independentPower isaacsCommand := reading isaacsCommand genesis

/-- ST Suppl. 47.6. Parents promising a future marriage (objection 3). -/
theorem a_parents_oath_would_establish_power_to_compel_only_if_it_unconditionally_guaranteed_the_childs_performance
    (E : Type)
    (parent : E)
    (swears unconditionalGuarantee canCompel : E → Prop)
    (oath : swears parent)
    (unrestricted : ∀ x, swears x → unconditionalGuarantee x)
    (rule : ∀ x, unconditionalGuarantee x → canCompel x)
    : canCompel parent := rule parent (unrestricted parent oath)

/-- ST Suppl. 47.6. The analogy with the ecclesial father (objection 4). -/
theorem a_bishops_public_office_establishes_parental_power_over_marriage_only_if_spiritual_and_bodily_parenthood_carry_the_same_authority
    (E : Type)
    (pope parent : E)
    (canRequireOffice canRequireMarriage : E → Prop)
    (ecclesialCase : canRequireOffice pope)
    (assertedParallel : ∀ x y, canRequireOffice x → canRequireMarriage y)
    : canRequireMarriage parent := assertedParallel pope parent ecclesialCase

/-- ST Suppl. 47.6. The alternative vocation (contrary argument 1). -/
theorem a_lawful_choice_of_religious_life_against_a_paternal_marriage_command_is_a_counterexample_to_unqualified_obedience
    (E : Type)
    (child : E)
    (commandedToMarry freeToEnterReligion : E → Prop)
    (universalDuty : Prop)
    (command : commandedToMarry child)
    (vocation : freeToEnterReligion child)
    (contradiction : universalDuty → ∀ x, commandedToMarry x → ¬ freeToEnterReligion x)
    : ¬ universalDuty := fun h => contradiction h child command vocation

/-- ST Suppl. 47.6. The limits of arrangements made by parents (contrary argument 2). -/
theorem an_unratified_parental_betrothal_under_the_cited_law_counts_against_an_unrestricted_power_to_bind_children
    (E : Type)
    (agreement : E)
    (madeByParents childAssented binding : E → Prop)
    (unlimitedPower : Prop)
    (arrangement : madeByParents agreement ∧ ¬ childAssented agreement)
    (law : ∀ x, binding x → childAssented x)
    (consequence : unlimitedPower → ∀ x, madeByParents x → binding x)
    : ¬ unlimitedPower := fun h => arrangement.2 (law agreement (consequence h agreement arrangement.1))

/-- ST Suppl. 47.6. The child’s own sphere (reply 1). -/
theorem equal_personal_freedom_in_a_matter_excludes_a_duty_grounded_only_in_a_parents_superior_control
    (E : Type)
    (marriage : E)
    (personallyFree parentControls commandAloneBinds : E → Prop)
    (scope : personallyFree marriage)
    (exclusion : ∀ x, personallyFree x → ¬ parentControls x)
    (required : ∀ x, commandAloneBinds x → parentControls x)
    : ¬ commandAloneBinds marriage := fun h => exclusion marriage scope (required marriage h)

/-- ST Suppl. 47.6. The particular command in Genesis (reply 2). -/
theorem a_command_restating_an_independent_obligation_does_not_require_a_power_to_create_that_obligation
    (E : Type)
    (jacob : E)
    (independentlyBound commanded boundByPriorReason : E → Prop)
    (scripturalReading : independentlyBound jacob ∧ commanded jacob)
    (priorGround : ∀ x, independentlyBound x → boundByPriorReason x)
    : commanded jacob ∧ boundByPriorReason jacob := ⟨scripturalReading.2, priorGround jacob scripturalReading.1⟩

/-- ST Suppl. 47.6. The condition understood in the parental oath (reply 3). -/
theorem a_parents_conditional_undertaking_can_require_good_faith_encouragement_while_leaving_performance_dependent_on_the_childs_will
    (E : Type)
    (family : E)
    (parentsSwear childWills promisedPerformance parentsOweEffort : E → Prop)
    (oath : parentsSwear family)
    (noAssent : ¬ childWills family)
    (condition : ∀ x, promisedPerformance x → childWills x)
    (goodFaith : ∀ x, parentsSwear x → parentsOweEffort x)
    : parentsOweEffort family ∧ ¬ promisedPerformance family := ⟨goodFaith family oath, fun h => noAssent (condition family h)⟩

/-- ST Suppl. 47.6. Why the analogy of episcopal appointment fails (reply 4). -/
theorem the_public_stewardship_of_an_ecclesial_office_and_the_personal_marital_obligation_have_different_grounds_for_authority
    (E : Type)
    (episcopacy marriage : E)
    (publicStewardship personalBodilyObligation : E → Prop)
    (institutions : publicStewardship episcopacy ∧ ¬ personalBodilyObligation episcopacy)
    (personalBond : personalBodilyObligation marriage)
    : (∃ x, publicStewardship x ∧ ¬ personalBodilyObligation x) ∧ episcopacy ≠ marriage := ⟨⟨episcopacy, institutions⟩, fun eq => institutions.2 (eq.symm ▸ personalBond)⟩

end Aquinas.Supplement
