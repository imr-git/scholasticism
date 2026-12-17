import Scholasticism.Aquinas.SupplementFreedomConditionsAndAuthority

namespace Aquinas.Supplement

/-- ST Suppl. 48.1. What conflicts with a vow of virginity? (objection 1). -/
theorem opposition_to_a_vow_proves_explicit_intention_of_an_act_only_if_granting_the_capacity_cannot_itself_conflict_with_the_vow
    (E : Type)
    (desiredMarriage : E)
    (conflictsWithVow explicitlyIntendsAct grantsContraryPower : E → Prop)
    (jerome : conflictsWithVow desiredMarriage)
    (candidates : ∀ x, conflictsWithVow x → explicitlyIntendsAct x ∨ grantsContraryPower x)
    (restriction : ¬ grantsContraryPower desiredMarriage)
    : explicitlyIntendsAct desiredMarriage := (candidates desiredMarriage jerome).elim id (fun h => False.elim (restriction h))

/-- ST Suppl. 48.1. The comparison with siblings (objection 2). -/
theorem concluding_that_intercourse_is_the_only_distinguishing_object_requires_excluding_a_distinct_marital_capacity
    (E : Type)
    (physicalAct : E)
    (forbiddenBetweenSiblings objectOfMaritalConsent : E → Prop)
    (distinguishingCondition : ∀ x, objectOfMaritalConsent x → forbiddenBetweenSiblings x)
    (exclusivity : ∀ x, forbiddenBetweenSiblings x → x = physicalAct)
    : ∀ x, objectOfMaritalConsent x → x = physicalAct := fun x h => exclusivity x (distinguishingCondition x h)

/-- ST Suppl. 48.1. An express condition excluding the act (objection 3). -/
theorem the_failure_of_a_condition_excluding_intercourse_would_imply_an_explicit_act_intention_only_if_the_condition_left_the_marital_capacity_intact
    (E : Type)
    (condition : E)
    (excludesPower excludesExplicitAct incompatible : E → Prop)
    (rejection : incompatible condition)
    (alternatives : ∀ x, incompatible x → excludesPower x ∨ excludesExplicitAct x)
    (assumptionOfObjection : ¬ excludesPower condition)
    : excludesExplicitAct condition := (alternatives condition rejection).elim (fun h => False.elim (assumptionOfObjection h)) id

/-- ST Suppl. 48.1. What initiation has in common with consummation (objection 4). -/
theorem correspondence_between_initiation_and_consummation_fixes_the_explicit_object_only_under_a_rule_identifying_power_and_operation
    (E F : Type)
    (initiation consummation : E)
    (physicalAct : F)
    (explicitObject : E → F)
    (corresponds : E → E → Prop)
    (parallel : corresponds initiation consummation)
    (consummatedBy : explicitObject consummation = physicalAct)
    (equalityRule : ∀ x y, corresponds x y → explicitObject x = explicitObject y)
    : explicitObject initiation = physicalAct := (equalityRule initiation consummation parallel).trans consummatedBy

/-- ST Suppl. 48.1. The tradition concerning John the Evangelist (contrary argument 1). -/
theorem the_tradition_about_john_supplies_a_marital_consent_without_explicit_assent_to_intercourse_on_the_authors_premises
    (E : Type)
    (john : E)
    (consentedToMarriage virginInMind explicitlyConsentedToAct : E → Prop)
    (reportedTradition : consentedToMarriage john ∧ virginInMind john)
    (opposition : ∀ x, explicitlyConsentedToAct x → ¬ virginInMind x)
    : ∃ x, consentedToMarriage x ∧ ¬ explicitlyConsentedToAct x := ⟨john, reportedTradition.1, fun h => opposition john h reportedTradition.2⟩

/-- ST Suppl. 48.1. Proportion of effect and cause (contrary argument 2). -/
theorem the_essential_object_of_consent_excludes_a_nonessential_operation_under_the_argument_from_effect_to_cause
    (E : Type)
    (physicalAct : E)
    (essentialToMarriage essentialExplicitObject : E → Prop)
    (operation : ¬ essentialToMarriage physicalAct)
    (correspondence : ∀ x, essentialExplicitObject x → essentialToMarriage x)
    : ¬ essentialExplicitObject physicalAct := fun h => operation (correspondence physicalAct h)

/-- ST Suppl. 48.1. The analogy of entrusted goods (reply 1). -/
theorem granting_power_over_a_deposit_can_violate_an_obligation_even_before_the_goods_are_handed_over
    (E : Type)
    (deposit : E)
    (entrusted grantsUnauthorizedPower actuallyDelivered violatesDuty : E → Prop)
    (caseOfDeposit : entrusted deposit ∧ grantsUnauthorizedPower deposit ∧ ¬ actuallyDelivered deposit)
    (trust : ∀ x, entrusted x → grantsUnauthorizedPower x → violatesDuty x)
    : violatesDuty deposit ∧ ¬ actuallyDelivered deposit := ⟨trust deposit caseOfDeposit.1 caseOfDeposit.2.1, caseOfDeposit.2.2⟩

/-- ST Suppl. 48.1. The power as distinct from its use (reply 2). -/
theorem the_unavailability_of_a_marital_power_between_siblings_gives_a_second_distinguishing_feature_besides_its_act
    (E : Type)
    (power act : E)
    (forbiddenBetweenSiblings : E → Prop)
    (distinction : power ≠ act)
    (restrictions : forbiddenBetweenSiblings power ∧ forbiddenBetweenSiblings act)
    : ¬ (∀ x, forbiddenBetweenSiblings x → x = act) := fun h => distinction (h power restrictions.1)

/-- ST Suppl. 48.1. What the condition takes away (reply 3). -/
theorem a_condition_negating_the_power_conflicts_with_marriage_even_when_it_mentions_the_act
    (E : Type)
    (condition : E)
    (removesPower compatible : E → Prop)
    (reading : removesPower condition)
    (requirement : ∀ x, compatible x → ¬ removesPower x)
    : ¬ compatible condition := fun h => requirement condition h reading

/-- ST Suppl. 48.1. From capacity to operation (reply 4). -/
theorem the_power_operation_relation_accounts_for_consummation_without_making_operation_an_explicit_object_at_initiation
    (E : Type)
    (union : E)
    (powerAtInitiation operationAtConsummation explicitAtInitiation : E → Prop)
    (capacity : powerAtInitiation union)
    (exercise : operationAtConsummation union)
    (distinction : ¬ explicitAtInitiation union)
    : (∃ x, powerAtInitiation x ∧ operationAtConsummation x) ∧ ¬ (∀ x, operationAtConsummation x → explicitAtInitiation x) := ⟨⟨union, capacity, exercise⟩, fun h => distinction (h union exercise)⟩

/-- ST Suppl. 48.2. One sacrament and one principal end (objection 1). -/
theorem one_principal_end_excludes_other_motives_only_if_the_institutions_end_is_each_partys_only_possible_intention
    (E : Type)
    (procreation : E)
    (institutedEnd personalMotive : E → Prop)
    (singleEnd : ∀ x, institutedEnd x → x = procreation)
    (identification : ∀ x, personalMotive x → institutedEnd x)
    : ∀ x, personalMotive x → x = procreation := fun x h => singleEnd x (identification x h)

/-- ST Suppl. 48.2. The union that God has joined (objection 2). -/
theorem an_improperly_motivated_act_excludes_a_divinely_grounded_bond_only_if_the_act_and_the_bond_have_the_same_attribution
    (E : Type)
    (agreement : E)
    (disorderedMotive agentActFromGod bondFromGod marriage : E → Prop)
    (badAim : disorderedMotive agreement)
    (objectionRule : ∀ x, disorderedMotive x → ¬ agentActFromGod x)
    (identityOfAttribution : ∀ x, bondFromGod x → agentActFromGod x)
    (divineBond : ∀ x, marriage x → bondFromGod x)
    : ¬ marriage agreement := fun h => objectionRule agreement badAim (identityOfAttribution agreement (divineBond agreement h))

/-- ST Suppl. 48.2. Two aspects of ecclesial intention (objection 3). -/
theorem the_absence_of_the_intended_benefit_excludes_a_sacrament_only_if_it_excludes_the_intention_to_confer_the_sacrament
    (E : Type)
    (agreement : E)
    (intendsBenefit intendsSacrament valid : E → Prop)
    (personalMotive : ¬ intendsBenefit agreement)
    (conflation : ∀ x, intendsSacrament x → intendsBenefit x)
    (requirement : ∀ x, valid x → intendsSacrament x)
    : ¬ valid agreement := fun h => personalMotive (conflation agreement (requirement agreement h))

/-- ST Suppl. 48.2. The direction of the Boethian maxim (objection 4). -/
theorem the_goodness_of_a_bond_and_a_bad_personal_motive_are_compatible_with_the_one_way_boethian_maxim
    (E : Type)
    (goodEnd goodAct : E → Prop)
    (bond : E)
    (maxim : ∀ x, goodEnd x → goodAct x)
    (bondGood : goodAct bond)
    (improperAim : ¬ goodEnd bond)
    : (∀ x, goodEnd x → goodAct x) ∧ ¬ (∀ x, goodAct x → goodEnd x) := ⟨maxim, fun converse => improperAim (converse bond bondGood)⟩

/-- ST Suppl. 48.2. The union of Christ and the Church (objection 5). -/
theorem the_purity_of_the_signified_union_excludes_a_defect_in_the_agents_motive_only_if_their_operation_is_the_sign
    (E : Type)
    (ceremony : E)
    (agentsAimDefective signDefective realMarriage : E → Prop)
    (improper : agentsAimDefective ceremony)
    (transfer : ∀ x, agentsAimDefective x → signDefective x)
    (pureSign : ∀ x, realMarriage x → ¬ signDefective x)
    : ¬ realMarriage ceremony := fun h => pureSign ceremony h (transfer ceremony improper)

/-- ST Suppl. 48.2. A baptism administered for gain (contrary argument 1). -/
theorem a_gain_seeking_minister_can_supply_an_analogy_of_validity_with_personal_fault
    (E : Type)
    (baptism marriage : E)
    (orientedToGain valid : E → Prop)
    (baptismalCase : orientedToGain baptism ∧ valid baptism)
    (relevantAnalogy : ∀ x y, orientedToGain x → valid x → orientedToGain y → valid y)
    (motive : orientedToGain marriage)
    : valid marriage := relevantAnalogy baptism marriage baptismalCase.1 baptismalCase.2 motive

/-- ST Suppl. 48.2. Lombard’s examples of incidental ends (contrary argument 2). -/
theorem the_masters_examples_supply_distinct_motives_for_which_a_presently_consented_union_can_stand
    (E : Type)
    (peace gain : E)
    (honestMotive lessHonestMotive marriageWithMotive : E → Prop)
    (reconciliation : honestMotive peace ∧ marriageWithMotive peace)
    (gainSeeking : lessHonestMotive gain ∧ marriageWithMotive gain)
    : (∃ x, honestMotive x ∧ marriageWithMotive x) ∧ (∃ x, lessHonestMotive x ∧ marriageWithMotive x) := ⟨⟨peace, reconciliation⟩, ⟨gain, gainSeeking⟩⟩

/-- ST Suppl. 48.2. The scope of uniqueness (reply 1). -/
theorem one_principal_end_and_several_secondary_or_incidental_ends_can_be_jointly_realized
    (E : Type)
    (principal secondary incidental : E)
    (firstEnd additionalEnd : E → Prop)
    (principalAlone : ∀ x, firstEnd x ↔ x = principal)
    (furtherEnds : additionalEnd secondary ∧ additionalEnd incidental)
    (different : secondary ≠ incidental)
    : (∃ x, firstEnd x) ∧ (∃ x y, additionalEnd x ∧ additionalEnd y ∧ x ≠ y) := ⟨⟨principal, (principalAlone principal).mpr rfl⟩, ⟨secondary, incidental, furtherEnds.1, furtherEnds.2, different⟩⟩

/-- ST Suppl. 48.2. The relation, the act and the effect (reply 2). -/
theorem a_good_effect_can_depend_on_a_causal_feature_distinct_from_the_defect_in_the_act
    (E F : Type)
    (act : E)
    (child : F)
    (wrongAsWilled naturalCausalPower : E → Prop)
    (generates : E → F → Prop)
    (goodEffect : F → Prop)
    (moralSide : wrongAsWilled act)
    (naturalSide : naturalCausalPower act ∧ generates act child)
    (goodness : goodEffect child)
    : ∃ x y, wrongAsWilled x ∧ naturalCausalPower x ∧ generates x y ∧ goodEffect y := ⟨act, child, moralSide, naturalSide.1, naturalSide.2, goodness⟩

/-- ST Suppl. 48.2. Intention of the sacrament and of its fruit (reply 3). -/
theorem genuine_sacramental_intention_can_coexist_with_failure_to_seek_the_intended_fruit
    (E : Type)
    (agreement : E)
    (intendsSacrament intendsBenefit valid : E → Prop)
    (differentIntentions : intendsSacrament agreement ∧ ¬ intendsBenefit agreement)
    (otherConditionsMet : ∀ x, intendsSacrament x → valid x)
    : valid agreement ∧ ¬ intendsBenefit agreement := ⟨otherConditionsMet agreement differentIntentions.1, differentIntentions.2⟩

/-- ST Suppl. 48.2. Whose purpose the bad end is (reply 4). -/
theorem a_bad_end_attributable_to_the_agents_need_not_be_an_end_intrinsic_to_marriage
    (E : Type)
    (motive : E)
    (agentEnd institutionalEnd good : E → Prop)
    (personal : agentEnd motive)
    (wrongEnd : ¬ good motive)
    (intrinsicallyGood : ∀ x, institutionalEnd x → good x)
    : agentEnd motive ∧ ¬ institutionalEnd motive := ⟨personal, fun h => wrongEnd (intrinsicallyGood motive h)⟩

/-- ST Suppl. 48.2. What signifies the sacred union (reply 5). -/
theorem the_spousal_union_itself_can_signify_christ_and_the_church_without_the_agents_defective_operation_being_the_sign
    (E : Type)
    (union act : E)
    (signifiesSpousalMystery defectiveMotive : E → Prop)
    (sign : signifiesSpousalMystery union)
    (accountOfAct : defectiveMotive act ∧ ¬ signifiesSpousalMystery act)
    : (∃ x, signifiesSpousalMystery x) ∧ (∃ x, defectiveMotive x ∧ ¬ signifiesSpousalMystery x) := ⟨⟨union, sign⟩, ⟨act, accountOfAct⟩⟩

end Aquinas.Supplement
