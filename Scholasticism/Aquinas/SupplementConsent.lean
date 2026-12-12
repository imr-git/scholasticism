import Scholasticism.Aquinas.SupplementMarriage

namespace Aquinas.Supplement

/-- ST Suppl. 47.1. Fear and conditional choice. -/
theorem choice_under_fear_can_be_voluntary_under_the_present_circumstances
    (E : Type)
    (act : E)
    (chosenHere chosenApartFromDanger forcedAbsolutely : E → Prop)
    (jettison : chosenHere act)
    (alternative : ¬ chosenApartFromDanger act)
    (forceExcludesChoice : ∀ x, forcedAbsolutely x → ¬ chosenHere x)
    : ¬ forcedAbsolutely act ∧ ¬ chosenApartFromDanger act := ⟨fun h => forceExcludesChoice act h jettison, alternative⟩

/-- ST Suppl. 47.2. Two conditions of steadfast fear. -/
theorem steadfast_choice_requires_proportion_and_credible_danger
    (E : Type)
    (threat : E)
    (movesSteadfast proportionate credible : E → Prop)
    (measure : ∀ x, movesSteadfast x → proportionate x ∧ credible x)
    (oneFails : ¬ proportionate threat ∨ ¬ credible threat)
    : ¬ movesSteadfast threat := fun h => oneFails.elim (fun n => n (measure threat h).1) (fun n => n (measure threat h).2)

/-- ST Suppl. 47.3. Grave fear and permanence. -/
theorem rescission_for_grave_fear_conflicts_with_the_perpetual_bond
    (E : Type)
    (contract : E)
    (graveFear rescindable permanent marriage : E → Prop)
    (fear : graveFear contract)
    (remedy : ∀ x, graveFear x → rescindable x)
    (perpetuity : ∀ x, marriage x → permanent x)
    (conflict : ∀ x, rescindable x → ¬ permanent x)
    : ¬ marriage contract := fun h => conflict contract (remedy contract fear) (perpetuity contract h)

/-- ST Suppl. 47.4. Reciprocity of the marriage relation. -/
theorem a_bilateral_bond_cannot_arise_on_only_one_side
    (E : Type)
    (left right : E)
    (spouse : E → E → Prop)
    (reciprocity : ∀ x y, spouse x y → spouse y x)
    (impediment : ¬ spouse right left)
    : ¬ spouse left right := fun h => impediment (reciprocity left right h)

/-- ST Suppl. 47.5. Present and future conditions. -/
theorem a_contingent_unfulfilled_condition_defers_present_assent
    (E : Type)
    (promise : E)
    (dependsOnContingency futureAssent presentBond : E → Prop)
    (condition : dependsOnContingency promise)
    (deferred : ∀ x, dependsOnContingency x → futureAssent x)
    (time : ∀ x, futureAssent x → ¬ presentBond x)
    : ¬ presentBond promise := fun h => time promise (deferred promise condition) h

/-- ST Suppl. 47.6. Parental counsel and authority. -/
theorem a_parental_command_does_not_create_its_own_compelling_reason
    (E : Type)
    (command : E)
    (binding independentReason : E → Prop)
    (criterion : ∀ c, binding c → independentReason c)
    (optionalMatch : ¬ independentReason command)
    : ¬ binding command := fun h => optionalMatch (criterion command h)

/-- ST Suppl. 48.1. Consent to the common power. -/
theorem consent_to_a_capacity_can_precede_its_exercise
    (E : Type)
    (union : E)
    (consentsToPower exercise hasCapacity : E → Prop)
    (consent : consentsToPower union)
    (grant : ∀ x, consentsToPower x → hasCapacity x)
    (unconsummated : ¬ exercise union)
    : hasCapacity union ∧ ¬ (∀ x, hasCapacity x → exercise x) := ⟨grant union consent, fun h => unconsummated (h union (grant union consent))⟩

/-- ST Suppl. 48.2. The end of marriage and the end of the agent. -/
theorem a_circumstantial_motive_can_affect_an_agent_while_the_contract_stands
    (E : Type)
    (caseOfMarriage : E)
    (substantialConsent badMotive bond blameworthy : E → Prop)
    (consent : substantialConsent caseOfMarriage)
    (motive : badMotive caseOfMarriage)
    (contractRule : ∀ x, substantialConsent x → bond x)
    (moralRule : ∀ x, badMotive x → blameworthy x)
    : bond caseOfMarriage ∧ blameworthy caseOfMarriage := ⟨contractRule caseOfMarriage consent, moralRule caseOfMarriage motive⟩

/-- ST Suppl. 49.1. The goods that justify marital choice. -/
theorem an_ordered_choice_involving_a_cost_requires_a_compensating_good
    (E : Type)
    (union : E)
    (costly ordered : E → Prop)
    (compensates : E → E → Prop)
    (burden : costly union)
    (order : ordered union)
    (prudence : ∀ x, costly x → ordered x → ∃ g, compensates g x)
    : ∃ g, compensates g union := prudence union burden order

/-- ST Suppl. 49.2. Offspring, fidelity and sacrament. -/
theorem natural_office_and_sacramental_sign_supply_distinct_marital_goods
    (E : Type)
    (offspring fidelity bond : E)
    (properEnd duePartner signifiesUnion reconcilingGood : E → Prop)
    (endGood : properEnd offspring)
    (partnerGood : duePartner fidelity)
    (signGood : signifiesUnion bond)
    (taxonomy : ∀ x, properEnd x ∨ duePartner x ∨ signifiesUnion x → reconcilingGood x)
    : reconcilingGood offspring ∧ reconcilingGood fidelity ∧ reconcilingGood bond := ⟨taxonomy offspring (Or.inl endGood), taxonomy fidelity (Or.inr (Or.inl partnerGood)), taxonomy bond (Or.inr (Or.inr signGood))⟩

/-- ST Suppl. 49.3. Dignity, natural intention and actual exercise. -/
theorem the_ranking_of_marital_goods_depends_on_the_comparison
    (E : Type)
    (offspring sacrament : E)
    (moreNoble priorInNaturalIntention : E → E → Prop)
    (grace : moreNoble sacrament offspring)
    (nature : priorInNaturalIntention offspring sacrament)
    (asymmetric : ∀ x y, priorInNaturalIntention x y → ¬ priorInNaturalIntention y x)
    : moreNoble sacrament offspring ∧ ¬ priorInNaturalIntention sacrament offspring := ⟨grace, asymmetric offspring sacrament nature⟩

/-- ST Suppl. 49.4. Goods of the act and of the sign. -/
theorem natural_rectitude_and_sacred_signification_have_separate_conditions
    (E : Type)
    (act : E)
    (dueEnd duePartner signifiesIndivisibility naturallyGood sacredSign : E → Prop)
    (intention : dueEnd act)
    (fidelity : duePartner act)
    (sign : signifiesIndivisibility act)
    (rationalOrder : ∀ x, dueEnd x → duePartner x → naturallyGood x)
    (holySign : ∀ x, signifiesIndivisibility x → sacredSign x)
    : naturallyGood act ∧ sacredSign act := ⟨rationalOrder act intention fidelity, holySign act sign⟩

/-- ST Suppl. 49.5. Habitual goods and the intention of an act. -/
theorem a_good_of_the_union_need_not_be_the_agents_actual_end
    (E : Type)
    (union : E)
    (knowsSacredSign actsForOffspring actsInJustice motivatedByMaritalGood : E → Prop)
    (sign : knowsSacredSign union)
    (noChildEnd : ¬ actsForOffspring union)
    (noDebtEnd : ¬ actsInJustice union)
    (criterion : ∀ x, motivatedByMaritalGood x → actsForOffspring x ∨ actsInJustice x)
    : knowsSacredSign union ∧ ¬ motivatedByMaritalGood union := ⟨sign, fun h => (criterion union h).elim noChildEnd noDebtEnd⟩

/-- ST Suppl. 49.6. The object of desire under a change of circumstances. -/
theorem the_counterfactual_partner_distinguishes_two_motives
    (E : Type)
    (desire otherDesire : E)
    (indifferentToBond spouseBound gravelyDisordered : E → Prop)
    (criterion : ∀ x, indifferentToBond x → gravelyDisordered x)
    (exclusivity : ∀ x, spouseBound x → ¬ indifferentToBond x)
    (actual : spouseBound desire)
    (other : indifferentToBond otherDesire)
    : ¬ indifferentToBond desire ∧ gravelyDisordered otherDesire := ⟨exclusivity desire actual, criterion otherDesire other⟩

/-- ST Suppl. 50.1. Invalidity and prohibition. -/
theorem defects_of_essence_and_of_solemnity_have_different_consequences
    (E : Type)
    (first second : E)
    (lacksEssence lacksSolemnity valid illicit : E → Prop)
    (firstDefect : lacksEssence first)
    (secondDefect : lacksSolemnity second)
    (secondEssence : valid second)
    (invalidity : ∀ x, lacksEssence x → ¬ valid x)
    (prohibition : ∀ x, lacksSolemnity x → illicit x)
    : ¬ valid first ∧ valid second ∧ illicit second := ⟨invalidity first firstDefect, secondEssence, prohibition second secondDefect⟩

/-- ST Suppl. 51.1. Knowledge as a condition of consent. -/
theorem a_relevant_error_can_block_the_voluntary_cause_of_marriage
    (E : Type)
    (caseOfError : E)
    (impairsKnowledge adequateKnowledge consent bond : E → Prop)
    (error : impairsKnowledge caseOfError)
    (failure : ∀ x, impairsKnowledge x → ¬ adequateKnowledge x)
    (will : ∀ x, consent x → adequateKnowledge x)
    (causeRule : ∀ x, bond x → consent x)
    : ¬ bond caseOfError := fun h => failure caseOfError error (will caseOfError (causeRule caseOfError h))

/-- ST Suppl. 51.2. A mistake about what is contracted. -/
theorem mistaken_identity_or_condition_can_affect_the_contract_itself
    (E : Type)
    (proposedUnion : E)
    (errorOfPerson errorOfCondition partiesKnown powerKnown valid : E → Prop)
    (mistake : errorOfPerson proposedUnion ∨ errorOfCondition proposedUnion)
    (identity : ∀ x, errorOfPerson x → ¬ partiesKnown x)
    (status : ∀ x, errorOfCondition x → ¬ powerKnown x)
    (consent : ∀ x, valid x → partiesKnown x ∧ powerKnown x)
    : ¬ valid proposedUnion := fun h => mistake.elim (fun e => identity proposedUnion e (consent proposedUnion h).1) (fun e => status proposedUnion e (consent proposedUnion h).2)

/-- ST Suppl. 52.1. Knowledge of servile condition. -/
theorem disclosure_changes_the_case_of_an_encumbered_obligation
    (E : Type)
    (disclosed concealed : E)
    (knownLimitation consentToLimitedPower underminesConsent : E → Prop)
    (knowledge : knownLimitation disclosed)
    (acceptance : ∀ x, knownLimitation x → consentToLimitedPower x)
    (transparency : ∀ x, consentToLimitedPower x → ¬ underminesConsent x)
    (hidden : underminesConsent concealed)
    : ¬ underminesConsent disclosed ∧ underminesConsent concealed := ⟨transparency disclosed (acceptance disclosed knowledge), hidden⟩

/-- ST Suppl. 52.2. A limit on the claimed authority of a master. -/
theorem a_positive_claim_of_mastery_does_not_extinguish_a_reserved_natural_act
    (E : Type)
    (marry : E)
    (reservedToNature subjectToMastersVeto : E → Prop)
    (species : reservedToNature marry)
    (limit : ∀ x, reservedToNature x → ¬ subjectToMastersVeto x)
    : ¬ subjectToMastersVeto marry := limit marry species

/-- ST Suppl. 52.3. An impediment that arises subsequently. -/
theorem a_later_change_of_status_cannot_remove_an_existing_bond
    (E : Type)
    (union : E)
    (existingBond subsequentlyEnslaved dissolvedByStatus : E → Prop)
    (established : existingBond union)
    (change : subsequentlyEnslaved union)
    (priority : ∀ x, existingBond x → subsequentlyEnslaved x → ¬ dissolvedByStatus x)
    : existingBond union ∧ ¬ dissolvedByStatus union := ⟨established, priority union established change⟩

/-- ST Suppl. 52.4. The civil maxim concerning maternal status. -/
theorem the_civil_rule_assigns_the_child_the_mothers_status
    (E F : Type)
    (child : E)
    (mother : E → E)
    (statusOf : E → F)
    (maternalCondition : F)
    (civilRule : ∀ x, statusOf x = statusOf (mother x))
    (condition : statusOf (mother child) = maternalCondition)
    : statusOf child = maternalCondition := (civilRule child).trans condition

/-- ST Suppl. 53.1. Promise and present transfer. -/
theorem a_simple_vow_can_forbid_a_subsequent_valid_transaction
    (E : Type)
    (vowCase : E)
    (simpleVow powerRetained subsequentConsent forbidden bond : E → Prop)
    (vow : simpleVow vowCase)
    (consent : subsequentConsent vowCase)
    (promiseRule : ∀ x, simpleVow x → powerRetained x ∧ forbidden x)
    (marriageRule : ∀ x, powerRetained x → subsequentConsent x → bond x)
    : forbidden vowCase ∧ bond vowCase := ⟨(promiseRule vowCase vow).2, marriageRule vowCase (promiseRule vowCase vow).1 consent⟩

/-- ST Suppl. 53.2. Solemn vow and incompatible transfer. -/
theorem a_completed_prior_dedication_precludes_a_second_incompatible_transfer
    (E : Type)
    (person : E)
    (solemnDedication powerAvailable validNewConsent : E → Prop)
    (vow : solemnDedication person)
    (dedication : ∀ x, solemnDedication x → ¬ powerAvailable x)
    (transfer : ∀ x, validNewConsent x → powerAvailable x)
    : ¬ validNewConsent person := fun h => dedication person vow (transfer person h)

/-- ST Suppl. 53.3. Orders and the comparison of ecclesial disciplines. -/
theorem the_account_of_orders_distinguishes_existing_marriage_from_new_contracts
    (E : Type)
    (easternCleric : E)
    (earlierBond mayContinueUse mayContractAnew : E → Prop)
    (custom : ∀ x, earlierBond x → mayContinueUse x)
    (priorUnion : earlierBond easternCleric)
    (newContractsBarred : ¬ mayContractAnew easternCleric)
    : mayContinueUse easternCleric ∧ ¬ mayContractAnew easternCleric := ⟨custom easternCleric priorUnion, newContractsBarred⟩

/-- ST Suppl. 53.4. Character and exercise in the married ordinand. -/
theorem a_spouses_unmet_claim_can_block_exercise_without_erasing_character
    (E : Type)
    (minister : E)
    (properlyOrdained wifeObjects characterReceived barredFromExercise : E → Prop)
    (ordination : properlyOrdained minister)
    (objection : wifeObjects minister)
    (characterRule : ∀ x, properlyOrdained x → characterReceived x)
    (priorRight : ∀ x, wifeObjects x → barredFromExercise x)
    : characterReceived minister ∧ barredFromExercise minister := ⟨characterRule minister ordination, priorRight minister objection⟩

end Aquinas.Supplement
