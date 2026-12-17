import Scholasticism.Aquinas.SupplementObjectAndEndsOfConsent

namespace Aquinas.Supplement

/-- ST Suppl. 49.1. Nutrition and generation (objection 1). -/
theorem comparing_species_and_individual_preservation_transfers_the_nutrition_case_only_if_their_costs_are_ignored
    (E : Type)
    (nutrition generation : E)
    (worth : E → Nat)
    (needsSpecialGoods : E → Prop)
    (ranking : worth nutrition ≤ worth generation)
    (nourishment : ¬ needsSpecialGoods nutrition)
    (proposedRule : ∀ x y, worth x ≤ worth y → ¬ needsSpecialGoods x → ¬ needsSpecialGoods y)
    : ¬ needsSpecialGoods generation := proposedRule nutrition generation ranking nourishment

/-- ST Suppl. 49.1. The natural friendship of the spouses (objection 2). -/
theorem the_goodness_of_natural_spousal_friendship_excludes_an_extrinsic_excuse_but_does_not_yet_exclude_constitutive_goods
    (E : Type)
    (friendship : E)
    (honorable extrinsicExcuseNeeded : E → Prop)
    (aristotle : honorable friendship)
    (rule : ∀ x, honorable x → ¬ extrinsicExcuseNeeded x)
    : ¬ extrinsicExcuseNeeded friendship := rule friendship aristotle

/-- ST Suppl. 49.1. The state of innocence and the remedial sacraments (objection 3). -/
theorem the_office_and_remedy_argument_exhausts_the_cases_only_if_neither_aspect_depends_on_the_goods_in_question
    (E : Type)
    (marriage : E)
    (office remedy needsGoods : E → Prop)
    (division : office marriage ∨ remedy marriage)
    (paradise : ∀ x, office x → ¬ needsGoods x)
    (otherSacraments : ∀ x, remedy x → ¬ needsGoods x)
    : ¬ needsGoods marriage := division.elim (paradise marriage) (otherSacraments marriage)

/-- ST Suppl. 49.1. Virtue as a directing principle (objection 4). -/
theorem direction_by_a_virtue_excludes_attention_to_circumstances_only_if_the_eliciting_principle_is_alone_sufficient
    (E : Type)
    (act : E)
    (directedByVirtue needsCircumstances : E → Prop)
    (virtue : directedByVirtue act)
    (exclusive : ∀ x, directedByVirtue x → ¬ needsCircumstances x)
    : ¬ needsCircumstances act := exclusive act virtue

/-- ST Suppl. 49.1. A concession in the state of weakness (contrary argument 1). -/
theorem a_concession_under_infirmity_calls_for_an_explanatory_good_under_the_contrarys_reading_of_paul
    (E : Type)
    (marriage : E)
    (byConcession requiresGround : E → Prop)
    (paulineReading : byConcession marriage)
    (rationale : ∀ x, byConcession x → requiresGround x)
    : requiresGround marriage := rationale marriage paulineReading

/-- ST Suppl. 49.1. A difference of moral species (contrary argument 2). -/
theorem different_moral_assessments_with_one_natural_kind_require_an_additional_moral_determination
    (E F : Type)
    (marriageAct fornication : E)
    (naturalKind : E → F)
    (morallyHonorable : E → Prop)
    (same : naturalKind marriageAct = naturalKind fornication)
    (unlike : morallyHonorable marriageAct ∧ ¬ morallyHonorable fornication)
    : ¬ (∀ x y, naturalKind x = naturalKind y → (morallyHonorable x ↔ morallyHonorable y)) := fun h => unlike.2 ((h marriageAct fornication same).mp unlike.1)

/-- ST Suppl. 49.1. How the two activities are prompted (reply 1). -/
theorem different_immediate_motives_in_feeding_and_generation_can_explain_different_incentives_within_the_authors_teleology
    (E : Type)
    (nutrition generation : E)
    (immediatelyFeltLack incentiveOfPleasure : E → Prop)
    (differentDeficits : immediatelyFeltLack nutrition ∧ ¬ immediatelyFeltLack generation)
    (providentialPremise : ∀ x, ¬ immediatelyFeltLack x → incentiveOfPleasure x)
    : immediatelyFeltLack nutrition ∧ incentiveOfPleasure generation := ⟨differentDeficits.1, providentialPremise generation differentDeficits.2⟩

/-- ST Suppl. 49.1. Intrinsic grounds of honor (reply 2). -/
theorem a_good_intrinsic_to_an_institution_can_explain_its_own_honorableness_without_being_an_outward_addition
    (E : Type)
    (good : E)
    (constitutive groundsHonor externalAddition : E → Prop)
    (innerCause : constitutive good ∧ groundsHonor good)
    (distinction : ∀ x, constitutive x → ¬ externalAddition x)
    : ∃ x, groundsHonor x ∧ ¬ externalAddition x := ⟨good, innerCause.2, distinction good innerCause.1⟩

/-- ST Suppl. 49.1. How the two offices depend on the goods (reply 3). -/
theorem the_goods_can_be_the_reason_why_the_natural_office_and_remedy_are_both_advantageous
    (E : Type)
    (marriage : E)
    (hasGoods performsOffice offersRemedy : E → Prop)
    (presentGoods : hasGoods marriage)
    (naturalOffice : ∀ x, hasGoods x → performsOffice x)
    (medicinal : ∀ x, hasGoods x → offersRemedy x)
    : performsOffice marriage ∧ offersRemedy marriage := ⟨naturalOffice marriage presentGoods, medicinal marriage presentGoods⟩

/-- ST Suppl. 49.1. Eliciting and formal principles (reply 4). -/
theorem an_eliciting_virtue_and_the_formal_circumstances_can_contribute_together_to_the_honor_of_an_act
    (E F : Type)
    (act : E)
    (virtue circumstances : F)
    (elicits specifies : F → E → Prop)
    (honorable : E → Prop)
    (principle : elicits virtue act)
    (goods : specifies circumstances act)
    (jointContribution : ∀ x, (∃ p, elicits p x) → (∃ c, specifies c x) → honorable x)
    : honorable act := jointContribution act ⟨virtue, principle⟩ ⟨circumstances, goods⟩

/-- ST Suppl. 49.2. Does domestic cooperation need its own place? (objection 1). -/
theorem a_shared_household_task_would_require_a_fourth_good_if_no_existing_good_included_the_secondary_end
    (E : Type)
    (household offspring : E)
    (namedGood includedInOffspring : E → Prop)
    (separatePurpose : ¬ includedInOffspring household)
    (existing : namedGood offspring)
    (independentClaim : ∀ x, ¬ includedInOffspring x → namedGood x)
    : namedGood offspring ∧ namedGood household := ⟨existing, independentClaim household separatePurpose⟩

/-- ST Suppl. 49.2. Charity and fidelity (objection 2). -/
theorem charitys_role_in_the_reality_signified_would_require_it_to_replace_fidelity_only_if_the_two_lists_shared_one_principle_of_naming
    (E : Type)
    (charity : E)
    (perfectsSignifiedUnion belongsInTriad : E → Prop)
    (spousalUnion : perfectsSignifiedUnion charity)
    (transfer : ∀ x, perfectsSignifiedUnion x → belongsInTriad x)
    : belongsInTriad charity := transfer charity spousalUnion

/-- ST Suppl. 49.2. Whether the due requires a fourth good (objection 3). -/
theorem the_justice_of_rendering_a_due_calls_for_an_extra_good_only_if_fidelity_does_not_already_include_it
    (E : Type)
    (rendersDue : E)
    (owed includedInFidelity needsAnotherGood : E → Prop)
    (justice : owed rendersDue)
    (omission : ¬ includedInFidelity rendersDue)
    (missing : ∀ x, owed x → ¬ includedInFidelity x → needsAnotherGood x)
    : needsAnotherGood rendersDue := missing rendersDue justice omission

/-- ST Suppl. 49.2. Unity and indivisibility (objection 4). -/
theorem the_unitary_spousal_sign_calls_for_another_good_only_if_unity_is_unaccounted_for_by_both_fidelity_and_sacrament
    (E : Type)
    (exclusiveUnion : E)
    (required coveredByFidelity coveredBySacrament : E → Prop)
    (oneToOne : required exclusiveUnion)
    (missing : ¬ coveredByFidelity exclusiveUnion ∧ ¬ coveredBySacrament exclusiveUnion)
    : ∃ x, required x ∧ ¬ (coveredByFidelity x ∨ coveredBySacrament x) := ⟨exclusiveUnion, oneToOne, fun h => h.elim missing.1 missing.2⟩

/-- ST Suppl. 49.2. The first argument for redundancy (contrary argument 1). -/
theorem the_redundancy_argument_depends_on_treating_conjugal_fidelity_as_the_single_eliciting_virtue_of_the_whole_act
    (E : Type)
    (fidelity : E)
    (oneElicitingVirtue sufficientAlone : E → Prop)
    (equivocation : oneElicitingVirtue fidelity)
    (virtueClaim : ∀ x, oneElicitingVirtue x → sufficientAlone x)
    : sufficientAlone fidelity := virtueClaim fidelity equivocation

/-- ST Suppl. 49.2. A useful end and moral honor (contrary argument 2). -/
theorem usefulness_would_exclude_honorableness_only_if_the_two_could_not_be_attributed_in_different_respects
    (E : Type)
    (offspring : E)
    (useful makesHonorable : E → Prop)
    (purpose : useful offspring)
    (exclusive : ∀ x, useful x → ¬ makesHonorable x)
    : ¬ makesHonorable offspring := exclusive offspring purpose

/-- ST Suppl. 49.2. The whole marriage and one of its goods (contrary argument 3). -/
theorem a_property_cannot_be_the_whole_thing_to_which_it_belongs_so_the_sacramental_good_requires_a_distinct_reading
    (E : Type)
    (sacramentalGood marriage : E)
    (conditionOf : E → E → Prop)
    (listed : conditionOf sacramentalGood marriage)
    (noSelfCondition : ∀ x, ¬ conditionOf x x)
    : sacramentalGood ≠ marriage := fun h => noSelfCondition marriage (h ▸ listed)

inductive MaritalGood where
  | offspring | fidelity | sacrament
  deriving DecidableEq

inductive MaritalGoodRespect where
  | agentsEnd | actsObject | sacredSign
  deriving DecidableEq

def respectOfMaritalGood : MaritalGood → MaritalGoodRespect
  | .offspring => .agentsEnd
  | .fidelity => .actsObject
  | .sacrament => .sacredSign

def goodWithRespect : MaritalGoodRespect → MaritalGood
  | .agentsEnd => .offspring
  | .actsObject => .fidelity
  | .sacredSign => .sacrament

theorem each_of_the_three_marital_goods_answers_a_distinct_question_about_agent_act_or_signification
    (g : MaritalGood) (r : MaritalGoodRespect) :
    (respectOfMaritalGood g = r ↔ g = goodWithRespect r) ∧
    goodWithRespect (respectOfMaritalGood g) = g := by
  cases g <;> cases r <;> decide

/-- ST Suppl. 49.2. Offspring includes education (reply 1). -/
theorem household_cooperation_can_serve_the_good_of_offspring_through_the_intermediate_end_of_education
    (E : Type)
    (domesticService education offspringGood : E)
    (serves : E → E → Prop)
    (household : serves domesticService education)
    (formation : serves education offspringGood)
    (subordination : ∀ x y z, serves x y → serves y z → serves x z)
    : serves domesticService offspringGood := subordination domesticService education offspringGood household formation

/-- ST Suppl. 49.2. Fides in the sense of fidelity (reply 2). -/
theorem faith_in_the_sense_of_keeping_a_promise_enters_justice_without_being_identified_with_the_theological_virtue
    (E : Type)
    (fidelity : E)
    (keepsPromise belongsToJustice theologicalFaith : E → Prop)
    (contractual : keepsPromise fidelity)
    (justice : ∀ x, keepsPromise x → belongsToJustice x)
    (distinctUse : ¬ theologicalFaith fidelity)
    : belongsToJustice fidelity ∧ ¬ theologicalFaith fidelity := ⟨justice fidelity contractual, distinctUse⟩

/-- ST Suppl. 49.2. Two obligations in one promise (reply 3). -/
theorem exclusivity_and_rendering_the_due_both_fall_under_fidelity_when_both_belong_to_the_same_promise
    (E : Type)
    (exclusivity due : E)
    (promised withinFidelity : E → Prop)
    (contents : promised exclusivity ∧ promised due)
    (fidelity : ∀ x, promised x → withinFidelity x)
    : withinFidelity exclusivity ∧ withinFidelity due := ⟨fidelity exclusivity contents.1, fidelity due contents.2⟩

/-- ST Suppl. 49.2. Two accounts of unity (reply 4). -/
theorem unity_can_be_accounted_for_either_by_the_whole_sign_or_by_fidelity_without_adding_a_fourth_marital_good
    (E : Type)
    (unity : E)
    (underSacramentalSign underFidelity covered : E → Prop)
    (alternatives : underSacramentalSign unity ∨ underFidelity unity)
    (signRule : ∀ x, underSacramentalSign x → covered x)
    (fidelityRule : ∀ x, underFidelity x → covered x)
    : covered unity := alternatives.elim (signRule unity) (fidelityRule unity)

/-- ST Suppl. 49.2. Fidelity as a condition (reply 5). -/
theorem a_condition_of_virtuous_activity_can_belong_to_justice_without_being_the_whole_eliciting_virtue
    (E : Type)
    (fidelity : E)
    (conditionOfVirtue wholeElicitingVirtue : E → Prop)
    (meaning : conditionOfVirtue fidelity ∧ ¬ wholeElicitingVirtue fidelity)
    : ¬ (∀ x, conditionOfVirtue x → wholeElicitingVirtue x) := fun h => meaning.2 (h fidelity meaning.1)

/-- ST Suppl. 49.2. Usefulness and right use (reply 6). -/
theorem an_ordered_use_of_a_useful_end_can_ground_honor_through_reason
    (E : Type)
    (act : E)
    (seeksUseful rationalOrder honorable : E → Prop)
    (endAndOrder : seeksUseful act ∧ rationalOrder act)
    (dueUse : ∀ x, seeksUseful x → rationalOrder x → honorable x)
    : seeksUseful act ∧ honorable act := ⟨endAndOrder.1, dueUse act endAndOrder.1 endAndOrder.2⟩

/-- ST Suppl. 49.2. Two readings of the third good (reply 7). -/
theorem the_sacramental_good_can_name_either_inseparability_or_the_respect_of_signification_distinct_from_marriages_natural_office
    (E : Type)
    (indivisibility signification : E)
    (signifiesUnion aspectBeyondNaturalOffice : E → Prop)
    (lombard : signifiesUnion indivisibility)
    (aspect : signifiesUnion signification ∧ aspectBeyondNaturalOffice signification)
    : (∃ x, signifiesUnion x) ∧ (∃ x, signifiesUnion x ∧ aspectBeyondNaturalOffice x) := ⟨⟨indivisibility, lombard⟩, ⟨signification, aspect⟩⟩

end Aquinas.Supplement
