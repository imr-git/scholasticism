import Scholasticism.Aquinas.SupplementClassesOfImpediments

namespace Aquinas.Supplement

/-- ST Suppl. 51.1. Absence of knowledge and assent to a falsehood (objection 1). -/
theorem ignorance_and_error_differ_regarding_the_presence_of_a_judgment_even_when_both_impair_a_voluntary_act
    (E : Type)
    (mereIgnorance erroneousJudgment : E)
    (containsJudgment : E → Prop)
    (ignorance : ¬ containsJudgment mereIgnorance)
    (mistake : containsJudgment erroneousJudgment)
    : mereIgnorance ≠ erroneousJudgment := fun h => ignorance (h.symm ▸ mistake)

/-- ST Suppl. 51.1. Opposition to the good or to its cause (objection 2). -/
theorem lack_of_direct_opposition_to_the_goods_excludes_error_only_if_no_impediment_can_operate_through_the_cause_of_marriage
    (E : Type)
    (error : E)
    (directlyOpposesGood impedes : E → Prop)
    (noOpposition : ¬ directlyOpposesGood error)
    (soleChannel : ∀ x, impedes x → directlyOpposesGood x)
    : ¬ impedes error := fun h => noOpposition (soleChannel error h)

/-- ST Suppl. 51.1. John mistaken for Peter at baptism (objection 3). -/
theorem the_baptism_of_a_misidentified_recipient_transfers_to_marriage_only_if_the_agents_intention_has_the_same_causal_role
    (E : Type)
    (baptism marriage : E)
    (validDespiteWrongIdentity : E → Prop)
    (baptismalExample : validDespiteWrongIdentity baptism)
    (comparison : validDespiteWrongIdentity baptism → validDespiteWrongIdentity marriage)
    : validDespiteWrongIdentity marriage := comparison baptismalExample

/-- ST Suppl. 51.1. Jacob and Leah (objection 4). -/
theorem the_eventual_marriage_of_jacob_and_leah_does_not_locate_the_time_at_which_the_union_became_valid
    (E : Type)
    (first laterTime : E)
    (mistaken married : E → Prop)
    (initial : mistaken first)
    (ultimate : married laterTime)
    (retrospective : married laterTime → married first)
    : mistaken first ∧ married first := ⟨initial, retrospective ultimate⟩

/-- ST Suppl. 51.1. The Digest on consent and error (contrary argument 1). -/
theorem an_error_opposed_to_consent_prevents_the_bond_that_requires_that_consent
    (E : Type)
    (agreement : E)
    (relevantError genuineConsent trueMarriage : E → Prop)
    (mistake : relevantError agreement)
    (digest : ∀ x, relevantError x → ¬ genuineConsent x)
    (requiresConsent : ∀ x, trueMarriage x → genuineConsent x)
    : ¬ trueMarriage agreement := fun h => digest agreement mistake (requiresConsent agreement h)

/-- ST Suppl. 51.1. Knowing the particulars of the action (contrary argument 2). -/
theorem absence_of_knowledge_of_relevant_particulars_prevents_voluntary_nuptial_consent_under_the_cited_definition
    (E : Type)
    (choice : E)
    (knowsParticulars voluntary validConsent : E → Prop)
    (mistaken : ¬ knowsParticulars choice)
    (definitionOfVoluntary : ∀ x, voluntary x → knowsParticulars x)
    (consentRule : ∀ x, validConsent x → voluntary x)
    : ¬ validConsent choice := fun h => mistaken (definitionOfVoluntary choice (consentRule choice h))

/-- ST Suppl. 51.1. Why the impediment is named error (reply 1). -/
theorem a_positive_but_misdirected_judgment_can_be_the_proximate_intellectual_defect_in_a_voluntary_undertaking
    (E : Type)
    (act : E)
    (wills lacksRelevantKnowledge falseEstimate : E → Prop)
    (volition : wills act)
    (ignorance : lacksRelevantKnowledge act)
    (judgmentRequired : ∀ x, wills x → lacksRelevantKnowledge x → falseEstimate x)
    : wills act ∧ falseEstimate act := ⟨volition, judgmentRequired act volition ignorance⟩

/-- ST Suppl. 51.1. The causal path of error (reply 2). -/
theorem an_impediment_at_the_level_of_consent_blocks_the_union_without_requiring_direct_opposition_to_its_goods
    (E : Type)
    (caseAtIssue : E)
    (consent validMarriage goodsContradicted : E → Prop)
    (causeAbsent : ¬ consent caseAtIssue)
    (noDirectOpposition : ¬ goodsContradicted caseAtIssue)
    (dependence : ∀ x, validMarriage x → consent x)
    : ¬ validMarriage caseAtIssue ∧ ¬ goodsContradicted caseAtIssue := ⟨fun h => causeAbsent (dependence caseAtIssue h), noDirectOpposition⟩

/-- ST Suppl. 51.1. The material element and the specified spouse (reply 3). -/
theorem a_ministers_directed_application_of_water_and_a_spouses_person_specifying_consent_have_different_immediate_effects
    (E : Type)
    (baptism marriage : E)
    (worksDespiteNameMistake identityAffectsImmediateCause : E → Prop)
    (baptismalCase : worksDespiteNameMistake baptism ∧ ¬ identityAffectsImmediateCause baptism)
    (matrimonialCase : identityAffectsImmediateCause marriage)
    : (∃ x, worksDespiteNameMistake x ∧ ¬ identityAffectsImmediateCause x) ∧ (∃ x, identityAffectsImmediateCause x) := ⟨⟨baptism, baptismalCase⟩, ⟨marriage, matrimonialCase⟩⟩

/-- ST Suppl. 51.1. The later consent in Lombard’s reading of Genesis (reply 4). -/
theorem a_later_consent_can_establish_jacobs_union_with_leah_despite_its_absence_in_the_prior_mistaken_encounter
    (E : Type)
    (initial subsequent : E)
    (consentsToLeah marriedToLeah : E → Prop)
    (timeDifference : ¬ consentsToLeah initial ∧ consentsToLeah subsequent)
    (sufficientAndNecessaryHere : ∀ t, marriedToLeah t ↔ consentsToLeah t)
    : ¬ marriedToLeah initial ∧ marriedToLeah subsequent := ⟨fun h => timeDifference.1 ((sufficientAndNecessaryHere initial).mp h), (sufficientAndNecessaryHere subsequent).mpr timeDifference.2⟩

/-- ST Suppl. 51.2. The extension of a predicate (objection 1). -/
theorem universal_invalidation_follows_only_if_error_impedes_by_its_genus_without_an_essential_qualification
    (E : Type)
    (mistake : E)
    (error invalidates : E → Prop)
    (instanceOfError : error mistake)
    (unrestricted : ∀ x, error x → invalidates x)
    : invalidates mistake := unrestricted mistake instanceOfError

/-- ST Suppl. 51.2. A serious doctrinal error (objection 2). -/
theorem greater_seriousness_of_a_doctrinal_error_does_not_make_it_a_stronger_impediment_without_a_monotonicity_premise
    (E : Type)
    (doctrine identity : E)
    (gravity : E → Nat)
    (impedes : E → Prop)
    (ranking : gravity identity < gravity doctrine)
    (personCase : impedes identity)
    (monotonicity : ∀ x y, gravity x < gravity y → impedes x → impedes y)
    : impedes doctrine := monotonicity identity doctrine ranking personCase

/-- ST Suppl. 51.2. How much ignorance removes voluntariness? (objection 3). -/
theorem mistake_about_any_circumstance_would_invalidate_only_if_every_circumstance_were_required_for_voluntariness_of_the_relevant_choice
    (E : Type)
    (circumstance : E)
    (unknown invalidatesConsent : E → Prop)
    (ignorance : unknown circumstance)
    (unlimited : ∀ c, unknown c → invalidatesConsent c)
    : invalidatesConsent circumstance := unlimited circumstance ignorance

/-- ST Suppl. 51.2. An accidental feature of a person (objection 4). -/
theorem shared_status_as_a_personal_accident_does_not_by_itself_transfer_the_effect_of_historical_servile_status_to_wealth_or_quality
    (E : Type)
    (status quality : E)
    (accidental impedesWhenUnknown : E → Prop)
    (bothAccidental : accidental status ∧ accidental quality)
    (statusCase : impedesWhenUnknown status)
    (parallel : ∀ x y, accidental x → accidental y → impedesWhenUnknown x → impedesWhenUnknown y)
    : impedesWhenUnknown quality := parallel status quality bothAccidental.1 bothAccidental.2 statusCase

/-- ST Suppl. 51.2. Condition as a social description (objection 5). -/
theorem using_condition_univocally_would_extend_the_servitude_argument_to_nobility_and_honor
    (E : Type)
    (servitude nobility : E)
    (socialCondition impedesWhenUnknown : E → Prop)
    (conditions : socialCondition servitude ∧ socialCondition nobility)
    (medievalStatus : impedesWhenUnknown servitude)
    (transfer : ∀ x y, socialCondition x → socialCondition y → impedesWhenUnknown x → impedesWhenUnknown y)
    : impedesWhenUnknown nobility := transfer servitude nobility conditions.1 conditions.2 medievalStatus

/-- ST Suppl. 51.2. Error about another ground of impediment (objection 6). -/
theorem classing_every_unknown_disqualification_as_an_error_impediment_requires_distinguishing_what_actually_does_the_invalidating
    (E : Type)
    (worship incapacity : E)
    (inherentBar countedAsError : E → Prop)
    (bars : inherentBar worship ∧ inherentBar incapacity)
    (assimilation : ∀ x, inherentBar x → countedAsError x)
    : countedAsError worship ∧ countedAsError incapacity := ⟨assimilation worship bars.1, assimilation incapacity bars.2⟩

/-- ST Suppl. 51.2. A substitute of equal value (contrary argument 1). -/
theorem substitution_of_equivalent_money_is_harmless_only_under_a_valuation_that_uses_money_as_measure
    (E : Type)
    (coinA coinB : E)
    (worth : E → Nat)
    (interchangeable : E → E → Prop)
    (equalWorth : worth coinA = worth coinB)
    (byMeasure : ∀ x y, worth x = worth y → interchangeable x y)
    : interchangeable coinA coinB := byMeasure coinA coinB equalWorth

/-- ST Suppl. 51.2. A longstanding household (contrary argument 2). -/
theorem years_of_life_together_and_children_establish_the_original_consent_only_if_subsequent_conduct_always_discloses_that_earlier_consent
    (E : Type)
    (household : E)
    (longLifeAndChildren initialConsent : E → Prop)
    (history : longLifeAndChildren household)
    (retrospective : ∀ x, longLifeAndChildren x → initialConsent x)
    : initialConsent household := retrospective household history

/-- ST Suppl. 51.2. A brother substituted for the intended person (contrary argument 3). -/
theorem being_unable_to_return_to_the_person_originally_intended_does_not_by_itself_establish_consent_to_the_person_substituted
    (E : Type)
    (spouse : E)
    (canReturn mustStayWithSubstitute : E → Prop)
    (obstacleToReturning : ¬ canReturn spouse)
    (assumedAlternatives : canReturn spouse ∨ mustStayWithSubstitute spouse)
    : mustStayWithSubstitute spouse := assumedAlternatives.elim (fun h => False.elim (obstacleToReturning h)) id

/-- ST Suppl. 51.2. Genus and added difference (reply 1). -/
theorem an_error_about_an_essential_feature_is_a_specific_subclass_of_the_errors_relevant_to_this_rule
    (E : Type)
    (essentialCase accidentCase : E)
    (error concernsEssence : E → Prop)
    (examples : error essentialCase ∧ concernsEssence essentialCase)
    (other : error accidentCase ∧ ¬ concernsEssence accidentCase)
    : (∃ x, error x ∧ concernsEssence x) ∧ ¬ (∀ x, error x → concernsEssence x) := ⟨⟨essentialCase, examples⟩, fun h => other.2 (h accidentCase other.1)⟩

/-- ST Suppl. 51.2. An error about what follows from the rite (reply 2). -/
theorem an_erroneous_belief_about_sacramental_effects_can_leave_the_intention_to_do_what_the_church_does_intact
    (E : Type)
    (person : E)
    (mistakenAboutEffect intendsRite receivesCharacter : E → Prop)
    (belief : mistakenAboutEffect person)
    (intention : intendsRite person)
    (baptismalComparison : ∀ x, intendsRite x → receivesCharacter x)
    : mistakenAboutEffect person ∧ receivesCharacter person := ⟨belief, baptismalComparison person intention⟩

/-- ST Suppl. 51.2. The circumstances that change the action (reply 3). -/
theorem an_incidental_error_compatible_with_the_relevant_voluntary_choice_refutes_the_rule_that_all_circumstantial_ignorance_excuses_completely
    (E : Type)
    (caseAtIssue : E)
    (mistakenCircumstance whollyInvoluntary : E → Prop)
    (difference : mistakenCircumstance caseAtIssue ∧ ¬ whollyInvoluntary caseAtIssue)
    : ¬ (∀ x, mistakenCircumstance x → whollyInvoluntary x) := fun h => difference.2 (h caseAtIssue difference.1)

/-- ST Suppl. 51.2. Wealth, quality and available power (reply 4). -/
theorem wealth_and_quality_can_vary_without_changing_the_constitutive_power_at_issue_in_the_historical_status_case
    (E : Type)
    (wealth quality servileCondition : E)
    (changesAvailablePower : E → Prop)
    (incidental : ¬ changesAvailablePower wealth ∧ ¬ changesAvailablePower quality)
    (historicalCondition : changesAvailablePower servileCondition)
    : (∃ x, changesAvailablePower x) ∧ (¬ changesAvailablePower wealth ∧ ¬ changesAvailablePower quality) := ⟨⟨servileCondition, historicalCondition⟩, incidental⟩

inductive HowPartnerIsSelected (Person : Type) where
  | namedIndividual (person : Person)
  | holderOfDescription

def personIntended {Person : Type} (actualHolder : Person) : HowPartnerIsSelected Person → Person
  | .namedIndividual person => person
  | .holderOfDescription => actualHolder

theorem an_erroneous_attribution_of_rank_changes_the_intended_partner_only_when_the_description_selects_the_person
    (Person : Type) (presented kingsSon : Person) (different : presented ≠ kingsSon) :
    personIntended kingsSon (.namedIndividual presented) = presented ∧
    personIntended kingsSon .holderOfDescription ≠ presented :=
  ⟨rfl, Ne.symm different⟩

/-- ST Suppl. 51.2. Independent grounds and grounds depending on ignorance (reply 6). -/
theorem knowledge_can_remove_an_error_based_impediment_while_leaving_an_independent_ineligibility_operative
    (E : Type)
    (servileCondition orders : E)
    (barredWhenKnown barredWhenUnknown : E → Prop)
    (conditionCase : ¬ barredWhenKnown servileCondition ∧ barredWhenUnknown servileCondition)
    (subdeaconExample : barredWhenKnown orders ∧ barredWhenUnknown orders)
    : (∃ x, barredWhenUnknown x ∧ ¬ barredWhenKnown x) ∧ (∃ x, barredWhenUnknown x ∧ barredWhenKnown x) := ⟨⟨servileCondition, conditionCase.2, conditionCase.1⟩, ⟨orders, subdeaconExample.2, subdeaconExample.1⟩⟩

/-- ST Suppl. 51.2. A measure of exchange and an object sought for itself (reply 7). -/
theorem equal_means_of_payment_and_different_objects_sought_for_themselves_support_different_contractual_tests
    (E F : Type)
    (firstCoin secondCoin horse donkey : E)
    (worth : E → Nat)
    (intendedKind : E → F)
    (money : worth firstCoin = worth secondCoin)
    (objects : intendedKind horse ≠ intendedKind donkey)
    : (∃ x y, worth x = worth y) ∧ (∃ x y, intendedKind x ≠ intendedKind y) := ⟨⟨firstCoin, secondCoin, money⟩, ⟨horse, donkey, objects⟩⟩

/-- ST Suppl. 51.2. Duration and ratification (reply 8). -/
theorem passage_of_time_without_fresh_consent_cannot_cure_the_original_error_of_person_under_the_stated_rule
    (E : Type)
    (household : E)
    (longCohabitation freshConsent validAfterError : E → Prop)
    (duration : longCohabitation household)
    (noRatification : ¬ freshConsent household)
    (rule : ∀ x, validAfterError x → freshConsent x)
    : longCohabitation household ∧ ¬ validAfterError household := ⟨duration, fun h => noRatification (rule household h)⟩

/-- ST Suppl. 51.2. Two cases and the innocence of a deceived party (reply 9). -/
theorem a_substituted_person_cannot_become_a_second_spouse_while_a_prior_genuine_marriage_still_exists
    (E : Type)
    (first second : E)
    (spouse : E → Prop)
    (different : first ≠ second)
    (earlierPresentConsent : spouse first)
    (exclusivity : ∀ x y, spouse x → spouse y → x = y)
    : ¬ spouse second := fun h => different (exclusivity first second earlierPresentConsent h)

end Aquinas.Supplement
