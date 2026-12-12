import Scholasticism.Aquinas.SupplementDissolutionOfBetrothal

namespace Aquinas.Supplement

/-- ST Suppl. 44.1. Bond as an efficient cause (objection 1). -/
theorem distinction_between_bond_and_relation_follows_from_efficient_causation_but_requires_classifying_the_bond_as_efficient
    (E : Type)
    (bond union : E)
    (efficientlyCauses : E → E → Prop)
    (efficientReading : efficientlyCauses bond union)
    (irreflexive : ∀ x, ¬ efficientlyCauses x x)
    : bond ≠ union := fun h => irreflexive union (h ▸ efficientReading)

/-- ST Suppl. 44.1. Sensible sign and invisible relation (objection 2). -/
theorem the_sensible_sign_argument_excludes_a_relational_constituent_only_if_every_sacramental_constituent_is_itself_sensible
    (E : Type)
    (marriage : E)
    (constituent sensible relation : E → Prop)
    (sacrament : constituent marriage)
    (universalSensible : ∀ x, constituent x → sensible x)
    (noSensibleRelation : ∀ x, relation x → ¬ sensible x)
    : ¬ relation marriage := fun h => noSensibleRelation marriage h (universalSensible marriage sacrament)

/-- ST Suppl. 44.1. Avicenna and relations of equality (objection 3). -/
theorem two_distinct_subjects_yield_distinct_inhering_relations_when_the_bearer_can_be_recovered_from_each_relation
    (E F : Type)
    (first second : E)
    (relationIn : E → F)
    (bearer : F → E)
    (different : first ≠ second)
    (inherence : ∀ x, bearer (relationIn x) = x)
    : relationIn first ≠ relationIn second := fun h => different (by simpa only [inherence] using congrArg bearer h)

/-- ST Suppl. 44.1. Relational predication (contrary argument 1). -/
theorem reciprocal_spousal_predications_supply_the_two_terms_of_a_relation
    (E : Type)
    (first second : E)
    (husbandOf wifeOf : E → E → Prop)
    (reciprocallyDescribed : E → E → Prop)
    (relativeNames : husbandOf first second ∧ wifeOf second first)
    (mutualReference : ∀ x y, husbandOf x y → wifeOf y x → reciprocallyDescribed x y)
    : reciprocallyDescribed first second := mutualReference first second relativeNames.1 relativeNames.2

/-- ST Suppl. 44.1. Two in one flesh (contrary argument 2). -/
theorem a_scripturally_asserted_union_toward_one_thing_suffices_for_the_article_to_predicate_conjunction
    (E F : Type)
    (first second : E)
    (oneFlesh : F)
    (joinedIn : E → E → F → Prop)
    (conjoined : E → E → Prop)
    (genesis : joinedIn first second oneFlesh)
    (meaning : ∀ x y, (∃ t, joinedIn x y t) → conjoined x y)
    : conjoined first second := meaning first second ⟨oneFlesh, genesis⟩

/-- ST Suppl. 44.1. Formal principle and efficient cause (reply 1). -/
theorem identity_of_a_formal_bond_with_the_union_is_compatible_with_a_distinct_efficient_act
    (E : Type)
    (bond union consentAct : E)
    (produces : E → E → Prop)
    (formal : bond = union)
    (cause : produces consentAct union)
    (irreflexive : ∀ x, ¬ produces x x)
    : bond = union ∧ consentAct ≠ bond := ⟨formal, fun h => irreflexive union ((h.trans formal) ▸ cause)⟩

/-- ST Suppl. 44.1. Which element must be sensible? (reply 2). -/
theorem sensible_consent_can_cause_the_relation_without_making_that_relation_a_sensible_accident
    (E : Type)
    (words relation : E)
    (sensible : E → Prop)
    (produces : E → E → Prop)
    (outward : sensible words)
    (causal : produces words relation)
    (inward : ¬ sensible relation)
    : (∃ x, sensible x ∧ produces x relation) ∧ ¬ sensible relation := ⟨⟨words, outward, causal⟩, inward⟩

/-- ST Suppl. 44.1, reply 3. Projection on the end forgets the individual bearer. -/
theorem one_numerical_end_has_two_distinct_subject_borne_relations_when_the_two_bearers_differ
    (E F : Type) (first second : E) (shared : F) (different : first ≠ second) :
    (first, shared) ≠ (second, shared) ∧ (first, shared).2 = (second, shared).2 := by
  exact ⟨fun h => different (congrArg Prod.fst h), rfl⟩

/-- ST Suppl. 44.2. The proposed criterion of dignity (objection 1). -/
theorem paternal_naming_would_follow_from_the_objects_alleged_ranking_only_if_names_always_followed_that_ranking
    (E : Type)
    (father mother : E)
    (dignity : E → Nat)
    (preferredNameFrom : E → E → Prop)
    (historicalPremise : dignity mother < dignity father)
    (selection : ∀ x y, dignity y < dignity x → preferredNameFrom x y)
    : preferredNameFrom father mother := selection father mother historicalPremise

/-- ST Suppl. 44.2. A name drawn from a ceremony (objection 2). -/
theorem an_incidental_ceremony_cannot_name_marriage_if_every_name_must_name_an_essential_constituent
    (E : Type)
    (veiling : E)
    (essential appropriateNameSource : E → Prop)
    (ceremonial : ¬ essential veiling)
    (restricted : ∀ x, appropriateNameSource x → essential x)
    : ¬ appropriateNameSource veiling := fun h => ceremonial (restricted veiling h)

/-- ST Suppl. 44.2. Naming a species by its genus (objection 3). -/
theorem a_generic_feature_cannot_supply_a_proper_name_under_an_unqualified_rule_against_generic_names
    (E : Type)
    (conjunction : E)
    (genericFeature supportsProperName : E → Prop)
    (genus : genericFeature conjunction)
    (rule : ∀ x, genericFeature x → ¬ supportsProperName x)
    : ¬ supportsProperName conjunction := rule conjunction genus

/-- ST Suppl. 44.2. The authority of common speech (contrary argument 1). -/
theorem ordinary_linguistic_usage_supplies_evidence_for_the_three_attested_names
    (E : Type)
    (coniugium nuptiae matrimonium : E)
    (inUse admissible : E → Prop)
    (usus : inUse coniugium ∧ inUse nuptiae ∧ inUse matrimonium)
    (usageCriterion : ∀ word, inUse word → admissible word)
    : admissible coniugium ∧ admissible nuptiae ∧ admissible matrimonium := ⟨usageCriterion coniugium usus.1, usageCriterion nuptiae usus.2.1, usageCriterion matrimonium usus.2.2⟩

inductive MarriageExplanation where
  | essence | cause | effect
  deriving DecidableEq

inductive MarriageWord where
  | coniugium | nuptiae | matrimonium
  deriving DecidableEq

inductive MarriageDefinition where
  | lombardUnion | hughConsent | commonLife
  deriving DecidableEq

def marriageWordRespect : MarriageWord → MarriageExplanation
  | .coniugium => .essence
  | .nuptiae => .cause
  | .matrimonium => .effect

def marriageDefinitionRespect : MarriageDefinition → MarriageExplanation
  | .lombardUnion => .essence
  | .hughConsent => .cause
  | .commonLife => .effect

def definitionWithSameRespect : MarriageWord → MarriageDefinition
  | .coniugium => .lombardUnion
  | .nuptiae => .hughConsent
  | .matrimonium => .commonLife

theorem the_three_ordinary_names_and_the_three_definitional_perspectives_share_an_explicit_cause_essence_effect_scheme
    (word : MarriageWord) (account : MarriageDefinition) :
    marriageWordRespect word = marriageDefinitionRespect account ↔
    account = definitionWithSameRespect word := by
  cases word <;> cases account <;> decide

/-- ST Suppl. 44.2. Ranking and the work attributed to a parent (reply 1). -/
theorem a_name_tracking_the_authors_assigned_childrearing_role_can_differ_from_a_name_tracking_alleged_rank
    (E : Type)
    (mother father : E)
    (caregiving attributedRank : E → Nat)
    (historicalCare : caregiving father < caregiving mother)
    (historicalRanking : attributedRank mother < attributedRank father)
    : ¬ (∀ x y, caregiving x < caregiving y → attributedRank x < attributedRank y) := fun h => (Nat.lt_asymm historicalRanking) (h father mother historicalCare)

/-- ST Suppl. 44.2. Naming through what makes a thing known (reply 2). -/
theorem an_incidental_feature_can_make_an_essence_known_and_thus_provide_a_name
    (E : Type)
    (ceremony : E)
    (incidental helpsRecognize admissibleSource : E → Prop)
    (circumstance : incidental ceremony ∧ helpsRecognize ceremony)
    (functionOfNames : ∀ x, helpsRecognize x → admissibleSource x)
    : ∃ x, incidental x ∧ admissibleSource x := ⟨ceremony, circumstance.1, functionOfNames ceremony circumstance.2⟩

/-- ST Suppl. 44.2. Two reasons for a generic name (reply 3). -/
theorem two_different_reasons_can_explain_a_species_retaining_a_name_drawn_from_its_genus
    (E : Type)
    (accident animal marriage : E)
    (addsNoHigherFeature fullyRealizesGenus canBearGenericName : E → Prop)
    (examples : addsNoHigherFeature accident ∧ fullyRealizesGenus animal ∧ fullyRealizesGenus marriage)
    (firstReason : ∀ x, addsNoHigherFeature x → canBearGenericName x)
    (secondReason : ∀ x, fullyRealizesGenus x → canBearGenericName x)
    : canBearGenericName accident ∧ canBearGenericName animal ∧ canBearGenericName marriage := ⟨firstReason accident examples.1, secondReason animal examples.2.1, secondReason marriage examples.2.2⟩

/-- ST Suppl. 44.3. An apparent circle in Lombard’s definition (objection 1). -/
theorem the_definition_is_circular_if_marital_is_analyzed_by_the_very_marriage_it_is_used_to_define
    (E : Type)
    (marriage husband : E)
    (needsToDefine : E → E → Prop)
    (husbandByMarriage : needsToDefine husband marriage)
    (marriageByHusband : needsToDefine marriage husband)
    : ∃ x y, needsToDefine x y ∧ needsToDefine y x := ⟨marriage, husband, marriageByHusband, husbandByMarriage⟩

/-- ST Suppl. 44.3. Marital or uxorial (objection 2). -/
theorem reciprocal_status_does_not_select_the_adjective_from_either_party_without_a_further_asymmetry
    (E : Type)
    (husband wife : E)
    (related : E → E → Prop)
    (basisForNaming : E → Prop)
    (reciprocity : related husband wife ∧ related wife husband)
    (symmetricReason : ∀ x y, related x y → related y x → (basisForNaming x ↔ basisForNaming y))
    : basisForNaming husband ↔ basisForNaming wife := symmetricReason husband wife reciprocity.1 reciprocity.2

/-- ST Suppl. 44.3. The ambiguity of shared habit (objection 3). -/
theorem difference_in_individual_habits_undermines_a_common_life_definition_only_if_it_requires_identical_habits
    (E F : Type)
    (first second : E)
    (habits : E → F)
    (indivisibleCommonLife : E → E → Prop)
    (difference : habits first ≠ habits second)
    (identityReading : ∀ x y, indivisibleCommonLife x y → habits x = habits y)
    : ¬ indivisibleCommonLife first second := fun h => difference (identityReading first second h)

/-- ST Suppl. 44.3. The other definitions named in the question (objection 4). -/
theorem distinct_definitions_can_agree_on_the_thing_while_referring_to_different_explanatory_respects
    (E F : Type)
    (hugh commonLife : E)
    (marriage : F)
    (describes : E → F → Prop)
    (looksToCause : E → Prop)
    (sharedSubject : describes hugh marriage ∧ describes commonLife marriage)
    (perspectives : looksToCause hugh ∧ ¬ looksToCause commonLife)
    : (∃ x y, describes x marriage ∧ describes y marriage ∧ looksToCause x ∧ ¬ looksToCause y) := ⟨hugh, commonLife, sharedSubject.1, sharedSubject.2, perspectives⟩

/-- ST Suppl. 44.3. The articulation of Lombard’s definition. -/
theorem lombards_terms_restrict_the_genus_by_the_subject_the_common_end_and_the_endurance_of_the_bond
    (E F : Type)
    (couple : E)
    (maritalEnd : F)
    (legitimate enduring : E → Prop)
    (orderedToward : E → F → Prop)
    (qualifiesDescribedUnion : E → Prop)
    (definitionByUnion : ∀ x, qualifiesDescribedUnion x ↔ legitimate x ∧ orderedToward x maritalEnd ∧ enduring x)
    (subjectAndEnd : legitimate couple ∧ orderedToward couple maritalEnd)
    : qualifiesDescribedUnion couple ↔ enduring couple := ⟨fun h => ((definitionByUnion couple).mp h).2.2, fun h => (definitionByUnion couple).mpr ⟨subjectAndEnd.1, subjectAndEnd.2, h⟩⟩

/-- ST Suppl. 44.3. What is prior in itself and what is known first (reply 1). -/
theorem an_independent_account_of_the_office_allows_the_marital_adjective_to_be_expanded_without_using_the_word_being_defined
    (E F : Type)
    (people : E)
    (office : F)
    (orderedTo : E → F → Prop)
    (maritalAdjective satisfiesOffice : E → Prop)
    (expansion : ∀ x, maritalAdjective x ↔ orderedTo x office)
    (accountOfOffice : ∀ x, orderedTo x office ↔ satisfiesOffice x)
    : maritalAdjective people ↔ satisfiesOffice people := (expansion people).trans (accountOfOffice people)

/-- ST Suppl. 44.3. The source’s reading of the end (reply 2). -/
theorem the_preference_for_a_gendered_adjective_depends_on_the_authors_interpretation_of_the_end
    (E : Type)
    (husband wife : E)
    (specifiedFrom : E → Prop)
    (orderedFor : E → E → Prop)
    (paulineReading : orderedFor wife husband)
    (namingByEnd : ∀ x y, orderedFor x y → specifiedFrom y)
    : specifiedFrom husband := namingByEnd wife husband paulineReading

/-- ST Suppl. 44.3. Life shared at the level of a household (reply 3). -/
theorem a_shared_domestic_life_can_include_different_individual_actions
    (E F : Type)
    (first second : E)
    (sharedHousehold : E → E → Prop)
    (action : E → F)
    (partnership : sharedHousehold first second)
    (distinctActs : action first ≠ action second)
    : ¬ (∀ x y, sharedHousehold x y → action x = action y) := fun h => distinctActs (h first second partnership)

theorem the_definition_by_hugh_picks_out_cause_and_that_by_lombard_picks_out_essence :
    marriageDefinitionRespect .hughConsent = .cause ∧ marriageDefinitionRespect .lombardUnion = .essence ∧
    marriageDefinitionRespect .commonLife = .effect := ⟨rfl, rfl, rfl⟩

end Aquinas.Supplement
