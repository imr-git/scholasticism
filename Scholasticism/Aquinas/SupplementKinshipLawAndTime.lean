import Scholasticism.Aquinas.SupplementKinshipPathsAndDegrees

namespace Aquinas.Supplement

/-- ST Suppl. 54.3. Eve’s formation and the proposed maximum (objection 1). -/
theorem the_eve_example_would_defeat_every_lesser_bar_only_with_a_single_ordered_measure_of_relevant_kinship
    (E : Type)
    (firstPair : E)
    (closeness : E → Nat)
    (permitted : E → Prop)
    (genesis : permitted firstPair)
    (greatest : ∀ p, closeness p ≤ closeness firstPair)
    (transfer : ∀ x y, closeness x ≤ closeness y → permitted y → permitted x)
    : ∀ p, permitted p := fun p => transfer p firstPair (greatest p) genesis

/-- ST Suppl. 54.3. Scope of a norm and its observance (objection 2). -/
theorem a_counterexample_of_conduct_refutes_an_invariant_rule_only_if_every_community_observes_the_rule_it_has
    (E : Type)
    (population : E)
    (observesRule subjectToRule : E → Prop)
    (reportedConduct : ¬ observesRule population)
    (compliance : ∀ x, subjectToRule x → observesRule x)
    : ¬ (∀ x, subjectToRule x) := fun h => reportedConduct (compliance population (h population))

/-- ST Suppl. 54.3. The Digest on what nature teaches animals (objection 3). -/
theorem the_comparison_with_animal_conduct_presupposes_an_identical_rule_for_every_species
    (E : Type)
    (animal human : E)
    (practicePermitted : E → Prop)
    (animalCase : practicePermitted animal)
    (continuity : ∀ x y, practicePermitted x → practicePermitted y)
    : practicePermitted human := continuity animal human animalCase

/-- ST Suppl. 54.3. An objection from the ends of marriage (objection 4). -/
theorem the_absence_of_every_conflict_with_a_marital_good_would_remove_an_end_based_ground_of_prohibition
    (E : Type)
    (pair : E)
    (conflictsWithGood barred : E → Prop)
    (allegation : ¬ conflictsWithGood pair)
    (premise : ∀ x, barred x → conflictsWithGood x)
    : ¬ barred pair := fun h => allegation (premise pair h)

/-- ST Suppl. 54.3. Does a prior union assist any later union? (objection 5). -/
theorem kinship_proximity_would_always_favor_marriage_only_if_bonds_of_different_kinds_reinforced_one_another
    (E : Type)
    (pair : E)
    (alreadyClose fitForMarriage : E → Prop)
    (kinship : alreadyClose pair)
    (generalization : ∀ x, alreadyClose x → fitForMarriage x)
    : fitForMarriage pair := generalization pair kinship

/-- ST Suppl. 54.3. Gregory’s report within the contrary argument (contrary argument 1). -/
theorem the_contrary_from_gregory_requires_its_empirical_premise_about_the_good_of_children
    (E : Type)
    (pair : E)
    (hindersOffspring naturallyExcluded : E → Prop)
    (reportedExperience : hindersOffspring pair)
    (principalEnd : ∀ x, hindersOffspring x → naturallyExcluded x)
    : naturallyExcluded pair := principalEnd pair reportedExperience

/-- ST Suppl. 54.3. Leaving father and mother in Genesis 2 (contrary argument 2). -/
theorem the_reading_of_leaving_ones_parents_depends_on_an_exegetical_choice_between_household_and_marital_relations
    (E : Type)
    (departure : E)
    (householdSeparation excludesParentalMarriage : E → Prop)
    (reading : householdSeparation departure ∨ excludesParentalMarriage departure)
    (eliminated : ¬ householdSeparation departure)
    : excludesParentalMarriage departure := reading.elim (fun h => False.elim (eliminated h)) id

inductive GroundOfKinshipRestriction where
  | naturalParentalRelation | revealedHouseholdRule | positiveExtendedDegree
inductive EndInKinshipArgument where
  | upbringing | restraint | newFriendship
def groundAppealsTo : GroundOfKinshipRestriction → EndInKinshipArgument
  | .naturalParentalRelation => .upbringing
  | .revealedHouseholdRule => .restraint
  | .positiveExtendedDegree => .newFriendship

theorem the_three_grounds_of_the_kinship_rules_correspond_to_three_different_ends_assigned_to_marriage
    (x y : GroundOfKinshipRestriction) (sameEnd : groundAppealsTo x = groundAppealsTo y) : x = y := by
  cases x <;> cases y <;> cases sameEnd <;> rfl

/-- ST Suppl. 54.3. Divine formation and the relation of daughter (reply 1). -/
theorem material_origin_in_adam_and_the_absence_of_natural_generation_distinguish_eve_from_a_daughter
    (E : Type)
    (eve : E)
    (materialFromAdam naturallyGeneratedByAdam hisDaughter : E → Prop)
    (genesis : materialFromAdam eve)
    (extraordinaryFormation : ¬ naturallyGeneratedByAdam eve)
    (filiation : ∀ x, hisDaughter x → naturallyGeneratedByAdam x)
    : materialFromAdam eve ∧ ¬ hisDaughter eve := ⟨genesis, fun h => extraordinaryFormation (filiation eve h)⟩

/-- ST Suppl. 54.3. The author’s answer about divergent conduct (reply 2). -/
theorem failure_to_observe_a_rule_and_being_under_it_are_jointly_possible_in_the_authors_account_of_obscured_practical_judgment
    (E : Type)
    (community : E)
    (normApplies observes obscuredPracticalJudgment : E → Prop)
    (norm : normApplies community)
    (textExplanation : obscuredPracticalJudgment community ∧ ¬ observes community)
    : (∃ x, normApplies x ∧ ¬ observes x) ∧ ¬ (∀ x, normApplies x → observes x) := ⟨⟨community, norm, textExplanation.2⟩, fun h => textExplanation.2 (h community norm)⟩

/-- ST Suppl. 54.3. Duration of filial obligations in the author’s comparison (reply 3). -/
theorem common_sexual_reproduction_is_compatible_with_different_durations_of_parental_reverence_in_the_authors_comparison
    (E : Type)
    (human animal : E)
    (reproduces lifelongParentalReverence : E → Prop)
    (shared : reproduces human ∧ reproduces animal)
    (comparison : lifelongParentalReverence human ∧ ¬ lifelongParentalReverence animal)
    : (∃ x, reproduces x ∧ lifelongParentalReverence x) ∧ (∃ x, reproduces x ∧ ¬ lifelongParentalReverence x) := ⟨⟨human, shared.1, comparison.1⟩, ⟨animal, shared.2, comparison.2⟩⟩

/-- ST Suppl. 54.3. Identity and likeness as a logical counterexample (reply 5). -/
theorem two_kinds_of_union_need_not_be_jointly_instantiable_even_under_the_objectors_example_of_closeness
    (E : Type)
    (x : E)
    (similar : E → E → Prop)
    (similarityRequiresDifference : ∀ a b, similar a b → a ≠ b)
    : ¬ similar x x := fun h => similarityRequiresDifference x x h rfl

/-- ST Suppl. 54.4. What God has joined in Matthew 19 (objection 1). -/
theorem absence_of_a_directly_revealed_prohibition_yields_divine_union_only_with_the_objectors_extra_premise
    (E : Type)
    (pair : E)
    (expresslyForbidden divinelyJoined maySeparate : E → Prop)
    (unmentioned : ¬ expresslyForbidden pair)
    (interpretation : ∀ x, ¬ expresslyForbidden x → divinelyJoined x)
    (matthew : ∀ x, divinelyJoined x → ¬ maySeparate x)
    : ¬ maySeparate pair := matthew pair (interpretation pair unmentioned)

/-- ST Suppl. 54.4. Regulation of baptism and of a marital contract (objection 2). -/
theorem the_absence_of_an_ecclesial_bar_to_baptism_transfers_to_marriage_only_on_an_assumed_uniformity_of_sacramental_regulation
    (E : Type)
    (baptism marriage : E)
    (ecclesialCapacityRule : E → Prop)
    (baptismalExample : ¬ ecclesialCapacityRule baptism)
    (assumedParity : ecclesialCapacityRule marriage → ecclesialCapacityRule baptism)
    : ¬ ecclesialCapacityRule marriage := fun h => baptismalExample (assumedParity h)

/-- ST Suppl. 54.4. The continuing existence of the relationship (objection 3). -/
theorem invariance_of_a_natural_relationship_would_fix_legal_eligibility_only_if_every_degree_had_an_invariable_natural_effect
    (E : Type)
    (pair : E)
    (relatedAtBothTimes barredAtFirst barredAtSecond : E → Prop)
    (kinship : relatedAtBothTimes pair)
    (earlier : barredAtFirst pair)
    (naturalNecessity : ∀ x, relatedAtBothTimes x → barredAtFirst x → barredAtSecond x)
    : barredAtSecond pair := naturalNecessity pair kinship earlier

/-- ST Suppl. 54.4. Four elements, six ages and seven days (objection 4). -/
theorem rejecting_numerical_analogies_would_undermine_the_statute_only_if_they_were_its_only_possible_ground
    (E : Type)
    (statute : E)
    (onlyNumerical sufficientReason validRule : E → Prop)
    (allegation : onlyNumerical statute)
    (insufficiency : ∀ x, onlyNumerical x → ¬ sufficientReason x)
    (legalRequirement : ∀ x, validRule x → sufficientReason x)
    : ¬ validRule statute := fun h => insufficiency statute allegation (legalRequirement statute h)

/-- ST Suppl. 54.4. Constant ends and changing circumstances (objection 5). -/
theorem unchanging_ends_would_imply_unchanging_limits_only_if_no_other_circumstance_were_relevant
    (E F : Type)
    (earlier later : E)
    (ends : E → F)
    (limit : E → Nat)
    (constantEnds : ends earlier = ends later)
    (exhaustive : ∀ x y, ends x = ends y → limit x = limit y)
    : limit earlier = limit later := exhaustive earlier later constantEnds

/-- ST Suppl. 54.4. A supposed retroactive change of kind (objection 6). -/
theorem a_single_contract_would_receive_incompatible_verdicts_if_every_subsequent_statute_were_retroactive
    (E : Type)
    (contract : E)
    (validAtFormation validLater : E → Prop)
    (initial : validAtFormation contract)
    (conflictingRule : ¬ validLater contract)
    (retrospectiveEquivalence : ∀ x, validAtFormation x ↔ validLater x)
    : False := conflictingRule ((retrospectiveEquivalence contract).mp initial)

/-- ST Suppl. 54.4. The example of an aunt and a niece (objection 7). -/
theorem imitation_of_old_law_fixes_the_avuncular_asymmetry_only_if_the_later_rule_repeats_each_earlier_determination
    (E : Type)
    (aunt niece : E)
    (oldBar newBar : E → Prop)
    (olderDistinction : oldBar aunt ∧ ¬ oldBar niece)
    (exactImitation : ∀ x, newBar x ↔ oldBar x)
    : newBar aunt ∧ ¬ newBar niece := ⟨(exactImitation aunt).mpr olderDistinction.1, fun h => olderDistinction.2 ((exactImitation niece).mp h)⟩

/-- ST Suppl. 54.4. Hearing the disciples (contrary argument 1). -/
theorem accepting_the_authority_claim_applies_a_positive_precept_even_where_the_old_law_did_not_specify_the_degree
    (E : Type)
    (degree : E)
    (commandedByChurch barredByOldLaw binding : E → Prop)
    (newPrecept : commandedByChurch degree)
    (oldLaw : ¬ barredByOldLaw degree)
    (delegatedAuthority : ∀ x, commandedByChurch x → binding x)
    : binding degree ∧ ¬ barredByOldLaw degree := ⟨delegatedAuthority degree newPrecept, oldLaw⟩

/-- ST Suppl. 54.4. An argument from the earlier civil jurisdiction (contrary argument 2). -/
theorem the_comparison_with_former_civil_law_presupposes_a_transfer_of_jurisdiction_over_the_determination_of_degrees
    (E : Type)
    (earlierCivil laterEcclesial : E)
    (governsMarriage mayDetermineDegrees : E → Prop)
    (earlier : governsMarriage earlierCivil ∧ mayDetermineDegrees earlierCivil)
    (later : governsMarriage laterEcclesial)
    (jurisdictionalParallel : ∀ x y, governsMarriage x → mayDetermineDegrees x → governsMarriage y → mayDetermineDegrees y)
    : mayDetermineDegrees laterEcclesial := jurisdictionalParallel earlierCivil laterEcclesial earlier.1 earlier.2 later

/-- ST Suppl. 54.4. The scope of binding precepts (reply 1). -/
theorem the_obligation_assigned_to_an_ecclesial_precept_can_block_the_objectors_inference_to_divine_joining
    (E : Type)
    (pair : E)
    (violatesEcclesialPrecept violatesBindingPrecept divinelyJoined : E → Prop)
    (caseAtIssue : violatesEcclesialPrecept pair)
    (authority : ∀ x, violatesEcclesialPrecept x → violatesBindingPrecept x)
    (condition : ∀ x, divinelyJoined x → ¬ violatesBindingPrecept x)
    : ¬ divinelyJoined pair := fun h => condition pair h (authority pair caseAtIssue)

/-- ST Suppl. 54.4. Marriage as sacrament and office (reply 2). -/
theorem the_additional_character_of_marriage_as_a_contract_and_office_supplies_a_basis_for_different_regulation
    (E : Type)
    (marriage baptism : E)
    (sacrament regulatedAsOffice : E → Prop)
    (marriageCase : sacrament marriage ∧ regulatedAsOffice marriage)
    (baptismCase : sacrament baptism ∧ ¬ regulatedAsOffice baptism)
    : (∃ x, sacrament x ∧ regulatedAsOffice x) ∧ ¬ (∀ x, sacrament x → regulatedAsOffice x) := ⟨⟨marriage, marriageCase⟩, fun h => baptismCase.2 (h baptism baptismCase.1)⟩

/-- ST Suppl. 54.4. The fixed degree and the variable effect (reply 3). -/
theorem a_stable_degree_of_five_can_change_its_prospective_eligibility_when_a_seven_degree_limit_becomes_four
    (degree : Nat)
    (fifth : degree = 5)
    : degree ≤ 7 ∧ ¬ degree ≤ 4 := by omega

/-- ST Suppl. 54.4. Accommodation and necessity (reply 4). -/
theorem a_numerical_correspondence_classed_as_fitting_does_not_itself_prove_a_necessary_causal_explanation
    (E : Type)
    (analogy : E)
    (fitting necessitates : E → Prop)
    (textualAssessment : fitting analogy ∧ ¬ necessitates analogy)
    : ¬ (∀ x, fitting x → necessitates x) := fun h => textualAssessment.2 (h analogy textualAssessment.1)

/-- ST Suppl. 54.4. Different circumstances across the periods (reply 5). -/
theorem a_change_in_the_balance_of_enforcement_cost_and_extended_friendship_can_change_the_case_for_a_degree_limit
    (E : Type)
    (earlier later : E)
    (benefit difficulty : E → Nat)
    (older : difficulty earlier < benefit earlier)
    (laterPeriod : benefit later ≤ difficulty later)
    : (∃ t, difficulty t < benefit t) ∧ ¬ (∀ t, difficulty t < benefit t) := ⟨⟨earlier, older⟩, fun h => (Nat.not_lt_of_ge laterPeriod) (h later)⟩

structure DatedMarriageAttempt where
  collateralDegree : Nat
  prohibitedThroughAtContract : Nat
def clearsDegreeRule (attempt : DatedMarriageAttempt) : Prop :=
  attempt.prohibitedThroughAtContract < attempt.collateralDegree

theorem a_change_of_statute_changes_a_fresh_fifth_degree_contract_without_changing_the_original_contract :
    clearsDegreeRule ⟨5, 4⟩ ∧ ¬ clearsDegreeRule ⟨5, 7⟩ ∧
    (∀ laterLimit : Nat, (⟨5, 4⟩ : DatedMarriageAttempt).prohibitedThroughAtContract = 4 ∧
      (clearsDegreeRule ⟨5, laterLimit⟩ ↔ laterLimit < 5)) := by
  refine ⟨by unfold clearsDegreeRule; decide, by unfold clearsDegreeRule; decide, ?_⟩
  exact fun _ => ⟨rfl, Iff.rfl⟩

/-- ST Suppl. 54.4. Friendship as the object of the later rule (reply 7). -/
theorem equal_barriers_for_avuncular_relatives_follow_from_a_threshold_met_on_both_sides_of_the_authors_friendship_comparison
    (E : Type)
    (uncle nephew : E)
    (concern : E → Nat)
    (threshold : Nat)
    (olderSide : threshold ≤ concern uncle)
    (comparison : concern uncle ≤ concern nephew)
    : threshold ≤ concern uncle ∧ threshold ≤ concern nephew := ⟨olderSide, Nat.le_trans olderSide comparison⟩

end Aquinas.Supplement
