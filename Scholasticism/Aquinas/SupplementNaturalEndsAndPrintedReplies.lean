import Scholasticism.Aquinas.SupplementTimeAndCircumstances

namespace Aquinas.Supplement

/-- ST Suppl. 65.1. Augustine on an earlier custom (objection 1). -/
theorem the_appeal_to_custom_requires_treating_the_disputed_norm_as_having_the_same_status_as_a_first_precept
    (E : Type)
    (arrangement : E)
    (onceBlameless contraryToFirstPrecept : E → Prop)
    (olderCustom : onceBlameless arrangement)
    (invariance : ∀ x, contraryToFirstPrecept x → ¬ onceBlameless x)
    : ¬ contraryToFirstPrecept arrangement := fun h => invariance arrangement h olderCustom

/-- ST Suppl. 65.1. Augustine’s claim about a command (objection 2). -/
theorem the_absence_of_a_written_prohibition_excludes_a_natural_precept_only_if_every_such_precept_has_already_been_enacted
    (E : Type)
    (norm : E)
    (expresslySanctioned naturallyDirected : E → Prop)
    (earlierAbsence : ¬ expresslySanctioned norm)
    (allegedNecessity : ∀ x, naturallyDirected x → expresslySanctioned x)
    : ¬ naturallyDirected norm := fun h => earlierAbsence (allegedNecessity norm h)

/-- ST Suppl. 65.1. The principal end considered in isolation (objection 3). -/
theorem an_arrangement_that_allows_generation_refutes_a_claim_of_impossibility_of_generation_but_says_nothing_by_itself_about_other_ends
    (E : Type)
    (arrangement : E)
    (generationPossible principallyFrustratedByLossOfGeneration : E → Prop)
    (possible : generationPossible arrangement)
    (obstruction : ∀ x, principallyFrustratedByLossOfGeneration x → ¬ generationPossible x)
    : ¬ principallyFrustratedByLossOfGeneration arrangement := fun h => obstruction arrangement h possible

/-- ST Suppl. 65.1. The definition in the Digest (objection 4). -/
theorem a_single_species_with_a_different_practice_refutes_a_proposed_uniform_pattern_across_all_animals
    (E : Type)
    (species : E)
    (animalSpecies oneToOne : E → Prop)
    (counterexample : animalSpecies species ∧ ¬ oneToOne species)
    : ¬ (∀ x, animalSpecies x → oneToOne x) := fun h => counterexample.2 (h species counterexample.1)

/-- ST Suppl. 65.1. Aristotle’s artisan analogy (objection 5). -/
theorem the_artisan_analogy_demonstrates_the_possibility_of_one_agent_with_several_objects_without_deciding_marital_cooperation
    (E : Type)
    (artisan first second : E)
    (worksOn : E → E → Prop)
    (differentObjects : first ≠ second)
    (worksOnBoth : worksOn artisan first ∧ worksOn artisan second)
    : ∃ actor x y, x ≠ y ∧ worksOn actor x ∧ worksOn actor y := ⟨artisan, first, second, differentObjects, worksOnBoth⟩

/-- ST Suppl. 65.1. Two in one flesh in Genesis (contrary argument 1). -/
theorem what_is_present_at_creation_need_not_be_indispensable_to_the_principal_end_alone
    (E : Type)
    (good : E)
    (presentAtCreation requiredForPrincipalEnd facilitatesSecondaryEnd : E → Prop)
    (institution : presentAtCreation good)
    (secondary : facilitatesSecondaryEnd good)
    (primaryStillPossible : ¬ requiredForPrincipalEnd good)
    : (presentAtCreation good ∧ facilitatesSecondaryEnd good) ∧ ¬ requiredForPrincipalEnd good := ⟨⟨institution, secondary⟩, primaryStillPossible⟩

/-- ST Suppl. 65.1. The second contrary on undertaking the impossible (contrary argument 2). -/
theorem simultaneous_unconditional_promises_conflict_when_the_two_performances_cannot_coincide
    (E : Type)
    (occasion : E)
    (firstDue secondDue allDemandsMet : E → Prop)
    (bothDemand : firstDue occasion ∧ secondDue occasion)
    (incompatible : ∀ x, firstDue x → secondDue x → ¬ allDemandsMet x)
    : ¬ allDemandsMet occasion := incompatible occasion bothDemand.1 bothDemand.2

/-- ST Suppl. 65.1. The third contrary on reciprocity (contrary argument 3). -/
theorem the_golden_rule_objection_uses_equivalence_of_the_two_role_reversals_in_addition_to_aversion_to_one_of_them
    (E : Type)
    (first reverseSituation : E)
    (rejects ethicallyExcluded : E → Prop)
    (equivalentReversal : E → E → Prop)
    (ownAversion : rejects reverseSituation)
    (rolesCompared : equivalentReversal reverseSituation first)
    (reciprocityAsStated : ∀ x y, rejects x → equivalentReversal x y → ethicallyExcluded y)
    : ethicallyExcluded first := reciprocityAsStated reverseSituation first ownAversion rolesCompared

/-- ST Suppl. 65.1. The fourth contrary on jealousy (contrary argument 4). -/
theorem the_argument_from_jealousy_assumes_that_the_natural_aversion_alleged_in_the_case_establishes_a_natural_law_prohibition
    (E : Type)
    (sharing : E)
    (contraryToNaturalAversion contraryToLaw : E → Prop)
    (allegedAffect : contraryToNaturalAversion sharing)
    (majorPremise : ∀ x, contraryToNaturalAversion x → contraryToLaw x)
    : contraryToLaw sharing := majorPremise sharing allegedAffect

inductive EndObstruction where | absent | hinders | prevents
inductive NaturalPreceptAssessment where | noObstruction | derivedPrecept | primaryPrecept
def classificationByEnds (primary secondary : EndObstruction) : NaturalPreceptAssessment :=
  match primary, secondary with
  | .prevents, _ => .primaryPrecept
  | .absent, .absent => .noObstruction
  | _, _ => .derivedPrecept
theorem complete_obstruction_of_the_primary_end_and_partial_or_secondary_obstructions_yield_different_levels_of_natural_precept
    (primary secondary : EndObstruction) :
    (classificationByEnds primary secondary = .primaryPrecept ↔ primary = .prevents) ∧
    (classificationByEnds primary secondary = .noObstruction ↔ primary = .absent ∧ secondary = .absent) ∧
    classificationByEnds .absent .hinders = .derivedPrecept := by
  cases primary <;> cases secondary <;> simp [classificationByEnds]

/-- ST Suppl. 65.1. Custom and practical conclusions (reply 1). -/
theorem first_precepts_and_conclusions_differ_in_the_influence_granted_to_custom
    (E : Type)
    (first derived : E)
    (variesWithCustom : E → Prop)
    (stableFirst : ¬ variesWithCustom first)
    (variableConclusion : variesWithCustom derived)
    : first ≠ derived := fun h => stableFirst (h ▸ variableConclusion)

/-- ST Suppl. 65.1. Derivability and a coercive sanction (reply 2). -/
theorem derivation_from_natural_principles_does_not_suffice_for_the_special_coercive_force_assigned_to_positive_enactment
    (E : Type)
    (rule : E)
    (naturallyDerived enacted coerciveInSpecifiedSense : E → Prop)
    (derivation : naturallyDerived rule)
    (noEnactment : ¬ enacted rule)
    (positiveRequirement : ∀ x, coerciveInSpecifiedSense x → enacted x)
    : naturallyDerived rule ∧ ¬ coerciveInSpecifiedSense rule := ⟨derivation, fun h => noEnactment (positiveRequirement rule h)⟩

/-- ST Suppl. 65.1. Three senses of natural right (reply 4). -/
theorem the_three_senses_of_natural_right_do_not_give_the_same_classification_to_plural_marriage_in_the_authors_account
    (E : Type)
    (practice : E)
    (againstSpeciesDirectedReason againstDivinelyGivenLaw againstCommonAnimalRule : E → Prop)
    (firstSense : againstSpeciesDirectedReason practice)
    (secondSense : againstDivinelyGivenLaw practice)
    (narrowestSense : ¬ againstCommonAnimalRule practice)
    : (againstSpeciesDirectedReason practice ∧ againstDivinelyGivenLaw practice) ∧ ¬ againstCommonAnimalRule practice := ⟨⟨firstSense, secondSense⟩, narrowestSense⟩

/-- ST Suppl. 65.1. The answer to the first contrary (reply 6). -/
theorem being_given_in_an_unimpaired_original_state_can_mark_a_secondary_perfection_without_showing_it_necessary_for_the_primary_end
    (E : Type)
    (originalFeature : E)
    (givenInOriginalState helpsSecondaryEnd neededForMainEnd : E → Prop)
    (fittingness : givenInOriginalState originalFeature ∧ helpsSecondaryEnd originalFeature)
    (notNecessaryForMain : ¬ neededForMainEnd originalFeature)
    : ¬ (∀ x, givenInOriginalState x → neededForMainEnd x) ∧ helpsSecondaryEnd originalFeature := ⟨fun h => notNecessaryForMain (h originalFeature fittingness.1), fittingness.2⟩

/-- ST Suppl. 65.1. Printed reply to the second contrary. -/
theorem the_time_needed_for_generation_is_distinct_from_a_universal_temporal_claim_under_the_remedial_end
    (E : Type)
    (occasion : E)
    (generationRequires remedialAccountRequires : E → Prop)
    (outsideGenerativeNecessity : ¬ generationRequires occasion)
    (otherEnd : remedialAccountRequires occasion)
    : ¬ (∀ t, remedialAccountRequires t → generationRequires t) := fun h => outsideGenerativeNecessity (h occasion otherEnd)

/-- ST Suppl. 65.1. Printed reply to the third contrary. -/
theorem the_printed_proportionality_reply_needs_an_additional_difference_in_upbringing_to_assign_unequal_primary_end_obstructions
    (E : Type)
    (first reversedCase : E)
    (preservesGeneration preservesUpbringing certaintyOfPaternity : E → Prop)
    (generationInFirst : preservesGeneration first)
    (educationInFirst : preservesUpbringing first)
    (generationStillPossible : preservesGeneration reversedCase)
    (allegedUncertainty : ¬ certaintyOfPaternity reversedCase)
    (paternalCareAssumption : ∀ x, preservesUpbringing x → certaintyOfPaternity x)
    : (preservesGeneration first ∧ preservesUpbringing first) ∧ (preservesGeneration reversedCase ∧ ¬ preservesUpbringing reversedCase) := ⟨⟨generationInFirst, educationInFirst⟩, generationStillPossible, fun h => allegedUncertainty (paternalCareAssumption reversedCase h)⟩

/-- ST Suppl. 65.1. Printed reply to the fourth contrary. -/
theorem the_attributed_difference_in_jealousy_depends_on_a_claim_relating_cognitive_judgment_to_appetitive_aversion
    (E : Type)
    (first reversedCase : E)
    (assessedContrariety feltAversion : E → Nat)
    (authorCompares : assessedContrariety first < assessedContrariety reversedCase)
    (appetiteFollowsCognition : ∀ x y, assessedContrariety x < assessedContrariety y → feltAversion x < feltAversion y)
    : feltAversion first < feltAversion reversedCase := appetiteFollowsCognition first reversedCase authorCompares

end Aquinas.Supplement
