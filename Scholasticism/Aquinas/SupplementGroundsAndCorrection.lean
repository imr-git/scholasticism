import Scholasticism.Aquinas.SupplementProfessionAndBond

namespace Aquinas.Supplement

/-- ST Suppl. 62.1. Retaliation and intention (objection 1). -/
theorem a_general_prohibition_on_retaliation_reaches_separation_only_if_its_intention_really_is_retaliatory
    (E : Type)
    (action : E)
    (retaliation permissible : E → Prop)
    (allegedIntention : retaliation action)
    (prohibition : ∀ x, retaliation x → ¬ permissible x)
    : ¬ permissible action := prohibition action allegedIntention

/-- ST Suppl. 62.1. The offense of both parties together (objection 2). -/
theorem a_greater_total_offense_implies_a_stronger_case_for_separation_only_if_the_standing_of_the_accuser_is_ignored
    (E : Type)
    (both one : E)
    (wrong : E → Nat)
    (mayProceed : E → Prop)
    (ranking : wrong one < wrong both)
    (bothDisqualified : ¬ mayProceed both)
    (proposed : ∀ x y, wrong x < wrong y → mayProceed x → mayProceed y)
    : ¬ mayProceed one := fun h => bothDisqualified (proposed one both ranking h)

/-- ST Suppl. 62.1. A greater offense in another respect (objection 3). -/
theorem absolute_gravity_orders_faults_without_determining_which_directly_injure_a_particular_good_of_marriage
    (E : Type)
    (first second : E)
    (totalGravity : E → Nat)
    (grounds : E → Prop)
    (ranking : totalGravity first < totalGravity second)
    (noGround : ¬ grounds second)
    (assumedScale : ∀ x y, totalGravity x < totalGravity y → grounds x → grounds y)
    : ¬ grounds first := fun h => noGround (assumedScale first second ranking h)

/-- ST Suppl. 62.1. An objection about the choice of an example (objection 4). -/
theorem greater_remoteness_from_a_good_entails_greater_prominence_in_a_text_only_with_an_additional_selection_rule
    (E : Type)
    (namedOffense otherOffense : E)
    (degreeOfDeparture : E → Nat)
    (deservesMention : E → Prop)
    (statedComparison : degreeOfDeparture namedOffense < degreeOfDeparture otherOffense)
    (namedGround : deservesMention namedOffense)
    (editorialRule : ∀ x y, degreeOfDeparture x < degreeOfDeparture y → deservesMention x → deservesMention y)
    : deservesMention otherOffense := editorialRule namedOffense otherOffense statedComparison namedGround

/-- ST Suppl. 62.1. The exception in Matthew 5 (contrary argument 1). -/
theorem the_exception_in_matthew_qualifies_the_prohibition_of_dismissal_without_stating_a_permission_to_remarry
    (E : Type)
    (caseAtIssue : E)
    (fallsUnderException maySeparate : E → Prop)
    (withinClause : fallsUnderException caseAtIssue)
    (reading : ∀ x, fallsUnderException x → maySeparate x)
    : maySeparate caseAtIssue := reading caseAtIssue withinClause

/-- ST Suppl. 62.1. Fidelity owed between the spouses (contrary argument 2). -/
theorem the_reciprocity_argument_uses_the_breach_of_fidelity_and_a_rule_relating_the_breach_to_the_other_spouses_owed_performance
    (E : Type)
    (spouse other : E)
    (breaksFaith owesPerformance : E → E → Prop)
    (breach : breaksFaith spouse other)
    (reciprocity : ∀ x y, breaksFaith x y → ¬ owesPerformance y x)
    : ¬ owesPerformance other spouse := reciprocity spouse other breach

inductive ExceptionToSeparation where
  | noneReported | spousesBothAtFault | claimantResponsible | reasonableBeliefOfDeath
  | mistakenIdentity | assault | subsequentReconciliation | previousRepudiation
def separationOnAllegedGround (established : Bool) (circumstances : ExceptionToSeparation) : Bool :=
  match circumstances with
  | .noneReported => established
  | _ => false
theorem the_seven_exceptions_preclude_dismissal_even_when_the_alleged_marital_ground_is_invoked
    (established : Bool) (circumstances : ExceptionToSeparation) :
    separationOnAllegedGround established circumstances = true ↔
      established = true ∧ circumstances = .noneReported := by
  cases circumstances <;> simp [separationOnAllegedGround]

/-- ST Suppl. 62.1. The intentions named by the author (reply 1). -/
theorem the_motive_of_vengeance_is_distinct_from_any_of_the_three_other_ends_the_reply_lists
    (E : Type)
    (evadingComplicity correction certaintyOfDescent vengeance : E)
    (approvedEnd : E → Prop)
    (threeEnds : approvedEnd evadingComplicity ∧ approvedEnd correction ∧ approvedEnd certaintyOfDescent)
    (vengeanceExcluded : ¬ approvedEnd vengeance)
    : evadingComplicity ≠ vengeance ∧ correction ≠ vengeance ∧ certaintyOfDescent ≠ vengeance := ⟨fun h => vengeanceExcluded (h ▸ threeEnds.1), fun h => vengeanceExcluded (h ▸ threeEnds.2.1), fun h => vengeanceExcluded (h ▸ threeEnds.2.2)⟩

/-- ST Suppl. 62.1. Standing and reciprocal fault (reply 2). -/
theorem when_both_possible_accusers_are_disqualified_there_exists_no_spouse_with_standing_to_proceed
    (E : Type)
    (husband wife : E)
    (eligible : E → Prop)
    (firstExcluded : ¬ eligible husband)
    (secondExcluded : ¬ eligible wife)
    : ¬ (∃ x, (x = husband ∨ x = wife) ∧ eligible x) := fun ⟨_, casesOfSpouse, hx⟩ => casesOfSpouse.elim (fun h => firstExcluded (h ▸ hx)) (fun h => secondExcluded (h ▸ hx))

/-- ST Suppl. 62.1. Offenses against the goods of marriage (reply 3). -/
theorem one_instance_satisfies_the_bodily_ground_while_the_spiritual_ground_requires_a_habit_evidencing_persistence
    (E : Type)
    (bodily religious : E)
    (singleAct persistentHabit eligibleGround : E → Prop)
    (oneBodilyAct : singleAct bodily)
    (religiousInstanceOnly : ¬ persistentHabit religious)
    (bodilyRule : singleAct bodily → eligibleGround bodily)
    (religiousRule : eligibleGround religious → persistentHabit religious)
    : eligibleGround bodily ∧ ¬ eligibleGround religious := ⟨bodilyRule oneBodilyAct, fun h => religiousInstanceOnly (religiousRule h)⟩

/-- ST Suppl. 62.1. Which cases the source mentions (reply 4). -/
theorem admissibility_as_a_ground_can_survive_the_absence_of_explicit_mention
    (E : Type)
    (otherGround : E)
    (mentioned acceptedGround : E → Prop)
    (authorIncludes : acceptedGround otherGround)
    (leftImplicit : ¬ mentioned otherGround)
    : ¬ (∀ x, acceptedGround x → mentioned x) := fun h => leftImplicit (h otherGround authorIncludes)

/-- ST Suppl. 62.2. A duty and its proposed means (objection 1). -/
theorem an_obligatory_end_requires_a_particular_means_only_if_that_means_is_indispensable
    (E : Type)
    (correction separation : E)
    (obligatory : E → Prop)
    (requiredFor : E → E → Prop)
    (endRequired : obligatory correction)
    (soleMeans : requiredFor separation correction)
    (transfers : ∀ x y, obligatory y → requiredFor x y → obligatory x)
    : obligatory separation := transfers separation correction endRequired soleMeans

/-- ST Suppl. 62.2. The alleged consent of a spouse who remains (objection 2). -/
theorem the_inference_from_retaining_a_spouse_to_consenting_to_the_offense_requires_that_the_spouse_remain_unamended
    (E : Type)
    (spouse : E)
    (retains consents sharesBlame : E → Prop)
    (retention : retains spouse)
    (assumedConsent : ∀ x, retains x → consents x)
    (complicity : ∀ x, consents x → sharesBlame x)
    : sharesBlame spouse := complicity spouse (assumedConsent spouse retention)

/-- ST Suppl. 62.2. The scope of Paul’s description (objection 3). -/
theorem the_pauline_inference_depends_on_classifying_the_present_union_under_the_description_used_in_first_corinthians
    (E : Type)
    (union : E)
    (joinedAsProstitute oneBodyThere memberOfChrist : E → Prop)
    (classification : joinedAsProstitute union)
    (firstCorinthians : ∀ x, joinedAsProstitute x → oneBodyThere x)
    (incompatibility : ∀ x, oneBodyThere x → ¬ memberOfChrist x)
    : ¬ memberOfChrist union := incompatibility union (firstCorinthians union (classification))

/-- ST Suppl. 62.2. The analogy from discovery of consanguinity (objection 4). -/
theorem two_grounds_with_different_effects_on_the_marital_bond_do_not_support_an_automatic_transfer_of_all_consequences
    (E : Type)
    (kinship adultery : E)
    (invalidatesBond : E → Prop)
    (kinshipCase : invalidatesBond kinship)
    (adulteryCase : ¬ invalidatesBond adultery)
    : kinship ≠ adultery := fun h => adulteryCase (h ▸ kinshipCase)

/-- ST Suppl. 62.2. Two senses of permission in the gloss (contrary argument 1). -/
theorem permission_excludes_a_binding_precept_only_if_the_word_permission_is_given_an_exclusive_sense
    (E : Type)
    (act : E)
    (permitted commanded : E → Prop)
    (gloss : permitted act)
    (exclusiveReading : ∀ x, permitted x → ¬ commanded x)
    : ¬ commanded act := exclusiveReading act gloss

/-- ST Suppl. 62.2. Forgiveness of a personal wrong (contrary argument 2). -/
theorem the_power_to_remit_an_offense_against_oneself_reaches_total_remission_only_if_there_are_no_additional_interests
    (E : Type)
    (spouse : E)
    (exclusivelyPersonal remittable : E → Prop)
    (assumedScope : exclusivelyPersonal spouse)
    (personalClaim : ∀ x, exclusivelyPersonal x → remittable x)
    : remittable spouse := personalClaim spouse assumedScope

/-- ST Suppl. 62.2. An alternative to separation (reply 1). -/
theorem availability_of_another_sufficient_corrective_means_precludes_necessity_of_separation_as_the_only_means
    (E : Type)
    (speech separation : E)
    (canCorrect : E → Prop)
    (readyToAmend : canCorrect speech)
    (distinct : speech ≠ separation)
    : ¬ (∀ x, canCorrect x → x = separation) := fun h => distinct (h speech readyToAmend)

/-- ST Suppl. 62.2. Continuing wrongdoing and prior amendment (reply 2). -/
theorem retaining_a_spouse_who_has_amended_is_a_counterexample_to_an_unconditional_presumption_of_complicity
    (E : Type)
    (spouse : E)
    (retains endorsesFault : E → Prop)
    (afterAmendment : retains spouse ∧ ¬ endorsesFault spouse)
    : ¬ (∀ x, retains x → endorsesFault x) := fun h => afterAmendment.2 (h spouse afterAmendment.1)

/-- ST Suppl. 62.2. Two readings of the same Scriptural objection (reply 3). -/
theorem either_amendment_or_the_marital_description_blocks_the_objections_application_of_pauls_term
    (E : Type)
    (person union : E)
    (appliesPastDescription joinedUnderThatDescription classifiedByFirstRoute classifiedBySecondRoute : E → Prop)
    (repented : ¬ appliesPastDescription person)
    (maritalRelation : ¬ joinedUnderThatDescription union)
    (firstReading : ∀ x, classifiedByFirstRoute x → appliesPastDescription person)
    (otherReading : ∀ x, classifiedBySecondRoute x → joinedUnderThatDescription x)
    : ¬ classifiedByFirstRoute union ∧ ¬ classifiedBySecondRoute union := ⟨fun h => repented (firstReading union h), fun h => maritalRelation (otherReading union h)⟩

/-- ST Suppl. 62.2. The bond and an additional circumstance (reply 4). -/
theorem a_persisting_bond_leaves_the_ordinary_act_licit_in_itself_while_a_further_ground_may_affect_its_moral_status
    (E : Type)
    (act : E)
    (licitInItself blameByComplicity : E → Prop)
    (ordinaryGround : licitInItself act)
    (incidentalGround : blameByComplicity act)
    : ¬ (∀ x, licitInItself x → ¬ blameByComplicity x) := fun h => h act ordinaryGround incidentalGround

/-- ST Suppl. 62.2. The fifth answer addresses the first contrary (reply 5). -/
theorem permission_understood_as_absence_of_prohibition_is_consistent_with_command
    (E : Type)
    (act : E)
    (commanded forbidden : E → Prop)
    (precept : commanded act)
    (consistency : ∀ x, commanded x → ¬ forbidden x)
    : commanded act ∧ ¬ forbidden act := ⟨precept, consistency act precept⟩

/-- ST Suppl. 62.2. The sixth answer addresses the second contrary (reply 6). -/
theorem remission_by_one_injured_party_does_not_exhaust_the_sources_additional_claims
    (E : Type)
    (spouse other : E)
    (forgives outstandingClaim : E → Prop)
    (spouseRemits : forgives spouse)
    (otherClaim : outstandingClaim other)
    : ¬ (∀ x, forgives x → ∀ y, ¬ outstandingClaim y) := fun h => h spouse spouseRemits other otherClaim

end Aquinas.Supplement
