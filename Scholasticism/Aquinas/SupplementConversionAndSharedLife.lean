import Scholasticism.Aquinas.SupplementDisparityAndNaturalMarriage

namespace Aquinas.Supplement

/-- ST Suppl. 59.3. A convert and a marriage already in being (objection 1). -/
theorem a_danger_excluded_at_formation_supports_mandatory_separation_only_if_the_same_rule_applies_to_existing_unions
    (E : Type)
    (earlier later : E)
    (risk : E → Nat)
    (mustAvoid : E → Prop)
    (comparison : risk earlier ≤ risk later)
    (firstRule : mustAvoid earlier)
    (samePrecaution : ∀ x y, risk x ≤ risk y → mustAvoid x → mustAvoid y)
    : mustAvoid later := samePrecaution earlier later comparison firstRule

/-- ST Suppl. 59.3. Which cases does the historical decree address? (objection 2). -/
theorem the_decretals_direction_would_imply_universal_departure_only_if_it_applied_to_every_possible_situation_after_conversion
    (E : Type)
    (household : E)
    (fallsUnderDecree mayStay : E → Prop)
    (application : fallsUnderDecree household)
    (decree : ∀ x, fallsUnderDecree x → ¬ mayStay x)
    : ¬ mayStay household := decree household application

/-- ST Suppl. 59.3. Marriage at a prohibited degree (objection 3). -/
theorem a_degree_prohibited_for_christians_applies_to_a_prebaptismal_union_only_if_the_same_law_bound_its_parties_at_formation
    (E : Type)
    (first second : E)
    (degree : E → Nat)
    (mustSeparate : E → Prop)
    (sameDegree : degree first = degree second)
    (churchCase : mustSeparate first)
    (uniformLaw : ∀ x y, degree x = degree y → mustSeparate x → mustSeparate y)
    : mustSeparate second := uniformLaw first second sameDegree churchCase

/-- ST Suppl. 59.3. The problem of several wives (objection 4). -/
theorem a_permission_to_continue_only_the_first_true_marriage_does_not_support_retention_of_every_preconversion_union
    (E : Type)
    (first later : E)
    (contractedUnderLocalRite trueMarriage : E → Prop)
    (earlier : contractedUnderLocalRite first ∧ trueMarriage first)
    (other : contractedUnderLocalRite later ∧ ¬ trueMarriage later)
    : (∃ x, contractedUnderLocalRite x ∧ trueMarriage x) ∧ ¬ (∀ x, contractedUnderLocalRite x → trueMarriage x) := ⟨⟨first, earlier⟩, fun h => other.2 (h later other.1)⟩

/-- ST Suppl. 59.3. Repudiation followed by a second union (objection 5). -/
theorem the_case_of_a_second_union_after_repudiation_challenges_treating_the_current_household_as_the_original_marriage
    (E : Type)
    (first later : E)
    (originalBond currentHousehold : E → Prop)
    (firstUnion : originalBond first)
    (secondUnion : currentHousehold later ∧ ¬ originalBond later)
    : (∃ x, originalBond x) ∧ ¬ (∀ x, currentHousehold x → originalBond x) := ⟨⟨first, firstUnion⟩, fun h => secondUnion.2 (h later secondUnion.1)⟩

/-- ST Suppl. 59.3. Counsel in 1 Corinthians 7 (contrary argument 1). -/
theorem pauline_counsel_to_remain_assumes_continuing_cohabitation_is_available_in_the_case_addressed
    (E : Type)
    (household : E)
    (counseledToStay permittedToStay : E → Prop)
    (paul : counseledToStay household)
    (counselPresupposesPermission : ∀ x, counseledToStay x → permittedToStay x)
    : permittedToStay household := counselPresupposesPermission household paul

/-- ST Suppl. 59.3. The existing natural marriage (contrary argument 2). -/
theorem a_change_after_a_true_marriage_cannot_nullify_it_if_later_impediments_do_not_have_retroactive_effect
    (E : Type)
    (marriage : E)
    (earlierValid laterDisparity destroyedByDifference : E → Prop)
    (earlier : earlierValid marriage)
    (laterChange : laterDisparity marriage)
    (persistence : ∀ x, earlierValid x → laterDisparity x → ¬ destroyedByDifference x)
    : ¬ destroyedByDifference marriage := persistence marriage earlier laterChange

/-- ST Suppl. 59.3. A familiar rule from affinity (reply 1). -/
theorem the_same_type_of_difference_can_exclude_a_new_union_without_annulling_one_already_formed
    (E : Type)
    (ground : E)
    (barsFormation dissolvesExisting : E → Prop)
    (comparisonWithAffinity : barsFormation ground ∧ ¬ dissolvesExisting ground)
    : ¬ (∀ x, barsFormation x → dissolvesExisting x) := fun h => comparisonWithAffinity.2 (h ground comparisonWithAffinity.1)

/-- ST Suppl. 59.3. The author’s periodization of the decree (reply 2). -/
theorem a_period_specific_estimate_of_conversion_changes_the_scope_the_author_assigns_to_the_decree
    (E : Type)
    (earlier later : E)
    (hopeWithoutPromise permissionWithoutPromise : E → Prop)
    (differentEstimates : hopeWithoutPromise earlier ∧ ¬ hopeWithoutPromise later)
    (interpretiveRule : ∀ x, permissionWithoutPromise x ↔ hopeWithoutPromise x)
    : permissionWithoutPromise earlier ∧ ¬ permissionWithoutPromise later := ⟨(interpretiveRule earlier).mpr differentEstimates.1, fun h => differentEstimates.2 ((interpretiveRule later).mp h)⟩

/-- ST Suppl. 59.3. Which degree bound the unbaptized couple? (reply 3). -/
theorem the_answer_distinguishes_a_degree_the_author_attributes_to_divine_law_from_one_fixed_only_by_an_ecclesial_statute
    (E : Type)
    (divineDegree ecclesialDegree : E)
    (previouslyBinding mayContinue : E → Prop)
    (oldObligations : previouslyBinding divineDegree ∧ ¬ previouslyBinding ecclesialDegree)
    (divineRule : ∀ x, previouslyBinding x → ¬ mayContinue x)
    (secondCase : mayContinue ecclesialDegree)
    : ¬ mayContinue divineDegree ∧ mayContinue ecclesialDegree := ⟨divineRule divineDegree oldObligations.1, secondCase⟩

/-- ST Suppl. 59.3. The first bond and a possible new contract (reply 4). -/
theorem the_sources_exclusivity_premise_and_the_first_valid_bond_rule_out_other_simultaneous_wives
    (E : Type)
    (first later : E)
    (earlierWife : E → Prop)
    (marriedFirst : earlierWife first)
    (different : first ≠ later)
    (exclusivity : ∀ x y, earlierWife x → earlierWife y → x = y)
    : ¬ earlierWife later := fun h => different (exclusivity first later marriedFirst h)

/-- ST Suppl. 59.3. The first spouse after repudiation (reply 5). -/
theorem a_first_qualifying_bond_surviving_repudiation_excludes_treating_the_subsequent_union_as_the_original_one
    (E : Type)
    (first later : E)
    (continuingSpouse : E → Prop)
    (survivesRepudiation : continuingSpouse first)
    (distinct : first ≠ later)
    (bondExclusive : ∀ x y, continuingSpouse x → continuingSpouse y → x = y)
    : ¬ continuingSpouse later := fun h => distinct (bondExclusive first later survivesRepudiation h)

/-- ST Suppl. 59.4. The objection from earlier servitude (objection 1). -/
theorem a_servitude_status_preserved_after_conversion_transfers_to_marital_obligations_only_on_a_common_ordering_of_bonds
    (E : Type)
    (servitude marriage : E)
    (strength : E → Nat)
    (preserved : E → Prop)
    (ranking : strength servitude < strength marriage)
    (earlierCase : preserved servitude)
    (transfer : ∀ x y, strength x < strength y → preserved x → preserved y)
    : preserved marriage := transfer servitude marriage ranking earlierCase

/-- ST Suppl. 59.4. The wife’s claim and consent (objection 2). -/
theorem a_prior_right_would_exclude_unilateral_release_if_its_full_extent_were_invariant_through_conversion
    (E : Type)
    (wife : E)
    (holdsRight deprivedWithoutConsent permittedDeparture : E → Prop)
    (prior : holdsRight wife)
    (assumedInjury : ∀ x, holdsRight x → deprivedWithoutConsent x)
    (protectsPriorRight : ∀ x, deprivedWithoutConsent x → ¬ permittedDeparture x)
    : ¬ permittedDeparture wife := protectsPriorRight wife (assumedInjury wife prior)

/-- ST Suppl. 59.4. Knowing the other person’s condition (objection 3). -/
theorem knowing_a_previous_status_controls_the_new_case_only_if_servitude_and_worship_disparity_both_operate_by_error
    (E : Type)
    (knownServitude knownReligion : E)
    (knownAtContract permitsDeparture : E → Prop)
    (bothKnown : knownAtContract knownServitude ∧ knownAtContract knownReligion)
    (firstCase : ¬ permitsDeparture knownServitude)
    (analogy : ∀ x y, knownAtContract x → knownAtContract y → ¬ permitsDeparture x → ¬ permitsDeparture y)
    : ¬ permitsDeparture knownReligion := analogy knownServitude knownReligion bothKnown.1 bothKnown.2 firstCase

/-- ST Suppl. 59.4. The effect of departure on the child (objection 4). -/
theorem a_duty_to_the_child_would_exclude_departure_if_departure_necessarily_placed_the_child_in_the_situation_the_author_feared
    (E : Type)
    (household : E)
    (childWouldBeAtRisk permittedDeparture : E → Prop)
    (custodyAssumption : childWouldBeAtRisk household)
    (duty : ∀ x, childWouldBeAtRisk x → ¬ permittedDeparture x)
    : ¬ permittedDeparture household := duty household custodyAssumption

/-- ST Suppl. 59.4. Penance after adultery and baptism after conversion (objection 5). -/
theorem the_adultery_analogy_transfers_a_preexisting_restriction_only_if_penance_and_baptism_leave_the_same_status
    (E : Type)
    (penance baptism : E)
    (canDepart : E → Prop)
    (penanceCase : ¬ canDepart penance)
    (completeParallel : canDepart baptism → canDepart penance)
    : ¬ canDepart baptism := fun h => penanceCase (completeParallel h)

/-- ST Suppl. 59.4. The appeal to 1 Corinthians 7 (contrary argument 1). -/
theorem the_author_reads_pauls_counsel_as_allowing_a_choice_distinct_from_a_command_to_continue
    (E : Type)
    (couple : E)
    (counseledToRemain boundToRemain : E → Prop)
    (paulineReading : counseledToRemain couple ∧ ¬ boundToRemain couple)
    : ¬ (∀ x, counseledToRemain x → boundToRemain x) := fun h => paulineReading.2 (h couple paulineReading.1)

/-- ST Suppl. 59.4. The argument from the claimed graver case (contrary argument 2). -/
theorem a_comparison_with_adultery_supports_release_from_cohabitation_only_if_the_two_cases_share_the_relevant_ground
    (E : Type)
    (bodily spiritual : E)
    (severity : E → Nat)
    (mayLeaveSharedLife : E → Prop)
    (ranking : severity bodily < severity spiritual)
    (bodilyCase : mayLeaveSharedLife bodily)
    (comparison : ∀ x y, severity x < severity y → mayLeaveSharedLife x → mayLeaveSharedLife y)
    : mayLeaveSharedLife spiritual := comparison bodily spiritual ranking bodilyCase

/-- ST Suppl. 59.4. Two grounds in the author’s response (reply 1). -/
theorem a_partnership_and_a_relation_the_historical_source_treats_as_possession_do_not_have_the_same_basis_for_continuing_obligation
    (E : Type)
    (marriage servitude : E)
    (partnership treatedAsPossession : E → Prop)
    (marital : partnership marriage ∧ ¬ treatedAsPossession marriage)
    (servileRule : treatedAsPossession servitude)
    : (∃ x, partnership x ∧ ¬ treatedAsPossession x) ∧ (∃ x, treatedAsPossession x) := ⟨⟨marriage, marital⟩, ⟨servitude, servileRule⟩⟩

/-- ST Suppl. 59.4. Two replies about the prior right (reply 2). -/
theorem a_right_expressly_limited_to_the_earlier_mode_of_life_no_longer_obliges_under_the_authors_transition_premise
    (E : Type)
    (afterBaptism : E)
    (previousLife obligationInForce : E → Prop)
    (newLife : ¬ previousLife afterBaptism)
    (restriction : ∀ x, obligationInForce x → previousLife x)
    : ¬ obligationInForce afterBaptism := fun h => newLife (restriction afterBaptism h)

theorem the_alternative_in_reply_two_assigns_the_loss_to_the_refusing_spouse_under_the_sources_own_fault_premise
    (Person : Type) (spouse : Person) (culpablyRefuses occasionForLoss : Person → Prop)
    (historicalMoralPremise : culpablyRefuses spouse)
    (attribution : ∀ x, culpablyRefuses x → occasionForLoss x) :
    ∃ x, culpablyRefuses x ∧ occasionForLoss x := ⟨spouse, historicalMoralPremise, attribution spouse historicalMoralPremise⟩

/-- ST Suppl. 59.4. Two different grounds (reply 3). -/
theorem the_previous_rules_for_known_servitude_and_for_baptismal_disparity_have_different_conditions
    (E : Type)
    (status worship : E)
    (excludedWhenKnown excludedWhenUnknown : E → Prop)
    (servileStatus : ¬ excludedWhenKnown status ∧ excludedWhenUnknown status)
    (contrastInText : excludedWhenKnown worship ∧ excludedWhenUnknown worship)
    : (∃ x, excludedWhenUnknown x ∧ ¬ excludedWhenKnown x) ∧ (∃ x, excludedWhenUnknown x ∧ excludedWhenKnown x) := ⟨⟨status, servileStatus.2, servileStatus.1⟩, ⟨worship, contrastInText.2, contrastInText.1⟩⟩

/-- ST Suppl. 59.4. The custody rule proposed in the source (reply 4). -/
theorem the_authors_custody_proposal_distinguishes_a_child_of_mature_age_from_a_minor
    (E : Type)
    (grown minor : E)
    (freeToChoose assignedToBeliever : E → Prop)
    (adultCase : freeToChoose grown)
    (childCase : ¬ freeToChoose minor ∧ assignedToBeliever minor)
    : (∃ x, freeToChoose x) ∧ (∃ x, assignedToBeliever x ∧ ¬ freeToChoose x) := ⟨⟨grown, adultCase⟩, ⟨minor, childCase.2, childCase.1⟩⟩

/-- ST Suppl. 59.4. The difference between penance and baptism in this inference (reply 5). -/
theorem the_specific_transition_to_a_new_life_attributed_to_baptism_is_absent_from_penance_in_this_comparison
    (E : Type)
    (penance baptism : E)
    (newLifeTransition : E → Prop)
    (distinction : ¬ newLifeTransition penance ∧ newLifeTransition baptism)
    : penance ≠ baptism := fun h => distinction.1 (h.symm ▸ distinction.2)

end Aquinas.Supplement
