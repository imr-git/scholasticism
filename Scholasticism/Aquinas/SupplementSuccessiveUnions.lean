import Scholasticism.Aquinas.SupplementReconciliationAfterSentence

namespace Aquinas.Supplement

/-- ST Suppl. 63.1. What the text attributes to Chrysostom (objection 1). -/
theorem the_classification_of_all_second_unions_as_fornication_would_require_more_than_the_possibility_of_a_shared_motive
    (E : Type)
    (secondUnion : E)
    (derivesFromDesire classifiedAsFornication : E → Prop)
    (possibleMotive : derivesFromDesire secondUnion)
    (replyDistinguishes : ¬ classifiedAsFornication secondUnion)
    : ¬ (∀ x, derivesFromDesire x → classifiedAsFornication x) := fun h => replyDistinguishes (h secondUnion possibleMotive)

/-- ST Suppl. 63.1. Ambrose in the text and Jerome in the margin (objection 2). -/
theorem absence_of_the_first_unions_full_symbolic_honor_would_entail_illicitness_only_if_that_honor_were_required_for_licitness
    (E : Type)
    (secondUnion : E)
    (hasFirstHonor licit : E → Prop)
    (lesserSignification : ¬ hasFirstHonor secondUnion)
    (objectorsMajor : ∀ x, licit x → hasFirstHonor x)
    : ¬ licit secondUnion := fun h => lesserSignification (objectorsMajor secondUnion h)

/-- ST Suppl. 63.1. Lombard’s report about a priest at a wedding (objection 3). -/
theorem a_restriction_on_attendance_by_priests_shows_illicitness_of_the_occasion_only_if_every_licit_occasion_permits_priestly_attendance
    (E : Type)
    (wedding : E)
    (licit mayAttendAsPriest : E → Prop)
    (historicalRestriction : ¬ mayAttendAsPriest wedding)
    (allegedUniversal : ∀ x, licit x → mayAttendAsPriest x)
    : ¬ licit wedding := fun h => historicalRestriction (allegedUniversal wedding h)

/-- ST Suppl. 63.1. The alleged inference from irregularity (objection 4). -/
theorem an_irregularity_would_establish_personal_fault_only_if_every_irregularity_had_fault_as_its_ground
    (E : Type)
    (widower : E)
    (irregular guilty : E → Prop)
    (qualification : irregular widower)
    (universalMajor : ∀ x, irregular x → guilty x)
    : guilty widower := universalMajor widower qualification

/-- ST Suppl. 63.1. Abraham’s subsequent marriage (contrary argument 1). -/
theorem abrahams_subsequent_marriage_supplies_a_scriptural_instance_against_a_universal_scriptural_prohibition_under_the_authors_reading
    (E : Type)
    (abraham : E)
    (contractedAgain permitted : E → Prop)
    (genesis : contractedAgain abraham)
    (exampleAsUsed : permitted abraham)
    : ¬ (∀ x, contractedAgain x → ¬ permitted x) := fun h => h abraham genesis exampleAsUsed

/-- ST Suppl. 63.1. The instruction to younger widows (contrary argument 2). -/
theorem counseling_younger_widows_to_marry_implies_permission_given_the_consistency_of_the_apostolic_counsel
    (E : Type)
    (widow : E)
    (counseledToMarry permittedToMarry : E → Prop)
    (paulineCounsel : counseledToMarry widow)
    (consistentCounsel : ∀ x, counseledToMarry x → permittedToMarry x)
    : permittedToMarry widow := consistentCounsel widow paulineCounsel

inductive EndOfEarlierUnion where | spouseDied | spouseStillLiving
def obstacleFromEarlierUnion : List EndOfEarlierUnion → Bool
  | [] => false
  | .spouseDied :: rest => obstacleFromEarlierUnion rest
  | .spouseStillLiving :: _ => true
theorem any_finite_history_of_bonds_ended_by_death_poses_no_obstacle_from_a_surviving_prior_bond
    (history : List EndOfEarlierUnion) :
    obstacleFromEarlierUnion history = false ↔ EndOfEarlierUnion.spouseStillLiving ∉ history := by
  induction history with
  | nil => simp [obstacleFromEarlierUnion]
  | cons next rest prior =>
    cases next <;> simp [obstacleFromEarlierUnion, prior]

/-- ST Suppl. 63.1. Occasional motive and moral classification (reply 1). -/
theorem a_motive_shared_by_two_kinds_of_action_does_not_identify_the_actions
    (E : Type)
    (secondMarriage fornication : E)
    (sometimesMovedByDesire licitInItself : E → Prop)
    (sharedMotive : sometimesMovedByDesire secondMarriage ∧ sometimesMovedByDesire fornication)
    (distinctStatus : licitInItself secondMarriage ∧ ¬ licitInItself fornication)
    : (sometimesMovedByDesire secondMarriage ∧ sometimesMovedByDesire fornication) ∧ secondMarriage ≠ fornication := ⟨sharedMotive, fun h => distinctStatus.2 (h ▸ distinctStatus.1)⟩

/-- ST Suppl. 63.1. The honor of one spouse for one spouse (reply 2). -/
theorem lack_of_the_special_honor_of_a_first_marriage_is_compatible_with_permission_to_contract_again
    (E : Type)
    (subsequentUnion : E)
    (hasFirstHonor licit : E → Prop)
    (distinction : ¬ hasFirstHonor subsequentUnion ∧ licit subsequentUnion)
    : ¬ (∀ x, ¬ hasFirstHonor x → ¬ licit x) := fun h => h subsequentUnion distinction.1 distinction.2

/-- ST Suppl. 63.1. A particular clerical restriction (reply 3). -/
theorem the_special_restrictions_of_clergy_can_reach_some_occasions_that_remain_licit_for_the_participants
    (E : Type)
    (occasion : E)
    (participantMayMarry priestMayAttend : E → Prop)
    (historicalRule : participantMayMarry occasion ∧ ¬ priestMayAttend occasion)
    : ¬ (∀ x, participantMayMarry x → priestMayAttend x) := fun h => historicalRule.2 (h occasion historicalRule.1)

/-- ST Suppl. 63.1. Two different grounds for irregularity (reply 4). -/
theorem a_defect_of_signification_can_ground_an_irregularity_without_implying_personal_fault
    (E : Type)
    (caseAtIssue : E)
    (signDeficient irregular personallyCulpable : E → Prop)
    (defect : signDeficient caseAtIssue)
    (noFault : ¬ personallyCulpable caseAtIssue)
    (historicalRule : ∀ x, signDeficient x → irregular x)
    : irregular caseAtIssue ∧ ¬ personallyCulpable caseAtIssue := ⟨historicalRule caseAtIssue defect, noFault⟩

/-- ST Suppl. 63.2. An objection about repetition (objection 1). -/
theorem a_prohibition_on_repeating_a_sacrament_would_apply_to_subsequent_marriage_only_if_it_extended_to_all_sacramental_effects
    (E : Type)
    (secondMarriage : E)
    (sacramental repeatable : E → Prop)
    (mayRepeat : repeatable secondMarriage)
    (proposedUniversal : ∀ x, sacramental x → ¬ repeatable x)
    : ¬ sacramental secondMarriage := fun h => proposedUniversal secondMarriage h mayRepeat

/-- ST Suppl. 63.2. An omitted blessing (objection 2). -/
theorem the_absence_of_a_nuptial_blessing_excludes_a_sacrament_only_if_that_blessing_is_an_essential_element
    (E : Type)
    (union : E)
    (blessed sacramental : E → Prop)
    (noBlessingInExample : ¬ blessed union)
    (proposedNecessity : ∀ x, sacramental x → blessed x)
    : ¬ sacramental union := fun h => noBlessingInExample (proposedNecessity union h)

/-- ST Suppl. 63.2. Which signification is required (objection 3). -/
theorem absence_of_the_complete_sign_relative_to_a_former_marriage_excludes_sacramentality_only_if_the_relational_comparison_is_essential
    (E : Type)
    (union : E)
    (fullySignifiesRelatively sacrament : E → Prop)
    (comparativeDefect : ¬ fullySignifiesRelatively union)
    (supposedCriterion : ∀ x, sacrament x → fullySignifiesRelatively x)
    : ¬ sacrament union := fun h => comparativeDefect (supposedCriterion union h)

/-- ST Suppl. 63.2. The objection from eligibility for orders (objection 4). -/
theorem an_obstacle_to_orders_excludes_sacramentality_only_if_no_sacramental_act_can_also_carry_a_distinct_qualification
    (E : Type)
    (marriage : E)
    (sacramental entailsBar : E → Prop)
    (historicalBar : entailsBar marriage)
    (proposedExclusion : ∀ x, sacramental x → ¬ entailsBar x)
    : ¬ sacramental marriage := fun h => proposedExclusion marriage h historicalBar

/-- ST Suppl. 63.2. Fidelity, offspring and sacrament (contrary argument 1). -/
theorem the_contrarys_criterion_of_the_three_goods_entails_the_presence_of_the_sacramental_good
    (E : Type)
    (union : E)
    (excused fidelity offspring sacramentalGood : E → Prop)
    (ordinaryMaritalAct : excused union)
    (criterion : ∀ x, excused x → fidelity x ∧ offspring x ∧ sacramentalGood x)
    : sacramentalGood union := (criterion union ordinaryMaritalAct).2.2

/-- ST Suppl. 63.2. A contrast with a nonsacramental union (contrary argument 2). -/
theorem the_irregularity_special_to_marriage_excludes_its_being_merely_a_nonsacramental_later_union_under_the_contrarys_premise
    (E : Type)
    (union : E)
    (irregular nonsacramental : E → Prop)
    (caseAtIssue : irregular union)
    (exclusion : ∀ x, nonsacramental x → ¬ irregular x)
    : ¬ nonsacramental union := fun h => exclusion union h caseAtIssue

/-- ST Suppl. 63.2. Character, penance and a bond ending at death (reply 1). -/
theorem the_case_of_penance_precludes_treating_all_repetitions_as_a_denial_of_the_original_sacraments_efficacy
    (E : Type)
    (penance : E)
    (canBeRepeated disparagesFirst : E → Prop)
    (exampleCase : canBeRepeated penance ∧ ¬ disparagesFirst penance)
    : ¬ (∀ x, canBeRepeated x → disparagesFirst x) := fun h => exampleCase.2 (h penance exampleCase.1)

inductive LaterWeddingAsDescribed where | bothPreviouslyMarried | bridePreviouslyMarried | virginBrideAndWidower
def nuptialBlessingAsDescribed : LaterWeddingAsDescribed → Bool
  | .virginBrideAndWidower => true
  | _ => false
theorem the_historical_blessing_in_the_specified_later_marriage_cases_turns_on_which_spouse_previously_married
    (wedding : LaterWeddingAsDescribed) :
    nuptialBlessingAsDescribed wedding = true ↔ wedding = .virginBrideAndWidower := by
  cases wedding <;> simp [nuptialBlessingAsDescribed]

/-- ST Suppl. 63.2. Two respects of comparison (reply 3). -/
theorem full_signification_in_the_present_union_is_compatible_with_a_comparative_defect_in_relation_to_a_former_union
    (E : Type)
    (union : E)
    (signifiesInItself signifiesAcrossHistory : E → Prop)
    (twoRespects : signifiesInItself union ∧ ¬ signifiesAcrossHistory union)
    : ¬ (∀ x, signifiesInItself x → signifiesAcrossHistory x) := fun h => twoRespects.2 (h union twoRespects.1)

/-- ST Suppl. 63.2. The ground of the irregularity (reply 4). -/
theorem the_specific_ground_for_the_historical_bar_to_orders_is_the_comparative_defect_which_can_coexist_with_sacramentality
    (E : Type)
    (union : E)
    (sacrament comparativeDefect barredFromOrders : E → Prop)
    (presentSacrament : sacrament union)
    (asCompared : comparativeDefect union)
    (historicalRule : ∀ x, comparativeDefect x → barredFromOrders x)
    : sacrament union ∧ barredFromOrders union := ⟨presentSacrament, historicalRule union asCompared⟩

end Aquinas.Supplement
