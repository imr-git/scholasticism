theory Aquinas_SupplementConfessionJurisdiction
  imports Aquinas_SupplementConfessionMinisters
begin

lemma the_argument_from_monastic_priests_requires_absolution_without_entrusted_jurisdiction:
  fixes monk :: "'e"
    and canAbsolve assignedCare :: "'e \<Rightarrow> bool"
  assumes "canAbsolve monk"
      "\<not> assignedCare monk"
  shows "\<not> ((\<forall> x. canAbsolve x \<longrightarrow> assignedCare x))"
  using assms by blast

lemma the_parallel_with_consecration_needs_the_same_jurisdictional_condition_for_both_acts:
  fixes priest :: "'e"
    and canConsecrate canAbsolveAny :: "'e \<Rightarrow> bool"
  assumes "canConsecrate priest"
      "(\<forall> x. canConsecrate x \<longrightarrow> canAbsolveAny x)"
  shows "canAbsolveAny priest"
  using assms by blast

lemma free_choice_of_a_discreet_confessor_would_exclude_assignment_only_if_the_choice_were_unqualified:
  fixes minister :: "'e"
    and freelyChosen authorizedBySuperior :: "'e \<Rightarrow> bool"
  assumes "freelyChosen minister"
      "\<not> authorizedBySuperior minister"
  shows "\<not> ((\<forall> x. freelyChosen x \<longrightarrow> authorizedBySuperior x))"
  using assms by blast

lemma an_office_without_an_ordinary_superior_would_preclude_a_confessor_only_if_the_two_relations_coincided:
  fixes prelate :: "'e"
    and hasOrdinarySuperior hasConfessorByLaw :: "'e \<Rightarrow> bool"
  assumes "\<not> hasOrdinarySuperior prelate"
      "(\<forall> x. hasConfessorByLaw x \<longrightarrow> hasOrdinarySuperior x)"
  shows "\<not> hasConfessorByLaw prelate"
  using assms by blast

lemma an_unconditional_requirement_is_incompatible_with_a_case_where_it_would_defeat_charity:
  fixes dangerousCase :: "'e"
    and harmsCharity unconditionallyRequired :: "'e \<Rightarrow> bool"
  assumes "harmsCharity dangerousCase"
      "(\<forall> x. unconditionallyRequired x \<longrightarrow> \<not> harmsCharity x)"
  shows "\<not> unconditionallyRequired dangerousCase"
  using assms by blast

lemma an_exclusive_assignment_can_create_an_obstacle_when_fear_or_shame_prevents_approach:
  fixes penitent :: "'e"
    and deterredByExclusiveAssignment canActuallyApproach :: "'e \<Rightarrow> bool"
  assumes "deterredByExclusiveAssignment penitent"
      "(\<forall> x. deterredByExclusiveAssignment x \<longrightarrow> \<not> canActuallyApproach x)"
  shows "(\<exists> x. \<not> canActuallyApproach x)"
  using assms by blast

lemma the_decretals_obligation_combines_an_appointed_confessor_and_an_annual_occasion:
  fixes penitent :: "'e"
    and appointed :: "'f"
    and annualConfession :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and subjectToDecree :: "'e \<Rightarrow> bool"
  assumes "subjectToDecree penitent"
      "(\<forall> x. subjectToDecree x \<longrightarrow> annualConfession x appointed)"
  shows "(\<exists> x. annualConfession x appointed)"
  using assms by blast

lemma the_diocesan_boundary_supplies_a_parochial_analogy_only_through_a_rule_of_scope:
  fixes unauthorizedAct :: "'e"
    and crossesDiocese crossesParish forbiddenInDiocese forbiddenInParish :: "'e \<Rightarrow> bool"
  assumes "crossesDiocese unauthorizedAct"
      "crossesParish unauthorizedAct"
      "(\<forall> x. crossesDiocese x \<longrightarrow> forbiddenInDiocese x)"
      "(\<forall> x. forbiddenInDiocese x \<longrightarrow> crossesParish x \<longrightarrow> forbiddenInParish x)"
  shows "forbiddenInParish unauthorizedAct"
  using assms by blast

lemma monastic_status_can_coexist_with_an_entrusted_parish_and_the_power_to_absolve:
  fixes monk :: "'e"
    and monastic entrustedJurisdiction mayAbsolve :: "'e \<Rightarrow> bool"
  assumes "monastic monk"
      "entrustedJurisdiction monk"
      "(\<forall> x. entrustedJurisdiction x \<longrightarrow> mayAbsolve x)"
  shows "monastic monk \<and> mayAbsolve monk"
  using assms by blast

lemma an_act_not_requiring_command_over_a_person_fails_to_model_judicial_absolution_in_that_respect:
  fixes consecration penance :: "'e"
    and requiresPersonalCommand :: "'e \<Rightarrow> bool"
  assumes "\<not> requiresPersonalCommand consecration"
      "requiresPersonalCommand penance"
  shows "consecration \<noteq> penance"
  using assms by metis

lemma a_permitted_choice_can_depend_on_authorization_instead_of_lying_wholly_with_the_chooser:
  fixes alternative :: "'e"
    and suitable hasPermission permittedChoice :: "'e \<Rightarrow> bool"
  assumes "suitable alternative"
      "hasPermission alternative"
      "(\<forall> x. suitable x \<longrightarrow> hasPermission x \<longrightarrow> permittedChoice x)"
  shows "(\<exists> x. permittedChoice x \<and> hasPermission x)"
  using assms by blast

lemma a_preferred_confessor_can_have_judicial_standing_toward_a_previously_higher_ranked_person:
  fixes prelate chosen :: "'e"
    and choosesByLaw judgesAsPenitent :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "choosesByLaw prelate chosen"
      "(\<forall> x y. choosesByLaw x y \<longrightarrow> judgesAsPenitent y x)"
  shows "choosesByLaw prelate chosen \<and> judgesAsPenitent chosen prelate"
  using assms by blast

lemma reasonable_danger_and_unavailable_permission_can_place_the_penitent_under_the_emergency_rule:
  fixes caseOfRisk :: "'e"
    and credibleDanger canObtainPermission recourseAsNoPriest :: "'e \<Rightarrow> bool"
  assumes "credibleDanger caseOfRisk"
      "\<not> canObtainPermission caseOfRisk"
      "(\<forall> x. credibleDanger x \<longrightarrow> \<not> canObtainPermission x \<longrightarrow> recourseAsNoPriest x)"
  shows "recourseAsNoPriest caseOfRisk"
  using assms by blast

lemma accessibility_of_permission_can_reconcile_ordinary_assignment_with_access_to_another_confessor:
  fixes person :: "'e"
    and ordinarilyAssigned canRequestPermission grantedLeave approvedAlternative :: "'e \<Rightarrow> bool"
  assumes "ordinarilyAssigned person"
      "canRequestPermission person"
      "grantedLeave person"
      "(\<forall> x. canRequestPermission x \<longrightarrow> grantedLeave x \<longrightarrow> approvedAlternative x)"
  shows "ordinarilyAssigned person \<and> approvedAlternative person"
  using assms by blast

lemma delegation_would_be_impossible_on_the_assumption_that_it_wrongs_the_parish_priest:
  fixes grant :: "'e"
    and harmsPrivateRight validPrivilege :: "'e \<Rightarrow> bool"
  assumes "harmsPrivateRight grant"
      "(\<forall> x. validPrivilege x \<longrightarrow> \<not> harmsPrivateRight x)"
  shows "\<not> validPrivilege grant"
  using assms by blast

lemma an_authorization_that_thwarted_a_divine_command_would_exceed_human_power:
  fixes grant :: "'e"
    and defeatsPastoralDuty validGrant :: "'e \<Rightarrow> bool"
  assumes "defeatsPastoralDuty grant"
      "(\<forall> x. validGrant x \<longrightarrow> \<not> defeatsPastoralDuty x)"
  shows "\<not> validGrant grant"
  using assms by blast

lemma independent_judges_with_incompatible_commands_cannot_both_be_obeyed_in_every_respect:
  fixes action :: "'e"
    and requiredByFirst forbiddenBySecond performs :: "'e \<Rightarrow> bool"
  assumes "requiredByFirst action"
      "forbiddenBySecond action"
  shows "\<not> (((\<forall> x. requiredByFirst x \<longrightarrow> performs x)) \<and> ((\<forall> x. forbiddenBySecond x \<longrightarrow> \<not> performs x)))"
  using assms by blast

lemma the_repetition_argument_requires_the_ordinary_priest_to_be_entitled_to_a_second_full_confession:
  fixes delegation :: "'e"
    and requiresRepeat validDelegation :: "'e \<Rightarrow> bool"
  assumes "requiresRepeat delegation"
      "(\<forall> x. validDelegation x \<longrightarrow> \<not> requiresRepeat x)"
  shows "\<not> validDelegation delegation"
  using assms by blast

lemma a_bishop_can_delegate_a_judgment_he_can_render_to_an_appropriately_ordained_recipient:
  fixes bishop priest :: "'e"
    and caseToHear :: "'f"
    and mayHear receivesCommission :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sufficientlyOrdained :: "'e \<Rightarrow> bool"
  assumes "mayHear bishop caseToHear"
      "sufficientlyOrdained priest"
      "(\<forall> x y z. mayHear x z \<longrightarrow> sufficientlyOrdained y \<longrightarrow> receivesCommission y z)"
  shows "receivesCommission priest caseToHear"
  using assms by blast

lemma authorization_within_a_subordinate_office_can_also_lie_with_a_superior:
  fixes pastor bishop :: "'e"
    and mayGiveLeave :: "'e \<Rightarrow> bool"
    and above :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "mayGiveLeave pastor"
      "above bishop pastor"
      "(\<forall> x y. above x y \<longrightarrow> mayGiveLeave y \<longrightarrow> mayGiveLeave x)"
  shows "mayGiveLeave bishop"
  using assms by blast

lemma the_same_episcopal_grant_can_authorize_another_priest_to_hear_the_same_people:
  fixes ordinary delegate bishop :: "'e"
    and flock :: "'f"
    and confers :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
    and mayHear :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "confers bishop ordinary flock"
      "confers bishop delegate flock"
      "(\<forall> x. confers bishop x flock \<longrightarrow> mayHear x flock)"
  shows "mayHear ordinary flock \<and> mayHear delegate flock"
  using assms by blast

lemma a_power_entrusted_for_the_people_is_not_a_personal_benefit_injured_by_every_delegation:
  fixes jurisdiction :: "'e"
    and conferredForPersonalBenefit delegationInfringesPersonalEntitlement :: "'e \<Rightarrow> bool"
  assumes "\<not> conferredForPersonalBenefit jurisdiction"
      "(\<forall> x. delegationInfringesPersonalEntitlement x \<longrightarrow> conferredForPersonalBenefit x)"
  shows "\<not> delegationInfringesPersonalEntitlement jurisdiction"
  using assms by blast

lemma reliance_on_the_penitents_testimony_can_supply_pastoral_knowledge_without_a_second_hearing:
  fixes parishioner :: "'e"
    and reportsAuthorizedAbsolution mayCreditReport sufficientForThisKnowledge :: "'e \<Rightarrow> bool"
  assumes "reportsAuthorizedAbsolution parishioner"
      "mayCreditReport parishioner"
      "(\<forall> x. reportsAuthorizedAbsolution x \<longrightarrow> mayCreditReport x \<longrightarrow> sufficientForThisKnowledge x)"
  shows "sufficientForThisKnowledge parishioner"
  using assms by blast

lemma ordered_authority_allows_an_inferior_and_a_superior_to_have_jurisdiction_without_equal_rank:
  fixes ordinary superior :: "'e"
    and holdsJurisdiction :: "'e \<Rightarrow> bool"
    and rank :: "'e \<Rightarrow> nat"
  assumes "holdsJurisdiction ordinary"
      "holdsJurisdiction superior"
      "rank ordinary < rank superior"
  shows "(holdsJurisdiction ordinary \<and> holdsJurisdiction superior) \<and> rank ordinary \<noteq> rank superior"
  using assms by auto

lemma reporting_an_authorized_absolution_can_fulfill_an_obligation_without_repeating_a_full_accusation:
  fixes person :: "'e"
    and disclosesPardon noKnownMortal mustRepeatFullAccount :: "'e \<Rightarrow> bool"
  assumes "disclosesPardon person"
      "noKnownMortal person"
      "(\<forall> x. disclosesPardon x \<longrightarrow> noKnownMortal x \<longrightarrow> \<not> mustRepeatFullAccount x)"
  shows "\<not> mustRepeatFullAccount person"
  using assms by blast

end
