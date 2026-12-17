theory Aquinas_SupplementConsent
  imports Aquinas_SupplementMarriage
begin

lemma choice_under_fear_can_be_voluntary_under_the_present_circumstances:
  fixes act :: "'e"
    and chosenHere chosenApartFromDanger forcedAbsolutely :: "'e \<Rightarrow> bool"
  assumes "chosenHere act"
      "\<not> chosenApartFromDanger act"
      "(\<forall> x. forcedAbsolutely x \<longrightarrow> \<not> chosenHere x)"
  shows "\<not> forcedAbsolutely act \<and> \<not> chosenApartFromDanger act"
  using assms by blast

lemma steadfast_choice_requires_proportion_and_credible_danger:
  fixes threat :: "'e"
    and movesSteadfast proportionate credible :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. movesSteadfast x \<longrightarrow> proportionate x \<and> credible x)"
      "\<not> proportionate threat \<or> \<not> credible threat"
  shows "\<not> movesSteadfast threat"
  using assms by blast

lemma rescission_for_grave_fear_conflicts_with_the_perpetual_bond:
  fixes contract :: "'e"
    and graveFear rescindable permanent marriage :: "'e \<Rightarrow> bool"
  assumes "graveFear contract"
      "(\<forall> x. graveFear x \<longrightarrow> rescindable x)"
      "(\<forall> x. marriage x \<longrightarrow> permanent x)"
      "(\<forall> x. rescindable x \<longrightarrow> \<not> permanent x)"
  shows "\<not> marriage contract"
  using assms by blast

lemma a_bilateral_bond_cannot_arise_on_only_one_side:
  fixes left right :: "'e"
    and spouse :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x y. spouse x y \<longrightarrow> spouse y x)"
      "\<not> spouse right left"
  shows "\<not> spouse left right"
  using assms by blast

lemma a_contingent_unfulfilled_condition_defers_present_assent:
  fixes promise :: "'e"
    and dependsOnContingency futureAssent presentBond :: "'e \<Rightarrow> bool"
  assumes "dependsOnContingency promise"
      "(\<forall> x. dependsOnContingency x \<longrightarrow> futureAssent x)"
      "(\<forall> x. futureAssent x \<longrightarrow> \<not> presentBond x)"
  shows "\<not> presentBond promise"
  using assms by blast

lemma a_parental_command_does_not_create_its_own_compelling_reason:
  fixes command :: "'e"
    and binding independentReason :: "'e \<Rightarrow> bool"
  assumes "(\<forall> c. binding c \<longrightarrow> independentReason c)"
      "\<not> independentReason command"
  shows "\<not> binding command"
  using assms by blast

lemma consent_to_a_capacity_can_precede_its_exercise:
  fixes union :: "'e"
    and consentsToPower exercise hasCapacity :: "'e \<Rightarrow> bool"
  assumes "consentsToPower union"
      "(\<forall> x. consentsToPower x \<longrightarrow> hasCapacity x)"
      "\<not> exercise union"
  shows "hasCapacity union \<and> \<not> ((\<forall> x. hasCapacity x \<longrightarrow> exercise x))"
  using assms by blast

lemma a_circumstantial_motive_can_affect_an_agent_while_the_contract_stands:
  fixes caseOfMarriage :: "'e"
    and substantialConsent badMotive bond blameworthy :: "'e \<Rightarrow> bool"
  assumes "substantialConsent caseOfMarriage"
      "badMotive caseOfMarriage"
      "(\<forall> x. substantialConsent x \<longrightarrow> bond x)"
      "(\<forall> x. badMotive x \<longrightarrow> blameworthy x)"
  shows "bond caseOfMarriage \<and> blameworthy caseOfMarriage"
  using assms by blast

lemma an_ordered_choice_involving_a_cost_requires_a_compensating_good:
  fixes union :: "'e"
    and costly ordered :: "'e \<Rightarrow> bool"
    and compensates :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "costly union"
      "ordered union"
      "(\<forall> x. costly x \<longrightarrow> ordered x \<longrightarrow> (\<exists> g. compensates g x))"
  shows "(\<exists> g. compensates g union)"
  using assms by blast

lemma natural_office_and_sacramental_sign_supply_distinct_marital_goods:
  fixes offspring fidelity bond :: "'e"
    and properEnd duePartner signifiesUnion reconcilingGood :: "'e \<Rightarrow> bool"
  assumes "properEnd offspring"
      "duePartner fidelity"
      "signifiesUnion bond"
      "(\<forall> x. properEnd x \<or> duePartner x \<or> signifiesUnion x \<longrightarrow> reconcilingGood x)"
  shows "reconcilingGood offspring \<and> reconcilingGood fidelity \<and> reconcilingGood bond"
  using assms by blast

lemma the_ranking_of_marital_goods_depends_on_the_comparison:
  fixes offspring sacrament :: "'e"
    and moreNoble priorInNaturalIntention :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "moreNoble sacrament offspring"
      "priorInNaturalIntention offspring sacrament"
      "(\<forall> x y. priorInNaturalIntention x y \<longrightarrow> \<not> priorInNaturalIntention y x)"
  shows "moreNoble sacrament offspring \<and> \<not> priorInNaturalIntention sacrament offspring"
  using assms by blast

lemma natural_rectitude_and_sacred_signification_have_separate_conditions:
  fixes act :: "'e"
    and dueEnd duePartner signifiesIndivisibility naturallyGood sacredSign :: "'e \<Rightarrow> bool"
  assumes "dueEnd act"
      "duePartner act"
      "signifiesIndivisibility act"
      "(\<forall> x. dueEnd x \<longrightarrow> duePartner x \<longrightarrow> naturallyGood x)"
      "(\<forall> x. signifiesIndivisibility x \<longrightarrow> sacredSign x)"
  shows "naturallyGood act \<and> sacredSign act"
  using assms by blast

lemma a_good_of_the_union_need_not_be_the_agents_actual_end:
  fixes union :: "'e"
    and knowsSacredSign actsForOffspring actsInJustice motivatedByMaritalGood :: "'e \<Rightarrow> bool"
  assumes "knowsSacredSign union"
      "\<not> actsForOffspring union"
      "\<not> actsInJustice union"
      "(\<forall> x. motivatedByMaritalGood x \<longrightarrow> actsForOffspring x \<or> actsInJustice x)"
  shows "knowsSacredSign union \<and> \<not> motivatedByMaritalGood union"
  using assms by blast

lemma the_counterfactual_partner_distinguishes_two_motives:
  fixes desire otherDesire :: "'e"
    and indifferentToBond spouseBound gravelyDisordered :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. indifferentToBond x \<longrightarrow> gravelyDisordered x)"
      "(\<forall> x. spouseBound x \<longrightarrow> \<not> indifferentToBond x)"
      "spouseBound desire"
      "indifferentToBond otherDesire"
  shows "\<not> indifferentToBond desire \<and> gravelyDisordered otherDesire"
  using assms by blast

lemma defects_of_essence_and_of_solemnity_have_different_consequences:
  fixes first second :: "'e"
    and lacksEssence lacksSolemnity valid illicit :: "'e \<Rightarrow> bool"
  assumes "lacksEssence first"
      "lacksSolemnity second"
      "valid second"
      "(\<forall> x. lacksEssence x \<longrightarrow> \<not> valid x)"
      "(\<forall> x. lacksSolemnity x \<longrightarrow> illicit x)"
  shows "\<not> valid first \<and> valid second \<and> illicit second"
  using assms by blast

lemma a_relevant_error_can_block_the_voluntary_cause_of_marriage:
  fixes caseOfError :: "'e"
    and impairsKnowledge adequateKnowledge consent bond :: "'e \<Rightarrow> bool"
  assumes "impairsKnowledge caseOfError"
      "(\<forall> x. impairsKnowledge x \<longrightarrow> \<not> adequateKnowledge x)"
      "(\<forall> x. consent x \<longrightarrow> adequateKnowledge x)"
      "(\<forall> x. bond x \<longrightarrow> consent x)"
  shows "\<not> bond caseOfError"
  using assms by blast

lemma mistaken_identity_or_condition_can_affect_the_contract_itself:
  fixes proposedUnion :: "'e"
    and errorOfPerson errorOfCondition partiesKnown powerKnown valid :: "'e \<Rightarrow> bool"
  assumes "errorOfPerson proposedUnion \<or> errorOfCondition proposedUnion"
      "(\<forall> x. errorOfPerson x \<longrightarrow> \<not> partiesKnown x)"
      "(\<forall> x. errorOfCondition x \<longrightarrow> \<not> powerKnown x)"
      "(\<forall> x. valid x \<longrightarrow> partiesKnown x \<and> powerKnown x)"
  shows "\<not> valid proposedUnion"
  using assms by blast

lemma disclosure_changes_the_case_of_an_encumbered_obligation:
  fixes disclosed concealed :: "'e"
    and knownLimitation consentToLimitedPower underminesConsent :: "'e \<Rightarrow> bool"
  assumes "knownLimitation disclosed"
      "(\<forall> x. knownLimitation x \<longrightarrow> consentToLimitedPower x)"
      "(\<forall> x. consentToLimitedPower x \<longrightarrow> \<not> underminesConsent x)"
      "underminesConsent concealed"
  shows "\<not> underminesConsent disclosed \<and> underminesConsent concealed"
  using assms by blast

lemma a_positive_claim_of_mastery_does_not_extinguish_a_reserved_natural_act:
  fixes marry :: "'e"
    and reservedToNature subjectToMastersVeto :: "'e \<Rightarrow> bool"
  assumes "reservedToNature marry"
      "(\<forall> x. reservedToNature x \<longrightarrow> \<not> subjectToMastersVeto x)"
  shows "\<not> subjectToMastersVeto marry"
  using assms by blast

lemma a_later_change_of_status_cannot_remove_an_existing_bond:
  fixes union :: "'e"
    and existingBond subsequentlyEnslaved dissolvedByStatus :: "'e \<Rightarrow> bool"
  assumes "existingBond union"
      "subsequentlyEnslaved union"
      "(\<forall> x. existingBond x \<longrightarrow> subsequentlyEnslaved x \<longrightarrow> \<not> dissolvedByStatus x)"
  shows "existingBond union \<and> \<not> dissolvedByStatus union"
  using assms by blast

lemma the_civil_rule_assigns_the_child_the_mothers_status:
  fixes child :: "'e"
    and mother :: "'e \<Rightarrow> 'e"
    and statusOf :: "'e \<Rightarrow> 'f"
    and maternalCondition :: "'f"
  assumes "(\<forall> x. statusOf x = statusOf (mother x))"
      "statusOf (mother child) = maternalCondition"
  shows "statusOf child = maternalCondition"
  using assms by metis

lemma a_simple_vow_can_forbid_a_subsequent_valid_transaction:
  fixes vowCase :: "'e"
    and simpleVow powerRetained subsequentConsent forbidden bond :: "'e \<Rightarrow> bool"
  assumes "simpleVow vowCase"
      "subsequentConsent vowCase"
      "(\<forall> x. simpleVow x \<longrightarrow> powerRetained x \<and> forbidden x)"
      "(\<forall> x. powerRetained x \<longrightarrow> subsequentConsent x \<longrightarrow> bond x)"
  shows "forbidden vowCase \<and> bond vowCase"
  using assms by blast

lemma a_completed_prior_dedication_precludes_a_second_incompatible_transfer:
  fixes person :: "'e"
    and solemnDedication powerAvailable validNewConsent :: "'e \<Rightarrow> bool"
  assumes "solemnDedication person"
      "(\<forall> x. solemnDedication x \<longrightarrow> \<not> powerAvailable x)"
      "(\<forall> x. validNewConsent x \<longrightarrow> powerAvailable x)"
  shows "\<not> validNewConsent person"
  using assms by blast

lemma the_account_of_orders_distinguishes_existing_marriage_from_new_contracts:
  fixes easternCleric :: "'e"
    and earlierBond mayContinueUse mayContractAnew :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. earlierBond x \<longrightarrow> mayContinueUse x)"
      "earlierBond easternCleric"
      "\<not> mayContractAnew easternCleric"
  shows "mayContinueUse easternCleric \<and> \<not> mayContractAnew easternCleric"
  using assms by blast

lemma a_spouses_unmet_claim_can_block_exercise_without_erasing_character:
  fixes minister :: "'e"
    and properlyOrdained wifeObjects characterReceived barredFromExercise :: "'e \<Rightarrow> bool"
  assumes "properlyOrdained minister"
      "wifeObjects minister"
      "(\<forall> x. properlyOrdained x \<longrightarrow> characterReceived x)"
      "(\<forall> x. wifeObjects x \<longrightarrow> barredFromExercise x)"
  shows "characterReceived minister \<and> barredFromExercise minister"
  using assms by blast

end
