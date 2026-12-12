theory General_Rules_Particular_Judgments_And_The_Sources_Of_Civil_Law
  imports First_Practical_Principles_And_Their_Particular_Applications The_Eternal_Measure_The_Written_Heart_And_The_Two_Covenants Written_Law_Equity_And_Public_Jurisdiction_Disputed Practical_Judgment_The_Making_Of_Statutes_And_Their_Classification
begin

lemma restoring_the_mean_between_an_unequal_gain_and_loss_explains_why_aristotles_judge_is_called_living_justice:
  fixes half excess :: "nat"
  assumes "0 < excess"
    "excess \<le> half"
  shows "(half + excess - excess = half \<and> half - excess + excess = half) \<and> half - excess < half + excess"
  using assms by arith

lemma a_rule_about_the_issue_to_be_decided_can_be_kept_fixed_while_irrelevant_passions_change_a_judges_verdict:
  fixes calm affected :: "'t"
    and evidence :: "'t \<Rightarrow> 'e"
    and correct :: "'e \<Rightarrow> 'v"
    and verdict :: "'t \<Rightarrow> 'v"
  assumes "evidence calm = evidence affected"
    "verdict calm = correct (evidence calm)"
    "verdict affected \<noteq> correct (evidence affected)"
  shows "verdict calm \<noteq> verdict affected \<and> \<not> (\<forall> s t. evidence s = evidence t \<longrightarrow> verdict s = verdict t)"
  using assms by metis

lemma two_cases_can_be_governed_by_the_same_conditional_statute_while_the_occurrence_of_its_condition_remains_for_the_judge:
  fixes proved unresolved :: "'c"
    and settlesFact needsJudgment occurrence liable :: "'c \<Rightarrow> bool"
  assumes "occurrence proved"
    "\<forall> c. occurrence c \<longrightarrow> liable c"
    "needsJudgment unresolved"
    "\<not> settlesFact unresolved"
  shows "(liable proved \<and> needsJudgment unresolved \<and> \<not> settlesFact unresolved) \<and> \<not> (\<forall> c. needsJudgment c \<longrightarrow> settlesFact c)"
proof -
 note h = a_general_written_rule_that_leaves_a_singular_case_undetermined_cannot_by_itself_determine_every_particular_judgment[where exceptional=unresolved and determinedByText=settlesFact and needsJudgment=needsJudgment, OF assms(3-4)]
 from h assms show ?thesis by blast
qed

lemma the_natural_possession_of_hands_and_reason_can_make_provision_for_a_cloak_possible_before_the_cloak_has_been_made:
  fixes bare clothed :: "'t"
    and hands reason canProvide hasCover :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. hands t \<and> reason t"
    "\<forall> t. hands t \<longrightarrow> reason t \<longrightarrow> canProvide t"
    "\<not> hasCover bare"
    "hasCover clothed"
  shows "(canProvide bare \<and> \<not> hasCover bare) \<and> (canProvide clothed \<and> hasCover clothed) \<and> \<not> (\<forall> t. canProvide t \<longrightarrow> hasCover t)"
  using assms by blast

lemma aristotles_fixed_ransom_can_be_binding_after_enactment_while_the_unchosen_amount_was_initially_admissible:
  fixes mina alternative :: "'a"
    and allowed selected binding :: "'a \<Rightarrow> bool"
  assumes "allowed mina \<and> allowed alternative"
    "selected mina \<and> \<not> selected alternative"
    "\<forall> a. binding a \<longleftrightarrow> selected a"
  shows "(allowed mina \<and> binding mina) \<and> (allowed alternative \<and> \<not> binding alternative) \<and> mina \<noteq> alternative"
proof -
 note h = determination_can_give_a_selected_option_legal_force_when_the_natural_requirement_also_allowed_an_alternative[where first=mina and second=alternative and admissible=allowed and selected=selected and binding=binding, OF assms(1-3)]
 from h assms(1) show ?thesis by blast
qed

lemma julians_limit_on_giving_reasons_and_neratiuss_caution_against_unsettling_established_rules_do_not_entail_that_every_rule_is_reasonless:
  fixes unexplainedRule clear :: "'r"
    and inherited canGiveReason settled :: "'r \<Rightarrow> bool"
  assumes "inherited unexplainedRule \<and> inherited clear"
    "\<not> canGiveReason unexplainedRule"
    "canGiveReason clear"
    "settled unexplainedRule"
  shows "(settled unexplainedRule \<and> \<not> canGiveReason unexplainedRule) \<and> \<not> (\<forall> r. inherited r \<longrightarrow> canGiveReason r) \<and> \<not> (\<forall> r. inherited r \<longrightarrow> \<not> canGiveReason r)"
  using assms by blast

lemma ciceros_approved_custom_can_receive_the_added_force_of_an_enactment_while_the_mere_proposal_of_another_practice_proves_no_such_sanction:
  fixes adopted rejected :: "'r"
    and natural putForward approved sanctioned :: "'r \<Rightarrow> bool"
  assumes "putForward adopted \<and> putForward rejected"
    "approved adopted \<and> \<not> approved rejected"
    "sanctioned adopted"
    "\<forall> r. sanctioned r \<longrightarrow> approved r"
    "natural adopted"
  shows "(natural adopted \<and> approved adopted \<and> sanctioned adopted) \<and> (putForward rejected \<and> \<not> sanctioned rejected) \<and> \<not> (\<forall> r. putForward r \<longrightarrow> sanctioned r)"
proof -
 note h = putting_forward_a_practice_and_its_approval_through_usage_are_distinct_tests_before_legislative_sanction[where adopted=adopted and rejected=rejected and putForward=putForward and approved=approved and sanctioned=sanctioned, OF assms(1-4)]
 from h assms(5) show ?thesis by blast
qed

lemma evodiuss_distinction_between_a_temporal_laws_just_public_end_and_a_private_agents_motive_leaves_those_two_judgments_independent:
  fixes act :: "'a"
    and permitted publicOrder blameworthyMotive blameless :: "'a \<Rightarrow> bool"
  assumes "permitted act"
    "\<forall> a. permitted a \<longrightarrow> publicOrder a"
    "blameworthyMotive act"
    "\<forall> a. blameworthyMotive a \<longrightarrow> \<not> blameless a"
  shows "(permitted act \<and> publicOrder act \<and> \<not> blameless act) \<and> \<not> (\<forall> a. permitted a \<longrightarrow> blameless a)"
  using assms by blast

lemma two_house_designs_can_realize_the_same_general_form_while_neither_specific_outline_is_forced_by_that_form:
  fixes design other :: "'d"
    and realizes chosen :: "'d \<Rightarrow> bool"
  assumes "realizes design \<and> realizes other"
    "chosen design \<and> \<not> chosen other"
  shows "(realizes design \<and> chosen design) \<and> (realizes other \<and> \<not> chosen other) \<and> design \<noteq> other \<and> \<not> (\<forall> d. realizes d \<longrightarrow> chosen d)"
  using assms by blast

lemma recognition_of_a_variable_minor_premise_by_experience_can_join_a_demonstrable_universal_without_itself_being_derived_from_that_universal:
  fixes actual other :: "'c"
    and meets shouldDo perceived :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. meets c \<longrightarrow> shouldDo c"
    "perceived actual"
    "\<forall> c. perceived c \<longrightarrow> meets c"
    "\<not> meets other"
  shows "(meets actual \<and> shouldDo actual) \<and> actual \<noteq> other \<and> \<not> (\<forall> c. meets c)"
  using assms by blast

lemma the_material_requirement_of_a_saw_given_its_work_does_not_make_every_piece_of_that_material_a_saw_or_sufficient_for_its_work:
  fixes saw stock :: "'i"
    and iron suitableForm accomplishesWork :: "'i \<Rightarrow> bool"
  assumes "accomplishesWork saw"
    "\<forall> x. accomplishesWork x \<longrightarrow> iron x \<and> suitableForm x"
    "iron stock \<and> \<not> suitableForm stock"
  shows "(iron saw \<and> suitableForm saw \<and> \<not> accomplishesWork stock) \<and> \<not> (\<forall> x. iron x \<longrightarrow> accomplishesWork x)"
  using assms by blast

lemma removing_a_present_danger_and_procuring_a_further_good_are_distinct_tests_in_isidores_requirements_for_legislation:
  fixes restraint provision :: "'r"
    and removesHarm gainsGood clear :: "'r \<Rightarrow> bool"
  assumes "removesHarm restraint \<and> \<not> gainsGood restraint"
    "gainsGood provision \<and> \<not> removesHarm provision"
    "clear restraint \<and> clear provision"
  shows "(clear restraint \<and> clear provision) \<and> restraint \<noteq> provision \<and> \<not> (\<forall> r. removesHarm r \<longleftrightarrow> gainsGood r)"
  using assms by blast

lemma gaiuss_account_of_the_hortensian_law_distinguishes_the_people_bound_by_a_plebiscite_from_the_people_who_participated_in_making_it:
  fixes patrician commoner :: "'p"
    and participates citizen bound :: "'p \<Rightarrow> bool"
  assumes "citizen patrician \<and> citizen commoner"
    "\<not> participates patrician \<and> participates commoner"
    "\<forall> p. citizen p \<longrightarrow> bound p"
  shows "(bound patrician \<and> \<not> participates patrician) \<and> (bound commoner \<and> participates commoner) \<and> \<not> (\<forall> p. bound p \<longrightarrow> participates p)"
  using assms by blast

lemma the_falcidian_quarter_protects_the_share_of_each_heir_even_when_another_heirs_receipt_already_exceeds_a_quarter_of_the_whole:
  fixes firstShare secondShare firstKeeps secondKeeps :: "nat"
  assumes "firstShare = 40 \<and> secondShare = 40"
    "firstKeeps = 0 \<and> secondKeeps = 20"
  shows "(4 * (firstKeeps + secondKeeps) = firstShare + secondShare) \<and> (4 * firstKeeps < firstShare \<and> secondShare \<le> 4 * secondKeeps)"
  using assms by arith

lemma the_reading_about_purchases_and_the_reading_about_killings_share_the_reference_to_sales_but_supply_different_pairs_of_examples:
  fixes printed variant :: "'w"
    and purchase sale killing :: "'a"
    and cites :: "'w \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "cites printed purchase \<and> cites printed sale"
    "cites variant killing \<and> cites variant sale"
    "\<not> cites variant purchase"
  shows "(cites printed sale \<and> cites variant sale) \<and> (cites printed purchase \<and> \<not> cites variant purchase) \<and> printed \<noteq> variant \<and> purchase \<noteq> killing"
  using assms by blast

lemma the_constitution_classed_as_best_among_human_mixed_governments_does_not_by_that_comparison_alone_rank_above_every_completely_different_form_of_government:
  fixes single mixed :: "'g"
    and superiorInUnity preferableForHumanRule :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "superiorInUnity single mixed"
    "preferableForHumanRule mixed single"
    "\<forall> x y. superiorInUnity x y \<longrightarrow> \<not> superiorInUnity y x"
  shows "(preferableForHumanRule mixed single \<and> \<not> superiorInUnity mixed single) \<and> \<not> (\<forall> a b. preferableForHumanRule a b \<longrightarrow> superiorInUnity a b)"
  using assms by blast

lemma omitting_the_word_citizens_from_the_public_benefit_clause_does_not_turn_a_private_gain_into_the_common_good_of_the_group:
  fixes civic privateCase :: "'r"
    and benefitsAllCitizens servesCommon privateAlone :: "'r \<Rightarrow> bool"
  assumes "benefitsAllCitizens civic"
    "\<forall> r. benefitsAllCitizens r \<longrightarrow> servesCommon r"
    "privateAlone privateCase"
    "\<forall> r. privateAlone r \<longrightarrow> \<not> servesCommon r"
  shows "(servesCommon civic \<and> \<not> servesCommon privateCase) \<and> civic \<noteq> privateCase \<and> \<not> benefitsAllCitizens privateCase"
  using assms by blast

lemma just_exchange_can_follow_the_precept_of_living_together_without_belonging_to_the_class_of_inclinations_shared_by_all_animals:
  fixes life upbringing truth society exchange :: "'g"
    and substantial animal rational recognized pursue :: "'g \<Rightarrow> bool"
  assumes "substantial life"
    "animal upbringing"
    "rational truth \<and> rational society"
    "\<forall> g. substantial g \<or> animal g \<or> rational g \<longrightarrow> recognized g"
    "\<forall> g. recognized g \<longrightarrow> pursue g"
    "\<not> animal truth"
    "pursue society \<longrightarrow> pursue exchange"
    "\<not> animal exchange"
  shows "(pursue society \<and> pursue exchange \<and> \<not> animal exchange) \<and> \<not> (\<forall> g. pursue g \<longrightarrow> animal g)"
proof -
 note h = the_three_orders_of_inclination_include_life_and_the_education_of_children_while_the_inquiry_about_god_and_the_order_of_life_together_are_properly_rational[where life=life and upbringing=upbringing and truth=truth and society=society and substantial=substantial and animal=animal and rational=rational and recognized=recognized and pursue=pursue, OF assms(1-6)]
 from h assms(7-8) show ?thesis by blast
qed

lemma rules_for_those_who_pray_for_the_people_and_those_who_govern_them_can_be_classified_by_public_service_without_classifying_every_trade_as_a_public_office:
  fixes priest governor tradesman :: "'p"
    and prays governs speciallyEntrusted contributes :: "'p \<Rightarrow> bool"
  assumes "prays priest \<and> governs governor"
    "\<forall> p. prays p \<or> governs p \<longrightarrow> speciallyEntrusted p"
    "\<forall> p. speciallyEntrusted p \<longrightarrow> contributes p"
    "contributes tradesman \<and> \<not> speciallyEntrusted tradesman"
  shows "(speciallyEntrusted priest \<and> speciallyEntrusted governor \<and> contributes priest \<and> contributes governor) \<and> \<not> (\<forall> p. contributes p \<longrightarrow> speciallyEntrusted p)"
  using assms by blast

lemma removing_the_enactment_leaves_a_natural_conclusions_force_intact_while_removing_the_sole_ground_of_a_particular_civic_specification:
  fixes conclusion detail :: "'r"
    and enacted withdrawn :: "'t"
    and naturalForce :: "'r \<Rightarrow> bool"
    and statute binds :: "'t \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "naturalForce conclusion \<and> \<not> naturalForce detail"
    "statute enacted conclusion \<and> statute enacted detail"
    "\<not> statute withdrawn conclusion \<and> \<not> statute withdrawn detail"
    "\<forall> t r. binds t r \<longleftrightarrow> naturalForce r \<or> statute t r"
  shows "(binds enacted conclusion \<and> binds enacted detail) \<and> (binds withdrawn conclusion \<and> \<not> binds withdrawn detail) \<and> conclusion \<noteq> detail"
  using assms by blast

end
