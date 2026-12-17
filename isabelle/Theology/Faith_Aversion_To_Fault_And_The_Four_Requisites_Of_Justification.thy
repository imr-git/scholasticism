theory Faith_Aversion_To_Fault_And_The_Four_Requisites_Of_Justification
  imports The_Terminology_Of_Justification_And_The_Consent_Of_The_Recipient
begin

lemma the_four_other_scriptural_attributions_exclude_an_exclusive_rule_of_attribution_to_faith:
  fixes fear love humility mercy faith :: "'v"
    and scripturalRole :: "'v \<Rightarrow> bool"
  assumes "scripturalRole fear \<and> scripturalRole love \<and> scripturalRole humility \<and> scripturalRole mercy"
    "fear \<noteq> faith"
  shows "(scripturalRole love \<and> scripturalRole humility \<and> scripturalRole mercy) \<and> \<not> (\<forall> v. scripturalRole v \<longrightarrow> v = faith)"
  using assms by blast

lemma mercy_can_precede_accompany_or_follow_justification_according_to_its_relation_to_the_change:
  fixes gift :: "'a"
    and prepares neighborLove satisfies before concurrent after :: "'a \<Rightarrow> bool"
  assumes "prepares gift \<or> neighborLove gift \<or> satisfies gift"
    "\<forall> a. prepares a \<longrightarrow> before a"
    "\<forall> a. neighborLove a \<longrightarrow> concurrent a"
    "\<forall> a. satisfies a \<longrightarrow> after a"
  shows "before gift \<or> concurrent gift \<or> after gift"
  using assms by blast

lemma alternative_knowledge_of_god_would_displace_faith_if_every_mode_furnished_the_same_sufficient_knowledge:
  fixes natural wisdom :: "'k"
    and knows sufficient :: "'k \<Rightarrow> bool"
  assumes "knows natural \<and> knows wisdom"
    "\<forall> k. knows k \<longrightarrow> sufficient k"
  shows "sufficient natural \<and> sufficient wisdom"
  using assms by blast

lemma knowing_god_naturally_and_knowing_through_wisdom_do_not_supply_two_independent_substitutes_for_faith:
  fixes natural wisdom :: "'k"
    and reachesJustifier sufficient presupposesFaith independent :: "'k \<Rightarrow> bool"
  assumes "\<not> reachesJustifier natural"
    "\<forall> k. sufficient k \<longrightarrow> reachesJustifier k"
    "presupposesFaith wisdom"
    "\<forall> k. independent k \<longrightarrow> \<not> presupposesFaith k"
  shows "\<not> sufficient natural \<and> \<not> independent wisdom"
  using assms by blast

lemma requiring_explicit_thought_about_every_article_of_faith_would_make_the_allotted_instant_too_short:
  fixes moment :: "'s"
    and sufficientTime surveysCreed requiredFaith :: "'s \<Rightarrow> bool"
  assumes "\<not> sufficientTime moment"
    "\<forall> s. surveysCreed s \<longrightarrow> sufficientTime s"
    "\<forall> s. requiredFaith s \<longrightarrow> surveysCreed s"
  shows "\<not> requiredFaith moment"
  using assms by blast

lemma pauls_specific_object_of_belief_does_not_require_a_present_survey_of_all_the_articles:
  fixes disciple :: "'p"
    and believesJustifier throughChrist possessesRequiredAct reviewsAll :: "'p \<Rightarrow> bool"
  assumes "believesJustifier disciple \<and> throughChrist disciple"
    "\<forall> p. believesJustifier p \<longrightarrow> throughChrist p \<longrightarrow> possessesRequiredAct p"
    "\<not> reviewsAll disciple"
  shows "possessesRequiredAct disciple \<and> \<not> (\<forall> p. possessesRequiredAct p \<longrightarrow> reviewsAll p)"
  using assms by blast

lemma pauls_justification_by_faith_connects_peace_with_god_to_those_so_justified:
  fixes disciple :: "'p"
    and byFaith justified hasPeace :: "'p \<Rightarrow> bool"
  assumes "byFaith disciple"
    "\<forall> p. byFaith p \<longrightarrow> justified p"
    "\<forall> p. byFaith p \<longrightarrow> hasPeace p"
  shows "justified disciple \<and> hasPeace disciple"
  using assms by blast

lemma the_psalms_divine_turning_and_the_condition_of_approach_in_hebrews_explain_the_motion_of_faith:
  fixes disciple :: "'p"
    and capableJustified turnedToGod believes :: "'p \<Rightarrow> bool"
  assumes "capableJustified disciple"
    "\<forall> p. capableJustified p \<longrightarrow> turnedToGod p"
    "\<forall> p. turnedToGod p \<longrightarrow> believes p"
  shows "turnedToGod disciple \<and> believes disciple"
proof -
  note faith = turning_to_god_requires_the_movement_of_faith[where a=disciple and adultJustified=capableJustified and turnsToGod=turnedToGod and believes=believes, OF assms]
  from faith assms(1,2) show ?thesis by blast
qed

lemma an_exclusive_positive_object_rule_for_charity_would_make_a_separate_movement_against_sin_unnecessary:
  fixes disciple :: "'p"
    and charity covers excludesAversion :: "'p \<Rightarrow> bool"
  assumes "charity disciple"
    "\<forall> p. charity p \<longrightarrow> covers p"
    "\<forall> p. charity p \<longrightarrow> excludesAversion p"
  shows "covers disciple \<and> excludesAversion disciple"
  using assms by blast

lemma loving_the_end_can_require_rejection_of_what_separates_the_lover_from_it:
  fixes disciple :: "'p"
    and fault :: "'f"
    and lovesGod :: "'p \<Rightarrow> bool"
    and separates rejects :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "lovesGod disciple"
    "separates disciple fault"
    "\<forall> p f. lovesGod p \<longrightarrow> separates p f \<longrightarrow> rejects p f"
  shows "rejects disciple fault \<and> \<not> (\<forall> p f. lovesGod p \<longrightarrow> \<not> rejects p f)"
  using assms by blast

lemma forgetting_what_is_behind_would_exclude_repentant_recollection_if_every_recollection_were_a_return_of_love:
  fixes fault :: "'f"
    and behind recalls avoids :: "'f \<Rightarrow> bool"
  assumes "behind fault"
    "\<forall> f. behind f \<longrightarrow> avoids f"
    "\<forall> f. avoids f \<longrightarrow> \<not> recalls f"
  shows "\<not> recalls fault"
  using assms by blast

lemma recalling_an_earlier_fault_to_reject_it_can_realize_departure_from_the_object_once_loved:
  fixes fault :: "'f"
    and considers detests returnsByLove leaves :: "'f \<Rightarrow> bool"
  assumes "considers fault \<and> detests fault"
    "\<forall> f. detests f \<longrightarrow> \<not> returnsByLove f"
    "\<forall> f. detests f \<longrightarrow> leaves f"
  shows "(considers fault \<and> leaves fault) \<and> \<not> returnsByLove fault"
  using assms by blast

lemma a_requirement_of_current_recall_of_each_forgiven_offense_would_exclude_pardon_for_forgotten_offenses:
  fixes forgotten :: "'f"
    and remembers pardoned :: "'f \<Rightarrow> bool"
  assumes "\<not> remembers forgotten"
    "\<forall> f. pardoned f \<longrightarrow> remembers f"
  shows "\<not> pardoned forgotten"
  using assms by blast

lemma a_general_disposition_to_detest_every_committed_fault_can_extend_to_a_forgotten_fault_if_it_returns_to_memory:
  fixes forgotten :: "'f"
    and committed remembered withinRepentance contriteIfRecalled :: "'f \<Rightarrow> bool"
  assumes "committed forgotten \<and> \<not> remembered forgotten"
    "\<forall> f. committed f \<longrightarrow> withinRepentance f"
    "\<forall> f. withinRepentance f \<longrightarrow> contriteIfRecalled f"
  shows "(withinRepentance forgotten \<and> contriteIfRecalled forgotten) \<and> \<not> (\<forall> f. withinRepentance f \<longrightarrow> remembered f)"
  using assms by blast

lemma the_psalmists_resolution_to_confess_and_the_divine_pardon_supply_a_case_of_acknowledgment_with_remission:
  fixes psalmist :: "'p"
    and resolvesToConfess acknowledges forgiven :: "'p \<Rightarrow> bool"
  assumes "resolvesToConfess psalmist"
    "\<forall> p. resolvesToConfess p \<longrightarrow> acknowledges p"
    "forgiven psalmist"
  shows "\<exists> p. acknowledges p \<and> forgiven p"
  using assms by blast

lemma augustines_affective_account_explains_how_the_two_ends_of_conversion_can_be_realized_in_the_same_person:
  fixes disciple :: "'p"
    and turns leaves seeks detests desires :: "'p \<Rightarrow> bool"
  assumes "turns disciple"
    "\<forall> p. turns p \<longrightarrow> leaves p \<and> seeks p"
    "\<forall> p. leaves p \<longrightarrow> detests p"
    "\<forall> p. seeks p \<longrightarrow> desires p"
  shows "(leaves disciple \<and> seeks disciple) \<and> detests disciple \<and> desires disciple"
proof -
  note motion = a_free_turning_to_justice_includes_leaving_sin[where a=disciple and turns=turns and leavesSin=leaves and seeksJustice=seeks and detests=detests and desires=desires, OF assms]
  from motion assms(1,2) show ?thesis by blast
qed

lemma if_the_whole_cannot_be_one_of_its_parts_identifying_justification_with_remission_would_exclude_remission_as_a_part:
  fixes justification remission :: "'e"
    and properPart :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "justification = remission"
    "\<forall> e. \<not> properPart e e"
  shows "\<not> properPart remission justification"
  using assms by metis

lemma denomination_from_the_terminus_allows_a_required_terminus_and_other_principles_of_attainment:
  fixes pardon gift :: "'e"
    and required isTerminus :: "'e \<Rightarrow> bool"
  assumes "isTerminus pardon"
    "\<forall> e. isTerminus e \<longrightarrow> required e"
    "required gift"
    "gift \<noteq> pardon"
  shows "(required pardon \<and> required gift) \<and> \<not> (\<forall> e. required e \<longrightarrow> e = pardon)"
  using assms by blast

lemma identifying_bestowal_and_remission_as_one_act_excludes_counting_them_as_two_distinct_acts:
  fixes bestowal remission :: "'e"
    and actOf :: "'e \<Rightarrow> 'e"
    and countAsTwo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "actOf bestowal = actOf remission"
    "\<forall> x y. countAsTwo x y \<longrightarrow> actOf x \<noteq> actOf y"
  shows "\<not> countAsTwo bestowal remission"
  using assms by blast

lemma one_divine_act_can_bestow_and_remove_with_a_difference_in_the_objects_of_the_two_descriptions:
  fixes bestow remove :: "'d"
    and actOf :: "'d \<Rightarrow> 'a"
    and objectOf :: "'d \<Rightarrow> 'o"
  assumes "actOf bestow = actOf remove"
    "objectOf bestow \<noteq> objectOf remove"
  shows "(actOf bestow = actOf remove \<and> objectOf bestow \<noteq> objectOf remove) \<and> \<not> (\<forall> x y. actOf x = actOf y \<longrightarrow> objectOf x = objectOf y)"
  using assms by blast

lemma causal_priority_prevents_a_cause_and_its_effect_from_being_counted_as_coequal_species_under_the_proposed_rule:
  fixes contrition remission :: "'e"
    and prior coordinate :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "prior contrition remission"
    "\<forall> x y. coordinate x y \<longrightarrow> \<not> prior x y"
  shows "\<not> coordinate contrition remission"
  using assms by blast

lemma two_requisites_of_one_completion_can_be_ordered_even_if_coequal_species_cannot_be_so_ordered:
  fixes principle endpoint :: "'e"
    and requisite :: "'e \<Rightarrow> bool"
    and prior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "requisite principle \<and> requisite endpoint"
    "prior principle endpoint"
  shows "(requisite principle \<and> requisite endpoint) \<and> \<not> (\<forall> x y. requisite x \<longrightarrow> requisite y \<longrightarrow> \<not> prior x y)"
  using assms by blast

lemma isaiahs_fruit_of_taking_away_sin_supplies_the_end_that_an_account_of_justification_must_include:
  fixes remission :: "'e"
    and fruit terminus mustInclude :: "'e \<Rightarrow> bool"
  assumes "fruit remission"
    "\<forall> e. fruit e \<longrightarrow> terminus e"
    "\<forall> e. terminus e \<longrightarrow> mustInclude e"
  shows "terminus remission \<and> mustInclude remission"
  using assms by blast

lemma three_metaphysical_roles_yield_four_requisites_because_the_moved_will_has_two_directions:
  fixes disciple :: "'p"
    and justified divineMotion freeMotion arrival infusion faith aversion pardon :: "'p \<Rightarrow> bool"
  assumes "justified disciple"
    "\<forall> p. justified p \<longrightarrow> divineMotion p \<and> freeMotion p \<and> arrival p"
    "\<forall> p. divineMotion p \<longrightarrow> infusion p"
    "\<forall> p. freeMotion p \<longrightarrow> faith p \<and> aversion p"
    "\<forall> p. arrival p \<longrightarrow> pardon p"
  shows "(divineMotion disciple \<and> freeMotion disciple \<and> arrival disciple) \<and> infusion disciple \<and> faith disciple \<and> aversion disciple \<and> pardon disciple"
proof -
  note four = the_four_elements_follow_from_mover_recipient_and_terminus[where a=disciple and justification=justified and divineMotion=divineMotion and freeMotion=freeMotion and arrival=arrival and infusion=infusion and faith=faith and detestation=aversion and remission=pardon, OF assms]
  from four assms(1,2) show ?thesis by blast
qed

end
