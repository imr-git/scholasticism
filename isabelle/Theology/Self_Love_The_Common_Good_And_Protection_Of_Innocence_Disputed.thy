theory Self_Love_The_Common_Good_And_Protection_Of_Innocence_Disputed
  imports Public_Judgment_And_The_Limits_Of_Ecclesial_Office_Disputed
begin

lemma excluding_strict_injustice_to_oneself_does_not_exhaust_aquinas_distinct_question_about_charity_toward_oneself:
  fixes strictJustice :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<forall> x y. strictJustice x y \<longrightarrow> x \<noteq> y"
  shows "\<not> strictJustice person person"
  using assms by (rule giving_oneself_what_one_already_has_lacks_the_distinct_other_required_by_the_strict_relational_case)

lemma holding_public_office_and_being_subject_to_judgment_do_not_settle_jurisdiction_over_ones_own_case:
  fixes holdsOffice answerable mayJudgeOwn :: "'p \<Rightarrow> bool"
    and official :: "'p"
  assumes "holdsOffice official \<and> answerable official"
    "\<not> mayJudgeOwn official"
  shows "\<not> (\<forall> p. holdsOffice p \<longrightarrow> answerable p \<longrightarrow> mayJudgeOwn p)"
  using assms by blast

lemma the_lesser_danger_analogy_depends_on_a_prior_comparison_of_the_alternatives:
  fixes lessSerious justifiedByLesserRisk :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "\<forall> c. justifiedByLesserRisk c \<longrightarrow> lessSerious c"
    "\<not> lessSerious caseInPoint"
  shows "\<not> justifiedByLesserRisk caseInPoint"
  using assms by blast

lemma the_citation_of_samson_in_hebrews_does_not_by_itself_approve_every_deed_in_the_judges_narrative:
  fixes praised :: "'p \<Rightarrow> bool"
    and attributed :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and approved :: "'e \<Rightarrow> bool"
    and figure :: "'p"
    and episode :: "'e"
  assumes "praised figure"
    "attributed episode figure"
    "\<not> approved episode"
  shows "\<not> (\<forall> p e. praised p \<longrightarrow> attributed e p \<longrightarrow> approved e)"
  using assms by blast

lemma a_narrators_description_and_the_criterion_of_the_virtue_of_fortitude_must_be_connected_by_a_further_premise:
  fixes describedAsBrave genuinelyCourageous :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "describedAsBrave episode"
    "\<not> genuinelyCourageous episode"
  shows "\<not> (\<forall> a. describedAsBrave a \<longrightarrow> genuinelyCourageous a)"
  using assms by blast

lemma augustines_human_scope_for_the_commandment_includes_the_person_who_receives_the_command:
  fixes human protectedByPrecept :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "human agent"
    "\<forall> p. human p \<longrightarrow> protectedByPrecept p"
  shows "protectedByPrecept agent"
  using assms by blast

lemma a_persons_own_good_and_the_good_of_the_community_supply_distinct_relations_in_aquinas_answer:
  fixes memberOf lifeContributesTo :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and person :: "'p"
    and community :: "'c"
  assumes "memberOf person community"
    "\<forall> p c. memberOf p c \<longrightarrow> lifeContributesTo p c"
  shows "\<exists> c. memberOf person c \<and> lifeContributesTo person c"
  using assms by (rule the_preservation_of_one_members_life_is_also_a_good_of_the_community)

lemma the_requirement_of_another_judge_excludes_even_an_official_from_judging_the_officials_own_cause:
  fixes competentJudge :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and official :: "'p"
  assumes "\<forall> judge party. competentJudge judge party \<longrightarrow> judge \<noteq> party"
  shows "\<not> competentJudge official official"
  using assms by blast

lemma an_assault_without_the_victims_consent_cannot_supply_a_ground_of_moral_fault_in_the_victim:
  fixes assents responsibleForAssailantsWrong :: "'p \<Rightarrow> bool"
    and victim :: "'p"
  assumes "\<not> assents victim"
    "\<forall> p. responsibleForAssailantsWrong p \<longrightarrow> assents p"
  shows "\<not> responsibleForAssailantsWrong victim"
  using assms by blast

lemma an_exceptional_interpretation_of_a_scriptural_episode_does_not_supply_a_universal_rule_for_other_readers:
  fixes exceptionAttributed ordinaryCase :: "'e \<Rightarrow> bool"
    and episode comparison :: "'e"
  assumes "exceptionAttributed episode"
    "ordinaryCase comparison \<and> \<not> exceptionAttributed comparison"
  shows "exceptionAttributed episode \<and> \<not> (\<forall> e. ordinaryCase e \<longrightarrow> exceptionAttributed e)"
  using assms by blast

lemma a_description_of_apparent_courage_does_not_establish_the_formal_end_of_fortitude:
  fixes appearsCourageous perseveresForGood exemplifiesVirtue :: "'a \<Rightarrow> bool"
    and narrativeAct :: "'a"
  assumes "appearsCourageous narrativeAct"
    "\<not> perseveresForGood narrativeAct"
    "\<forall> a. exemplifiesVirtue a \<longrightarrow> perseveresForGood a"
  shows "appearsCourageous narrativeAct \<and> \<not> exemplifiesVirtue narrativeAct"
  using assms by blast

lemma praise_for_abrahams_fear_of_god_is_distinct_from_a_universal_precept_about_the_deed_proposed_in_genesis:
  fixes signalOfFear generalPrecept :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "signalOfFear episode"
    "\<not> generalPrecept episode"
  shows "\<not> (\<forall> a. signalOfFear a \<longrightarrow> generalPrecept a)"
  using assms by blast

lemma an_unintended_benefit_to_a_victim_does_not_establish_the_justice_of_the_act_that_injured_the_person:
  fixes laterGood intrinsicallyJust :: "'a \<Rightarrow> bool"
    and injury :: "'a"
  assumes "laterGood injury"
    "\<not> intrinsicallyJust injury"
  shows "\<not> (\<forall> a. laterGood a \<longrightarrow> intrinsicallyJust a)"
  using assms by blast

lemma an_appearance_of_guilt_created_by_false_witnesses_can_diverge_from_the_innocent_persons_actual_condition:
  fixes allegedGuilty guilty :: "'p \<Rightarrow> bool"
    and innocentPerson :: "'p"
  assumes "allegedGuilty innocentPerson \<and> \<not> guilty innocentPerson"
  shows "\<not> (\<forall> p. allegedGuilty p \<longrightarrow> guilty p)"
  using assms by blast

lemma exoduss_protection_of_the_innocent_excludes_treating_an_innocent_person_as_personally_culpable:
  fixes innocent guilty treatedAsCulpableWithJustice :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "innocent person"
    "\<forall> p. innocent p \<longrightarrow> \<not> guilty p"
    "\<forall> p. treatedAsCulpableWithJustice p \<longrightarrow> guilty p"
  shows "\<not> treatedAsCulpableWithJustice person"
  using assms by (rule innocence_excludes_the_claim_of_personal_culpability)

lemma aquinas_attributes_the_genesis_narrative_to_divine_dominion_and_distinguishes_the_human_agent_from_its_source:
  fixes attributedDivineSource independentHumanTitle :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "attributedDivineSource agent"
    "\<forall> p. attributedDivineSource p \<longrightarrow> \<not> independentHumanTitle p"
  shows "\<not> independentHumanTitle agent"
  using assms by blast

lemma an_unintended_further_good_cannot_be_inferred_to_be_the_moral_object_merely_because_it_follows_the_act:
  fixes causes intends :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and intended incidental :: "'e"
  assumes "causes act intended"
    "causes act incidental"
    "intends act intended"
    "\<not> intends act incidental"
  shows "(\<exists> e. causes act e \<and> intends act e) \<and> (\<exists> e. causes act e \<and> \<not> intends act e)"
  using assms by (rule two_effects_of_one_act_need_not_share_the_same_intention)

lemma a_manifestly_unjust_sentence_fails_the_condition_under_which_a_minister_can_owe_obedience_to_it:
  fixes manifestInjustice mayDemandObedience :: "'j \<Rightarrow> bool"
    and finding :: "'j"
  assumes "manifestInjustice finding"
    "\<forall> j. mayDemandObedience j \<longrightarrow> \<not> manifestInjustice j"
  shows "\<not> mayDemandObedience finding"
  using assms by blast

end
