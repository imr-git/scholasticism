theory Accuser_Conscience_Discretion_And_Mercy_Disputed
  imports Jurisdiction_Private_Knowledge_And_The_Public_Record_Disputed
begin

lemma deriving_human_justice_from_divine_justice_does_not_by_itself_transfer_every_procedural_power:
  fixes mayJudgeWithoutHumanAccuser modelsDivineJustice :: "'p \<Rightarrow> bool"
    and humanJudge divineJudge :: "'p"
  assumes "mayJudgeWithoutHumanAccuser divineJudge"
    "modelsDivineJustice humanJudge"
    "\<forall> p. modelsDivineJustice p \<longrightarrow> mayJudgeWithoutHumanAccuser divineJudge \<longrightarrow> mayJudgeWithoutHumanAccuser p"
  shows "mayJudgeWithoutHumanAccuser humanJudge"
  using assms by blast

lemma notice_can_reach_a_judge_from_another_source_without_a_personal_accuser:
  fixes notified personallyAccused :: "'c \<Rightarrow> bool"
    and report :: "'c"
  assumes "notified report"
    "\<not> personallyAccused report"
  shows "\<not> (\<forall> c. notified c \<longrightarrow> personallyAccused c)"
  using assms by blast

lemma the_appeal_to_daniels_example_requires_a_rule_extending_its_procedure_to_ordinary_judges:
  fixes exemplar combinedRoles ordinaryPrecedent :: "'c \<Rightarrow> bool"
    and danielCase :: "'c"
  assumes "exemplar danielCase"
    "combinedRoles danielCase"
    "\<forall> c. exemplar c \<longrightarrow> combinedRoles c \<longrightarrow> ordinaryPrecedent c"
  shows "ordinaryPrecedent danielCase"
  using assms by blast

lemma the_commentary_attributed_to_ambrose_uses_judass_case_to_support_the_accuser_requirement:
  fixes wrongKnown formallyAccused expelled :: "'c \<Rightarrow> bool"
    and judasCase :: "'c"
  assumes "wrongKnown judasCase"
    "\<not> formallyAccused judasCase"
    "\<forall> c. expelled c \<longrightarrow> formallyAccused c"
  shows "wrongKnown judasCase \<and> \<not> expelled judasCase"
  using assms by blast

lemma conscience_or_manifest_fact_can_fill_an_accusatory_role_in_aquinass_reading_of_divine_judgment:
  fixes accusingConscience manifestFact accusatoryRole :: "'c \<Rightarrow> bool"
    and interior abel :: "'c"
  assumes "accusingConscience interior"
    "manifestFact abel"
    "\<forall> c. accusingConscience c \<longrightarrow> accusatoryRole c"
    "\<forall> c. manifestFact c \<longrightarrow> accusatoryRole c"
  shows "accusatoryRole interior \<and> accusatoryRole abel"
  using assms by blast

lemma a_corrective_denunciation_and_a_criminal_conviction_have_different_procedural_ends:
  fixes aim :: "'c \<Rightarrow> 'e"
    and denunciation criminalHearing :: "'c"
    and amendment penalty :: "'e"
  assumes "aim denunciation = amendment"
    "aim criminalHearing = penalty"
    "amendment \<noteq> penalty"
  shows "denunciation \<noteq> criminalHearing"
  using assms by metis

lemma daniels_exceptional_commission_leaves_the_distinction_of_ordinary_judicial_roles_intact:
  fixes accuses decides :: "'p \<Rightarrow> bool"
    and claimant adjudicator :: "'p"
  assumes "accuses claimant"
    "decides adjudicator"
    "\<not> accuses adjudicator"
  shows "claimant \<noteq> adjudicator \<and> decides adjudicator"
  using assms by (rule the_offices_of_accusation_and_judgment_have_distinct_functions)

lemma the_appeal_to_james_establishes_that_required_mercy_must_be_possible_in_some_lawful_form:
  fixes owesMercy canShowMercy :: "'p \<Rightarrow> bool"
    and judge :: "'p"
  assumes "owesMercy judge"
    "\<forall> p. owesMercy p \<longrightarrow> canShowMercy p"
  shows "canShowMercy judge"
  using assms by blast

lemma the_argument_from_ezekiel_extends_divine_remission_to_a_human_judge_only_by_an_analogy:
  fixes divinelyRemitted humanMayRemit :: "'c \<Rightarrow> bool"
    and penitent :: "'c"
  assumes "divinelyRemitted penitent"
    "\<forall> c. divinelyRemitted c \<longrightarrow> humanMayRemit c"
  shows "humanMayRemit penitent"
  using assms by blast

lemma a_benefit_to_the_accused_satisfies_the_objections_rule_only_if_no_other_party_is_harmed:
  fixes benefits harms :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and allowed :: "'a \<Rightarrow> bool"
    and accused :: "'p"
    and remission :: "'a"
  assumes "benefits remission accused"
    "\<forall> p. \<not> harms remission p"
    "\<forall> a p. benefits a p \<longrightarrow> (\<forall> q. \<not> harms a q) \<longrightarrow> allowed a"
  shows "allowed remission"
  using assms by blast

lemma deuteronomys_judicial_texts_are_cited_as_cases_where_the_historical_law_withheld_discretion:
  fixes fixedByHistoricalLaw openToOfficer :: "'c \<Rightarrow> bool"
    and adjudication :: "'c"
  assumes "fixedByHistoricalLaw adjudication"
    "\<forall> c. fixedByHistoricalLaw c \<longrightarrow> \<not> openToOfficer c"
  shows "\<not> openToOfficer adjudication"
  using assms by blast

lemma mercy_within_assigned_discretion_does_not_give_the_judge_power_to_remit_a_legally_fixed_obligation:
  fixes discretionary mayMitigate :: "'c \<Rightarrow> bool"
    and openCase fixedCase :: "'c"
  assumes "discretionary openCase"
    "\<not> discretionary fixedCase"
    "\<forall> c. mayMitigate c \<longleftrightarrow> discretionary c"
  shows "mayMitigate openCase \<and> \<not> mayMitigate fixedCase"
  using assms by blast

lemma divine_remission_is_related_to_supreme_authority_and_to_goodness_in_aquinass_account:
  fixes divinelyRemitted accordsWithGoodness legallyArbitrary :: "'c \<Rightarrow> bool"
    and matter :: "'c"
  assumes "divinelyRemitted matter"
    "\<forall> c. divinelyRemitted c \<longrightarrow> accordsWithGoodness c"
    "\<forall> c. accordsWithGoodness c \<longrightarrow> \<not> legallyArbitrary c"
  shows "\<not> legallyArbitrary matter"
  using assms by blast

lemma the_reply_exhibits_two_other_interests_that_the_no_harm_premise_must_consider:
  fixes harms :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and community injured :: "'p"
    and irregularRemission :: "'a"
  assumes "harms irregularRemission community \<or> harms irregularRemission injured"
  shows "\<not> (\<forall> p. \<not> harms irregularRemission p)"
  using assms by blast

end
