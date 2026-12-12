theory The_Language_Of_Birth_And_The_Sign_Of_Two_Natures
  imports Josephs_Paternity_The_Davidic_Line_And_Virgin_Conception
begin

lemma ambroses_language_of_opening_would_exclude_integrity_if_opening_could_only_mean_its_loss:
  fixes calledOpening losesIntegrity virginBirth :: "'e \<Rightarrow> bool"
    and birth :: "'e"
  assumes "calledOpening birth"
    "\<forall> e. calledOpening e \<longrightarrow> losesIntegrity e"
    "\<forall> e. losesIntegrity e \<longrightarrow> \<not> virginBirth e"
  shows "\<not> virginBirth birth"
  using assms by blast

lemma bedes_distinction_allows_the_legal_description_of_the_firstborn_without_an_inference_to_the_loss_of_integrity:
  fixes emerges calledOpening retainsIntegrity :: "'e \<Rightarrow> bool"
    and birth :: "'e"
  assumes "emerges birth \<and> retainsIntegrity birth"
    "\<forall> e. emerges e \<longrightarrow> calledOpening e"
  shows "calledOpening birth \<and> \<not> (\<forall> e. calledOpening e \<longrightarrow> \<not> retainsIntegrity e)"
  using assms by blast

lemma an_apparent_objection_to_a_real_body_requires_a_universal_rule_about_what_a_real_body_can_do:
  fixes realBody passesClosed :: "'b \<Rightarrow> bool"
    and body :: "'b"
  assumes "passesClosed body"
    "\<forall> b. realBody b \<longrightarrow> \<not> passesClosed b"
  shows "\<not> realBody body"
  using assms by blast

lemma the_same_nativity_can_supply_evidence_for_true_humanity_and_for_divinity_under_different_descriptions:
  fixes fromWoman virginal signsHumanity signsDivinity :: "'e \<Rightarrow> bool"
    and birth :: "'e"
  assumes "fromWoman birth \<and> virginal birth"
    "\<forall> e. fromWoman e \<longrightarrow> signsHumanity e"
    "\<forall> e. virginal e \<longrightarrow> signsDivinity e"
  shows "(signsHumanity birth \<and> signsDivinity birth) \<and> \<not> (\<forall> e. signsDivinity e \<longrightarrow> \<not> signsHumanity e)"
  using assms by blast

lemma a_sign_gregory_reads_after_the_resurrection_cannot_be_reserved_to_glorified_bodies_by_that_example_alone:
  fixes passage glorified :: "'e \<Rightarrow> bool"
    and easter nativity :: "'e"
  assumes "passage easter \<and> glorified easter"
    "\<forall> e. passage e \<longrightarrow> glorified e"
    "\<not> glorified nativity"
  shows "(passage easter \<and> glorified easter) \<and> \<not> passage nativity"
  using assms by blast

lemma an_extraordinary_effect_before_the_passion_does_not_require_a_permanent_endowment_of_a_glorified_body:
  fixes endowment overflow extraordinary divine :: "'e \<Rightarrow> bool"
    and birth :: "'e"
  assumes "\<forall> e. endowment e \<longrightarrow> overflow e"
    "\<not> overflow birth"
    "divine birth"
    "\<forall> e. divine e \<longrightarrow> extraordinary e"
  shows "(extraordinary birth \<and> \<not> endowment birth) \<and> \<not> (\<forall> e. extraordinary e \<longrightarrow> endowment e)"
  using assms by blast

lemma the_sermon_at_ephesus_distinguishes_what_ordinary_birth_displays_from_what_the_sermon_attributes_to_grace:
  fixes ordinary birth integrity :: "'e \<Rightarrow> bool"
    and mary :: "'e"
  assumes "birth mary \<and> integrity mary"
    "\<forall> e. ordinary e \<longrightarrow> birth e \<longrightarrow> \<not> integrity e"
  shows "(birth mary \<and> integrity mary) \<and> \<not> ordinary mary"
  using assms by blast

end
