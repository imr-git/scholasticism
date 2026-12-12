theory What_Nature_Inclines_And_Apprehension_Completes
  imports Moral_Fear Passions_In_Christ
begin

lemma an_unperceived_threat_to_life_can_be_contrary_to_nature_without_yet_being_feared:
  fixes corruptive contrary feared apprehended :: "'g \<Rightarrow> bool"
  assumes harm: "corruptive hidden" and life: "\<forall>g. corruptive g \<longrightarrow> contrary g"
    and perception: "\<forall>g. feared g \<longrightarrow> apprehended g" and unknown: "\<not> apprehended hidden" and manifest: "feared visible"
  shows "(contrary hidden \<and> \<not> feared hidden) \<and> apprehended visible \<and> hidden \<noteq> visible"
  using natural_fear_still_requires_apprehension[OF harm life perception unknown] manifest perception by blast

lemma the_two_senses_of_natural_movement_overlap_without_coinciding:
  shows "\<exists>inclined apprehensionNeeded :: bool \<Rightarrow> bool. (\<forall>x. inclined x) \<and>
    (\<exists>x. inclined x \<and> \<not> apprehensionNeeded x) \<and> (\<exists>x. inclined x \<and> apprehensionNeeded x) \<and>
    \<not> (\<forall>x. inclined x \<longrightarrow> \<not> apprehensionNeeded x)"
  by (rule exI[of _ "\<lambda>x. True"], rule exI[of _ "\<lambda>x. x"], simp add: ex_bool_eq all_bool_eq)

lemma actually_fearing_an_evil_leaves_open_what_kind_of_good_it_threatens:
  fixes feared threatensBeing frustrates :: "'g \<Rightarrow> bool"
  assumes "feared death \<and> threatensBeing death" "feared setback \<and> frustrates setback" "\<not> threatensBeing setback"
  shows "death \<noteq> setback \<and> (feared setback \<and> \<not> threatensBeing setback) \<and> \<not> (\<forall>g. feared g \<longrightarrow> threatensBeing g)"
  using assms by blast

lemma the_natural_recoil_in_damascenes_example_need_not_be_fear_born_of_ignorance:
  fixes harm recoil uncertainFear foreknown :: "'g \<Rightarrow> bool"
  assumes future: "harm death" and knowledge: "foreknown death"
    and nature: "\<forall>g. harm g \<longrightarrow> recoil g" and doubt: "\<forall>g. uncertainFear g \<longrightarrow> \<not> foreknown g"
  shows "(recoil death \<and> foreknown death) \<and> \<not> uncertainFear death \<and> \<not> (\<forall>g. recoil g \<longrightarrow> uncertainFear g)"
proof -
  have natural: "recoil death \<and> \<not> uncertainFear death"
    by (rule foreknowledge_allows_recoil_without_fear_from_uncertainty[where future_harm=harm and certain=foreknown]; use future knowledge nature doubt in blast)
  show ?thesis using natural knowledge by blast
qed

lemma abrahams_single_promised_good_can_have_opposite_prospects_under_two_grounds:
  fixes groundsExpectation :: "'b \<Rightarrow> 'g \<Rightarrow> bool" and nature promise :: "'b"
  assumes "\<not> groundsExpectation nature offspring" "groundsExpectation promise offspring"
  shows "nature \<noteq> promise \<and> (\<exists>g. \<not> groundsExpectation nature g \<and> groundsExpectation promise g) \<and>
    \<not> (\<forall>b c g. groundsExpectation b g \<longrightarrow> groundsExpectation c g)"
  using assms by blast

lemma a_natural_tendency_to_resist_harm_does_not_suffice_for_fear_or_delight:
  fixes inclined resists apprehends fears delights :: "'b \<Rightarrow> bool"
  assumes "inclined body" "\<And>b. inclined b \<Longrightarrow> resists b" "\<not> apprehends body"
    "\<And>b. fears b \<Longrightarrow> apprehends b" "\<And>b. delights b \<Longrightarrow> apprehends b"
  shows "(inclined body \<and> resists body) \<and> (\<not> fears body \<and> \<not> delights body) \<and> \<not> (\<forall>b. inclined b \<longrightarrow> fears b)"
  using assms by blast

end
