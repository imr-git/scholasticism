theory The_Four_Conditions_Of_A_Hoped_For_Good
  imports Moral_Hope Desire_Hope_And_The_Return_To_Rest
begin

datatype object_mark = Good_Mark | Future_Mark | Difficult_Mark | Attainable_Mark

definition fits_hope :: "(object_mark \<Rightarrow> bool) \<Rightarrow> bool" where
  "fits_hope profile = (\<forall>m. profile m)"

lemma each_condition_removes_objects_that_the_other_three_conditions_would_admit:
  "\<exists>profile. (\<forall>k. k \<noteq> missing \<longrightarrow> profile k) \<and> \<not> profile missing \<and> \<not> fits_hope profile"
  by (rule exI[of _ "\<lambda>k. k \<noteq> missing"], simp add: fits_hope_def)

lemma desire_and_hope_can_share_a_prize_while_only_desire_reaches_the_easy_good:
  fixes desired hoped difficult futureGood possible :: "'g \<Rightarrow> bool"
  assumes goal: "hoped prize" and wanted: "desired easy" and easier: "futureGood easy \<and> \<not> difficult easy"
    and marks: "\<forall>g. hoped g \<longrightarrow> futureGood g \<and> difficult g \<and> possible g" and prior: "\<And>g. hoped g \<Longrightarrow> desired g"
  shows "(desired prize \<and> hoped prize) \<and> (desired easy \<and> \<not> hoped easy) \<and>
    (\<exists>g. futureGood g \<and> difficult g) \<and> \<not> (\<forall>g. futureGood g \<longrightarrow> difficult g)"
proof -
  have prize: "futureGood prize \<and> difficult prize" using marks goal by blast
  have overlap: "(\<exists>g. futureGood g \<and> difficult g) \<and> \<not> (\<forall>g. futureGood g \<longrightarrow> difficult g)"
    using the_range_of_simple_good_includes_arduous_goods_and_can_exceed_their_range[OF conjunct1[OF prize] conjunct2[OF prize] conjunct1[OF easier] conjunct2[OF easier]] by blast
  from hope_is_narrower_than_desire[where hoped=hoped and desired=desired and arduous=difficult and futureGood=futureGood and possible=possible and easy=easy, OF marks wanted conjunct2[OF easier]] goal prior overlap show ?thesis by blast
qed

lemma the_shared_place_of_desire_and_hope_in_two_lists_does_not_make_the_passions_identical:
  "\<exists>salient desired hoped :: bool \<Rightarrow> bool. (\<exists>g. salient g \<and> hoped g) \<and>
    (\<forall>g. salient g \<longrightarrow> (desired g = hoped g)) \<and> (\<forall>g. hoped g \<longrightarrow> desired g) \<and> \<not> (\<forall>g. desired g \<longrightarrow> hoped g)"
  by (rule exI[of _ "\<lambda>g. g"], rule exI[of _ "\<lambda>g. True"], rule exI[of _ "\<lambda>g. g"], simp add: ex_bool_eq all_bool_eq)

lemma the_two_faculty_assignments_exclude_identity_of_species_under_a_common_classification:
  fixes kind :: "'a \<Rightarrow> 's" and faculty :: "'a \<Rightarrow> 'p"
  assumes "faculty hope = irascible" "faculty desire = concupiscible" "irascible \<noteq> concupiscible"
    "\<And>a b. kind a = kind b \<Longrightarrow> faculty a = faculty b"
  shows "kind hope \<noteq> kind desire" using assms by metis

lemma believing_a_helper_able_does_not_entail_expecting_his_help_for_oneself:
  "\<exists>canHelp expectsHelp desires hopes :: bool \<Rightarrow> bool. (\<forall>p. canHelp p \<and> desires p) \<and>
    (\<forall>p. hopes p = (desires p \<and> expectsHelp p)) \<and> (hopes True \<and> \<not> hopes False) \<and> \<not> (\<forall>p. canHelp p \<longrightarrow> expectsHelp p)"
  by (rule exI[of _ "\<lambda>p. True"], rule exI[of _ "\<lambda>p. p"], rule exI[of _ "\<lambda>p. True"], rule exI[of _ "\<lambda>p. p"], simp add: ex_bool_eq all_bool_eq)

lemma an_estimate_of_attainability_guides_pursuit_without_ensuring_attainment:
  fixes desires judgesPossible pursues attains :: "'t \<Rightarrow> bool"
  assumes "desires ambitious \<and> desires resigned" "pursues ambitious \<and> \<not> attains ambitious" "\<not> judgesPossible resigned"
    "\<And>t. pursues t \<Longrightarrow> judgesPossible t"
  shows "(desires resigned \<and> \<not> pursues resigned) \<and> (judgesPossible ambitious \<and> \<not> attains ambitious) \<and> \<not> (\<forall>t. judgesPossible t \<longrightarrow> attains t)"
  using assms by blast

end
