theory Being_And_Goodness
  imports Perfection_And_Participation
begin

lemma coextensive_predicates_alone_do_not_identify_their_explanatory_grounds:
  "\<exists>(being :: unit \<Rightarrow> bool) (good :: unit \<Rightarrow> bool) (ground_being :: unit \<Rightarrow> bool) (ground_good :: unit \<Rightarrow> bool).
    (\<forall>x. being x \<longleftrightarrow> good x) \<and> ground_being () \<noteq> ground_good ()"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. False"]) simp

lemma one_actuality_can_ground_both_being_and_goodness_under_different_accounts:
  fixes being actual perfect desirable good :: "'e \<Rightarrow> bool"
  assumes as_being: "\<forall>x. being x \<longleftrightarrow> actual x" and as_perfect: "\<forall>x. actual x \<longleftrightarrow> perfect x"
    and appetite: "\<forall>x. perfect x \<longleftrightarrow> desirable x" and account: "\<forall>x. desirable x \<longleftrightarrow> good x"
    and first: "\<And>x. being x \<Longrightarrow> ground_being x = act x" and last: "\<And>x. good x \<Longrightarrow> ground_good x = act x"
  shows "\<forall>x. (being x \<longleftrightarrow> good x) \<and> (being x \<longrightarrow> ground_being x = ground_good x)"
proof -
  have extension: "\<forall>x. being x \<longleftrightarrow> good x"
    by (rule convertibility_of_good_and_being[where being=being and actual=actual and perfect=perfect and appetible=desirable and good=good, OF as_being as_perfect appetite account])
  from extension first last show ?thesis by force
qed

lemma augustines_qualified_testimony_supplies_one_direction_of_convertibility:
  assumes "\<And>x. being x \<Longrightarrow> good x" "\<And>x. good x \<Longrightarrow> perfect x" "\<And>x. perfect x \<Longrightarrow> actual x" "\<And>x. actual x \<Longrightarrow> being x"
  shows "\<forall>x. being x \<longleftrightarrow> good x" using assms by blast

lemma a_substance_can_exist_without_qualification_while_still_awaiting_its_final_good:
  assumes "substantial x" "\<And>y. substantial y \<Longrightarrow> being_simply y" "\<And>y. substantial y \<Longrightarrow> good_in_a_respect y"
    "\<And>y f. good_simply y \<Longrightarrow> due y f \<Longrightarrow> has y f" "\<exists>f. due x f \<and> \<not> has x f"
  shows "being_simply x \<and> good_in_a_respect x \<and> \<not> good_simply x" using assms by blast

lemma a_final_determination_can_perfect_an_already_existing_bearer:
  assumes "exists_at early \<and> exists_at late" "\<not> complete early \<and> complete late"
  shows "early \<noteq> late \<and> exists_at early \<and> complete late \<and> \<not> (\<forall>t. exists_at t \<longrightarrow> complete t)" using assms by blast

lemma increasing_grades_of_knowledge_need_not_order_substantial_being:
  fixes knowledge :: "'e \<Rightarrow> nat"
  assumes "substantial a \<and> substantial b" "knowledge a < knowledge b"
  shows "(substantial a \<longleftrightarrow> substantial b) \<and> knowledge a \<noteq> knowledge b \<and>
    \<not> (\<forall>x y. (substantial x \<longleftrightarrow> substantial y) \<longrightarrow> knowledge x = knowledge y)" using assms by force

end
