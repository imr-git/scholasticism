theory Avoiding_An_Evil_And_Fearing_It
  imports Moral_Fear
begin

lemma different_appraisals_can_form_distinct_objects_in_one_and_the_same_circumstance:
  fixes obj :: "'a \<Rightarrow> 'g" and occasion :: "'g \<Rightarrow> 'c" and good evil :: "'g \<Rightarrow> bool"
  assumes bad: "evil (obj fear)" and wanted: "good (obj hope)"
    and opposed: "\<forall>g. good g \<longrightarrow> \<not> evil g" and same: "occasion (obj fear) = occasion (obj hope)"
  shows "(obj fear \<noteq> obj hope \<and> occasion (obj fear) = occasion (obj hope)) \<and>
    \<not> (\<forall>g k. occasion g = occasion k \<longrightarrow> g = k)"
proof -
  have distinct: "obj fear \<noteq> obj hope"
    by (rule fear_and_hope_distinguished_by_object[where apprehendedEvil=evil and apprehendedGood=good]; fact)
  show ?thesis using distinct same by blast
qed

lemma a_person_can_avoid_an_evil_without_taking_it_for_a_threat_beyond_resistance:
  fixes avoids future difficult resists fears :: "'g \<Rightarrow> bool"
  assumes "avoids manageable \<and> resists manageable" "fears threat" "\<And>g. fears g \<Longrightarrow> avoids g \<and> future g \<and> difficult g \<and> \<not> resists g"
  shows "(avoids manageable \<and> \<not> fears manageable) \<and> (avoids threat \<and> difficult threat) \<and> \<not> (\<forall>g. avoids g \<longrightarrow> fears g)"
  using assms by blast

lemma a_shared_origin_alone_does_not_imply_that_the_cessation_of_fear_removes_every_affection:
  shows "\<exists>love fear craving :: bool \<Rightarrow> bool. (\<forall>t. fear t \<longrightarrow> love t) \<and> (\<forall>t. craving t \<longrightarrow> love t) \<and>
    (\<exists>t. fear t) \<and> (\<exists>t. love t \<and> \<not> fear t \<and> craving t)"
  by (rule exI[of _ "\<lambda>t. True"], rule exI[of _ "\<lambda>t. t"], rule exI[of _ "\<lambda>t. \<not> t"], simp add: ex_bool_eq)

lemma the_absence_of_disturbed_fear_can_track_the_quieting_of_a_common_attachment:
  fixes attachment fear craving grief emptyJoy :: "'p \<Rightarrow> bool"
  assumes "\<And>s. attachment s \<Longrightarrow> fear s" "\<not> fear p" "\<And>s. craving s \<Longrightarrow> attachment s"
    "\<And>s. grief s \<Longrightarrow> attachment s" "\<And>s. emptyJoy s \<Longrightarrow> attachment s"
  shows "\<not> attachment p \<and> \<not> craving p \<and> \<not> grief p \<and> \<not> emptyJoy p"
  using assms by blast

lemma a_future_harm_can_ground_a_fear_before_it_causes_the_corresponding_sorrow:
  fixes imagined present afraid sorrowful :: "'t \<Rightarrow> bool"
  assumes "imagined now" "\<not> present now" "present later" "\<And>t. imagined t \<Longrightarrow> afraid t"
    "\<And>t. present t \<Longrightarrow> sorrowful t" "\<And>t. sorrowful t \<Longrightarrow> present t"
  shows "(afraid now \<and> \<not> sorrowful now) \<and> sorrowful later \<and> \<not> (\<forall>t. afraid t \<longrightarrow> sorrowful t)"
  using assms by blast

lemma inability_to_master_an_evil_does_not_entail_that_every_way_of_avoiding_it_is_closed:
  shows "\<exists>withinPower :: bool \<Rightarrow> bool. \<not> withinPower False \<and> withinPower True \<and>
    \<not> (\<not> withinPower False \<longrightarrow> (\<forall>action. \<not> withinPower action))"
  by (rule exI[of _ "\<lambda>action. action"], simp add: all_bool_eq)

lemma one_desire_can_explain_flight_which_is_taken_up_by_a_distinct_appetitive_power:
  fixes faculty :: "'e \<Rightarrow> 'f" and moves :: "'e \<Rightarrow> 'e \<Rightarrow> bool" and general arduous :: "'f"
  assumes "moves desire flight" "moves flight fear" "faculty desire = general" "faculty fear = arduous" "general \<noteq> arduous"
  shows "(\<exists>x. moves desire x \<and> moves x fear) \<and> faculty desire \<noteq> faculty fear \<and>
    \<not> (\<forall>x y z. moves x y \<longrightarrow> moves y z \<longrightarrow> faculty x = faculty z)"
  using assms by blast

end
