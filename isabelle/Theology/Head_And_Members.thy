theory Head_And_Members
  imports Fullness_Of_Grace
begin

lemma priority_fullness_and_direction:
  fixes near degree :: "'m \<Rightarrow> nat"
  assumes highest: "\<And>m. near m \<le> near christ" and influx: "\<And>x y. near x \<le> near y \<Longrightarrow> degree x \<le> degree y"
    and all_effects: "\<And>e. realized e \<Longrightarrow> from_source christ e" and direction: "\<And>m. governs christ m"
  shows "(\<forall>m. near m \<le> near christ \<and> degree m \<le> degree christ \<and> governs christ m) \<and>
    (\<forall>e. realized e \<longrightarrow> from_source christ e)"
  using two_dimensions_of_fullness[where near=near and degree=degree and realized=realized and from_source=from_source
          and christ=christ, OF highest influx all_effects] highest direction by blast

lemma nested_communities_admit_nested_headship:
  "\<exists>leads :: nat \<Rightarrow> nat \<Rightarrow> bool. leads 0 1 \<and> leads 1 2 \<and> \<not> leads 1 0"
  by (rule exI[of _ "\<lambda>a b. a + 1 = b"]) simp

lemma instruments_of_justice_and_communication_of_glory:
  assumes "\<And>p a. just p \<Longrightarrow> uses p a \<Longrightarrow> serves p a" "\<And>p. glorified p \<Longrightarrow> bodily_life p" "just p"
  shows "(\<forall>a. uses p a \<longrightarrow> serves p a) \<and> (glorified p \<longrightarrow> bodily_life p)" using assms by blast

datatype grade = Glory | Charity | Faith | LaterActual | NeverActual

fun joined_now :: "grade \<Rightarrow> bool" where
  "joined_now Glory = True" | "joined_now Charity = True" | "joined_now Faith = True"
  | "joined_now LaterActual = False" | "joined_now NeverActual = False"

fun eventually_actual :: "grade \<Rightarrow> bool" where
  "eventually_actual NeverActual = False" | "eventually_actual _ = True"

lemma present_potential_and_eventual_membership:
  "(\<forall>g. joined_now g \<longrightarrow> eventually_actual g) \<and>
   (\<not> joined_now LaterActual \<and> eventually_actual LaterActual) \<and>
   (\<not> joined_now NeverActual \<and> \<not> eventually_actual NeverActual)"
proof -
  have "\<And>g. joined_now g \<Longrightarrow> eventually_actual g" by (case_tac g) auto
  thus ?thesis by simp
qed

lemma earthly_possibility_can_expire_without_becoming_actual:
  "\<exists>possible joined. possible False \<and> \<not> possible True \<and>
    (\<forall>t. \<not> joined t) \<and> (\<forall>t. joined t \<longrightarrow> possible t)"
  by (rule exI[of _ "\<lambda>t. \<not> t"], rule exI[of _ "\<lambda>_. False"]) simp

lemma different_natures_can_share_one_end_and_head:
  assumes "\<And>b. human b \<or> angel b \<Longrightarrow> end_of b = fruition"
    "\<And>b. end_of b = fruition \<Longrightarrow> member b" "\<And>b. member b \<Longrightarrow> headed b"
  shows "(\<forall>b. human b \<longrightarrow> headed b) \<and> (\<forall>b. angel b \<longrightarrow> headed b)" using assms by blast

lemma one_habit_with_personal_and_communicative_effects:
  assumes "perfects g" "eminent g" "\<And>h. perfects h \<Longrightarrow> eminent h \<Longrightarrow> \<forall>m. gives h m"
  shows "\<exists>one. one = g \<and> perfects one \<and> (\<forall>m. gives one m)" using assms by blast

lemma delegated_office_and_interior_influence:
  "\<exists>governs gives_within. (\<forall>t. governs True t) \<and> governs False False \<and>
    \<not> governs False True \<and> gives_within True \<and> \<not> gives_within False"
  by (rule exI[of _ "\<lambda>p t. p \<or> \<not> t"], rule exI[of _ "\<lambda>p. p"]) simp

lemma imitation_without_an_individual_suggestion:
  "\<exists>imitates prompted (object_of_choice :: bool \<Rightarrow> bool).
    (\<forall>p. imitates p) \<and> prompted True \<and> \<not> prompted False \<and> object_of_choice True \<noteq> object_of_choice False"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>p. p"], rule exI[of _ "\<lambda>p. p"]) simp

lemma culmination_can_follow_those_it_exceeds:
  "\<exists>(date :: bool \<Rightarrow> nat) (degree :: bool \<Rightarrow> nat) induces.
    (\<forall>p. degree p \<le> degree True) \<and> degree False < degree True \<and>
    date False < date True \<and> \<not> induces True False \<and> (\<forall>p q. induces p q \<longrightarrow> date p \<le> date q)"
  apply (rule exI[of _ "\<lambda>p. if p then 1 else 0"])
  apply (rule exI[of _ "\<lambda>p. if p then 1 else 0"])
  apply (rule exI[of _ "\<lambda>p q. \<not> p \<and> q"])
  by (simp add: all_bool_eq)

end
