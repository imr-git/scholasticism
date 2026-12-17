theory Aquinas_Prologues
  imports Moral_Sin_Species
begin

lemma instruction_for_beginners_requires_an_order_they_can_follow:
  fixes stage :: "'t \<Rightarrow> nat"
  assumes "novice reader" "\<And>r. novice r \<Longrightarrow> instructed r" "needs reader p q"
    "\<And>r a b. instructed r \<Longrightarrow> needs r a b \<Longrightarrow> stage a < stage b"
  shows "instructed reader \<and> stage p < stage q \<and> \<not> stage q \<le> stage p" using assms by force

lemma covering_the_same_material_does_not_ensure_teaching_order:
  "\<exists>(source_order :: bool \<Rightarrow> nat) (lesson :: bool \<Rightarrow> nat).
    (\<forall>n. (\<exists>t. source_order t = n) = (\<exists>t. lesson t = n)) \<and>
    source_order True < source_order False \<and> lesson False < lesson True"
  by (rule exI[of _ "\<lambda>t. if t then 0 else 1"], rule exI[of _ "\<lambda>t. if t then 1 else 0"])
     (auto simp: ex_bool_eq)

lemma the_divine_image_introduces_the_human_agent_as_a_principle:
  assumes "divine_image human" "\<And>p. divine_image p \<Longrightarrow> understands p \<and> free p" "\<exists>a. elects human a"
    "\<And>p a. understands p \<Longrightarrow> free p \<Longrightarrow> elects p a \<Longrightarrow> governs p a"
  shows "free human \<and> (\<exists>a. elects human a \<and> governs human a)" using assms by blast

lemma one_general_description_can_leave_a_particular_judgment_open:
  "\<exists>(common :: bool \<Rightarrow> unit) (fits :: bool \<Rightarrow> bool).
    common True = common False \<and> fits True \<and> \<not> fits False"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ id]) simp

lemma a_precept_can_use_the_account_of_its_opposed_vice_and_virtue:
  fixes stage :: "'t \<Rightarrow> nat"
  assumes "stage virtue < stage vice" "stage vice < stage precept"
  shows "stage virtue < stage precept \<and> \<not> stage precept < stage virtue" using assms by auto

lemma common_matter_groups_exposition_while_objects_distinguish_vices:
  assumes specific: "\<forall>x y. species x = species y \<longrightarrow> obj x = obj y"
    and different: "obj a \<noteq> obj b" and one: "topic a = topic b"
  shows "species a \<noteq> species b \<and> topic a = topic b"
proof -
  have "species a \<noteq> species b" by (rule the_chosen_object_distinguishes_sins_in_species[OF different specific])
  with one show ?thesis by blast
qed

lemma the_end_of_making_distinguishes_art_from_prudence:
  assumes "end_of art = product" "end_of prudence = act" "product \<noteq> act"
  shows "art \<noteq> prudence" using assms by auto

lemma a_full_account_of_the_way_to_life_includes_the_saviour_and_his_benefits:
  assumes "covers life" "mediates christ life" "mediates sacraments life"
    "\<And>means e. covers e \<Longrightarrow> mediates means e \<Longrightarrow> covers means"
  shows "covers christ \<and> covers sacraments \<and> covers life" using assms by blast

lemma denying_a_creaturely_mode_can_narrow_a_description:
  assumes "possible_before mode" "\<not> possible_after mode" "\<And>m. possible_after m \<Longrightarrow> possible_before m"
  shows "(\<forall>m. possible_after m \<longrightarrow> possible_before m) \<and> \<not> (\<forall>m. possible_before m \<longrightarrow> possible_after m)"
  using assms by blast


lemma the_suitability_of_a_means_depends_on_its_end:
  "\<exists>leads_to :: unit \<Rightarrow> bool \<Rightarrow> bool. leads_to () True \<and> \<not> leads_to () False"
  by (rule exI[of _ "\<lambda>_ e. e"]) simp

datatype principal_virtue = Faith | Hope | Charity | Prudence | Justice | Fortitude | Temperance

fun is_theological :: "principal_virtue \<Rightarrow> bool" where
  "is_theological Faith = True" | "is_theological Hope = True" | "is_theological Charity = True"
| "is_theological _ = False"

fun is_cardinal :: "principal_virtue \<Rightarrow> bool" where
  "is_cardinal Prudence = True" | "is_cardinal Justice = True" | "is_cardinal Fortitude = True"
| "is_cardinal Temperance = True" | "is_cardinal _ = False"

lemma the_seven_principal_virtues_supply_two_exhaustive_classes:
  assumes reduction: "\<And>t. moral t \<Longrightarrow> \<exists>v. pertains t v"
  shows "(\<forall>v. (is_theological v = (\<not> is_cardinal v)) \<and> (is_cardinal v = (\<not> is_theological v))) \<and>
    (\<forall>t. moral t \<longrightarrow> (\<exists>v. pertains t v \<and> (is_theological v \<or> is_cardinal v)))"
proof -
  have partition: "\<And>v. (is_theological v = (\<not> is_cardinal v)) \<and> (is_cardinal v = (\<not> is_theological v))"
    by (case_tac v) simp_all
  with reduction show ?thesis by blast
qed

end
