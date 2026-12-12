theory The_Seven_Sons_Of_Job_And_The_Virtues_That_Regulate_Their_Acts
  imports The_Brothers_At_Dinner_And_The_Gift_Of_Speaking
begin

datatype gregorian_danger = SelfExaltation | Straying | Confusion | Rashness | Inflation | Distortion | Despair
fun danger_of :: "gift_kind \<Rightarrow> gregorian_danger" where
  "danger_of WisdomGift = SelfExaltation"
| "danger_of UnderstandingGift = Straying"
| "danger_of CounselGift = Confusion"
| "danger_of FortitudeGift = Rashness"
| "danger_of KnowledgeGift = Inflation"
| "danger_of PietyGift = Distortion"
| "danger_of FearGift = Despair"

lemma charitys_excellence_leaves_the_order_of_other_virtues_open:
  shows "\<exists>(virtue :: nat \<Rightarrow> bool) gift charity ordinary. virtue charity \<and> virtue ordinary \<and> gift < charity \<and> ordinary < gift \<and> \<not> (\<forall>v. virtue v \<longrightarrow> gift < v)"
  by (rule exI[where x="\<lambda>v. v = 0 \<or> v = 2"], rule exI[where x=1], rule exI[where x=2], rule exI[where x=0], auto)

lemma preceding_as_a_disposition_and_preceding_as_an_end_can_run_in_opposite_directions:
  fixes stage dignity :: "'a \<Rightarrow> nat"
  assumes "stage preparatory < stage finalAct" "dignity preparatory < dignity finalAct"
  shows "preparatory \<noteq> finalAct \<and> \<not> (\<forall>a b. stage a < stage b \<longrightarrow> dignity b \<le> dignity a)"
  using assms by fastforce

lemma each_of_gregorys_seven_warnings_attaches_to_a_distinct_apparent_excellence:
  shows "danger_of g = danger_of h \<longleftrightarrow> g = h"
  by (cases g; cases h; simp)

lemma repair_of_a_defect_requires_an_extra_resource_only_if_the_ordinary_virtues_do_not_already_supply_it:
  fixes ordinary assisted :: "'d \<Rightarrow> bool"
  assumes "\<not> ordinary difficulty" "assisted difficulty" "\<And>d. ordinary d \<Longrightarrow> assisted d"
  shows "(\<forall>d. ordinary d \<longrightarrow> assisted d) \<and> \<not> (\<forall>d. assisted d \<longrightarrow> ordinary d) \<and> (\<exists>d. assisted d \<and> \<not> ordinary d)"
  using assms by blast

lemma union_with_the_mover_and_disposition_for_the_mover_put_gifts_between_two_kinds_of_virtue:
  fixes unites disposed rational :: "'h \<Rightarrow> bool" and greater :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes u: "unites faith" and d: "disposed gift" and r: "rational ordinary"
    and regulates: "\<forall>x y. unites x \<longrightarrow> disposed y \<longrightarrow> greater x y"
    and elevates: "\<forall>x y. disposed x \<longrightarrow> rational y \<longrightarrow> greater x y"
    and asym: "\<And>x y. greater x y \<Longrightarrow> \<not> greater y x"
  shows "(greater faith gift \<and> greater gift ordinary) \<and> faith \<noteq> ordinary"
proof -
  have both: "greater faith gift \<and> greater gift ordinary"
    by (rule gifts_are_intermediate_in_two_comparisons[OF u d r regulates elevates])
  show ?thesis using both asym by blast
qed

lemma the_three_sisters_condition_each_act_of_the_seven_brothers_in_gregorys_reading:
  fixes act :: "gift_kind \<Rightarrow> 'a" and faith hope love :: "'a \<Rightarrow> bool"
  assumes "complete \<Longrightarrow> \<forall>g. faith (act g) \<and> hope (act g) \<and> love (act g)" "\<not> love (act g)"
  shows "\<not> complete \<and> \<not> (\<forall>h. faith (act h) \<and> hope (act h) \<and> love (act h))"
  using assms by blast

lemma an_act_of_insight_can_go_astray_only_outside_the_condition_that_makes_it_an_exercise_of_the_gift:
  fixes insight loving misuse :: "'a \<Rightarrow> bool"
  assumes "\<And>x. loving x \<Longrightarrow> \<not> misuse x" "insight a" "misuse a"
  shows "(insight a \<and> \<not> loving a) \<and> \<not> (\<exists>x. (insight x \<and> loving x) \<and> misuse x) \<and> \<not> (\<forall>x. insight x \<longrightarrow> loving x)"
  using assms by blast

lemma prayer_for_mutual_assistance_is_intelligible_even_if_a_complete_gift_has_no_evil_exercise:
  fixes complete present exercise :: "'g \<Rightarrow> bool" and helps :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes support: "\<And>g h. complete g \<Longrightarrow> helps h g \<Longrightarrow> present h" and needed: "helps h g"
    and absent: "\<not> present h" and act: "exercise g"
  shows "(exercise g \<and> \<not> complete g) \<and> \<not> (\<forall>k. exercise k \<longrightarrow> complete k)"
proof -
  have req: "(complete g \<longrightarrow> present h) \<and> (\<not> present h \<longrightarrow> \<not> complete g) \<and> \<not> (complete g \<and> \<not> present h)"
    by (rule the_feast_interpreted_as_mutual_support_needs_a_condition_on_perfect_gifts[where complete=complete and present=present and serves=helps and h=h and g=g], fact support, fact needed)
  show ?thesis using req absent act by blast
qed

end
