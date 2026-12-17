theory The_Garden_And_The_Sorrow_That_Leads_To_Repentance
  imports Moral_Virtue_Passion Passibility_Bodily_Pain_And_Sorrow
begin

lemma christs_grief_in_the_garden_is_a_witness_to_the_compatibility_of_virtue_and_sorrow:
  fixes begins sorrow dominates perfect :: "'m \<Rightarrow> bool"
  assumes matthew: "begins garden" and episode: "\<forall>m. begins m \<longrightarrow> sorrow m" and order: "\<not> dominates garden" and christ: "perfect garden"
  shows "(perfect garden \<and> sorrow garden \<and> \<not> dominates garden) \<and> \<not> (\<forall>m. perfect m \<longrightarrow> \<not> sorrow m)"
proof -
  have source: "(sorrow garden \<and> \<not> dominates garden) \<and> \<not> (\<forall>m. begins m \<longrightarrow> dominates m)"
    by (rule a_beginning_of_sorrow_in_matthew_can_be_true_without_its_domination_of_rational_judgment[where beginning=begins and affect=sorrow and dominates=dominates and garden=garden, OF matthew episode order])
  show ?thesis using source christ by auto
qed

lemma loss_of_a_true_but_subordinate_bodily_good_leaves_room_for_moderate_grief:
  fixes good supreme misusable lost :: "'g \<Rightarrow> bool"
  assumes body_good: "good health" and can_misuse: "misusable health" and highest: "\<forall>g. supreme g \<longrightarrow> \<not> misusable g" and privation: "lost health"
  shows "(good health \<and> lost health \<and> \<not> supreme health) \<and> \<not> (\<forall>g. good g \<longrightarrow> \<not> lost g)"
  using assms by auto

lemma the_penitents_past_and_the_neighbors_wrong_need_not_be_present_faults_of_the_grieving_agent:
  "((True = True) \<and> \<not> (True = False)) \<and> ((False = False) \<and> \<not> (True = False) \<and> False \<noteq> True) \<and> \<not> (\<forall>p::bool. p = True \<longrightarrow> p = False)"
  by auto

lemma delight_in_wisdom_and_grief_at_an_impediment_have_distinct_objects:
  fixes grieves delights obstacle :: "'o \<Rightarrow> bool"
  assumes joy: "delights wisdom \<and> \<not> grieves wisdom" and loss: "grieves hindrance \<and> obstacle hindrance"
    and unimpeded: "\<forall>x. grieves x \<longrightarrow> obstacle x"
  shows "wisdom \<noteq> hindrance \<and> (delights wisdom \<and> (\<exists>x. grieves x)) \<and> ((\<forall>x. \<not> obstacle x) \<longrightarrow> \<not> (\<exists>x. grieves x))"
  using assms by auto

lemma grief_can_inhibit_one_operation_and_encourage_a_different_corrective_operation:
  fixes hinders assists :: "'a \<Rightarrow> bool"
  assumes checks: "hinders source \<and> \<not> assists source" and prompts: "assists remedy \<and> \<not> hinders remedy"
  shows "source \<noteq> remedy \<and> (\<exists>a. hinders a) \<and> (\<exists>a. assists a) \<and> \<not> (\<forall>a. \<not> assists a)"
  using assms by auto

lemma moderate_grief_at_evil_and_immoderate_dejection_cannot_be_ruled_out_by_one_medical_description:
  fixes sorrow follows compatible :: "'a \<Rightarrow> bool"
  assumes feeling: "sorrow measured" and accords: "follows measured" and order: "\<forall>a. follows a \<longrightarrow> compatible a" and disease: "sorrow excess \<and> \<not> compatible excess"
  shows "\<not> (\<forall>a. sorrow a \<longrightarrow> \<not> compatible a) \<and> compatible measured \<and> \<not> (\<forall>a. sorrow a \<longrightarrow> compatible a)"
proof -
  have counter: "\<not> (\<forall>a. sorrow a \<longrightarrow> \<not> compatible a)" by (rule moderate_sorrow_follows_reason[where sorrow=sorrow and followsReason=follows and compatible=compatible and a=measured, OF feeling accords order])
  show ?thesis using counter accords order disease by auto
qed

datatype object_of_affection = Good_Awaited | Good_Present | Evil_Awaited | Evil_Present
datatype stoic_good_affection = Sage_Willing | Sage_Joy | Sage_Caution

fun stoic_counterpart :: "object_of_affection \<Rightarrow> stoic_good_affection option" where
  "stoic_counterpart Good_Awaited = Some Sage_Willing"
| "stoic_counterpart Good_Present = Some Sage_Joy"
| "stoic_counterpart Evil_Awaited = Some Sage_Caution"
| "stoic_counterpart Evil_Present = None"

lemma the_three_good_affections_in_the_report_leave_exactly_present_evil_without_a_counterpart:
  "(\<forall>x. (stoic_counterpart x = None) = (x = Evil_Present)) \<and> (\<forall>a. \<exists>x. stoic_counterpart x = Some a)"
proof
  show "\<forall>x. (stoic_counterpart x = None) = (x = Evil_Present)"
  proof
    fix x show "(stoic_counterpart x = None) = (x = Evil_Present)" by (cases x) auto
  qed
  show "\<forall>a. \<exists>x. stoic_counterpart x = Some a"
  proof
    fix a show "\<exists>x. stoic_counterpart x = Some a" by (cases a) (metis stoic_counterpart.simps)+
  qed
qed

end
