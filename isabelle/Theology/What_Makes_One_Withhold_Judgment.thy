theory What_Makes_One_Withhold_Judgment
  imports Moral_Fear Moral_Delight_Causes What_The_Four_Kinds_Of_Sorrow_Distinguish
begin

datatype feared_ground = OnerousWork | DisgraceInProposedAct | ReproachForPastAct | GreatEvent | UnfamiliarAppearance | UnforeseenMisfortune
datatype fear_kind = Segnities | Erubescentia | Verecundia | Admiratio | Stupor | Agonia

fun kind_of_fear :: "feared_ground \<Rightarrow> fear_kind" where
  "kind_of_fear OnerousWork = Segnities" | "kind_of_fear DisgraceInProposedAct = Erubescentia"
| "kind_of_fear ReproachForPastAct = Verecundia" | "kind_of_fear GreatEvent = Admiratio"
| "kind_of_fear UnfamiliarAppearance = Stupor" | "kind_of_fear UnforeseenMisfortune = Agonia"

fun ground_of_fear :: "fear_kind \<Rightarrow> feared_ground" where
  "ground_of_fear Segnities = OnerousWork" | "ground_of_fear Erubescentia = DisgraceInProposedAct"
| "ground_of_fear Verecundia = ReproachForPastAct" | "ground_of_fear Admiratio = GreatEvent"
| "ground_of_fear Stupor = UnfamiliarAppearance" | "ground_of_fear Agonia = UnforeseenMisfortune"

lemma each_of_the_six_names_recovers_its_distinct_ground_of_fear:
  shows "(\<forall>g. ground_of_fear (kind_of_fear g) = g) \<and> (\<forall>k. kind_of_fear (ground_of_fear k) = k) \<and> inj kind_of_fear"
proof -
  have recover_ground: "\<And>g. ground_of_fear (kind_of_fear g) = g" by (case_tac g; simp)
  have recover_kind: "\<And>k. kind_of_fear (ground_of_fear k) = k" by (case_tac k; simp)
  show ?thesis unfolding inj_def using recover_ground recover_kind by metis
qed

lemma holding_the_sorrow_profile_fixed_can_leave_the_ground_of_fear_undetermined:
  fixes p :: "bool \<times> bool"
  shows "sorrow_profile (classify_sorrow p) = p \<and>
    (\<exists>a b :: (bool \<times> bool) \<times> feared_ground. fst a = p \<and> fst b = p \<and> kind_of_fear (snd a) \<noteq> kind_of_fear (snd b))"
proof -
  have old: "sorrow_profile (classify_sorrow p) = p" using the_four_names_exhaust_the_object_and_effect_profiles_without_duplicating_one by blast
  have witness: "kind_of_fear (snd (p, GreatEvent)) \<noteq> kind_of_fear (snd (p, UnfamiliarAppearance))" by simp
  show ?thesis using old witness by (metis fst_conv)
qed

lemma control_of_the_act_can_coexist_with_lack_of_control_of_what_is_feared_about_it:
  fixes chosen :: "'a \<Rightarrow> bool" and attends controls :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "chosen act" "attends act strain \<and> attends act blame" "\<not> controls act strain \<and> \<not> controls act blame"
  shows "chosen act \<and> (\<exists>e. attends act e \<and> \<not> controls act e) \<and> \<not> (\<forall>a. chosen a \<longrightarrow> (\<forall>e. attends a e \<longrightarrow> controls a e))"
  using assms by blast

lemma future_reproach_can_be_anticipated_both_before_one_deed_and_after_another:
  fixes before after blush shame awaitsReproach :: "'a \<Rightarrow> bool" and proposed past :: "'a"
  assumes n: "before proposed" and d: "after past" and pre: "\<forall>x. before x \<longrightarrow> blush x" and memory: "\<forall>x. after x \<longrightarrow> shame x"
    and timing: "\<forall>x. after x \<longrightarrow> \<not> before x" and prospect: "\<And>x. shame x \<Longrightarrow> awaitsReproach x"
  shows "(blush proposed \<and> before proposed) \<and> (shame past \<and> after past \<and> awaitsReproach past) \<and> proposed \<noteq> past"
  using shame_at_what_is_done_and_fear_of_disgrace[OF n d pre memory timing] n d prospect by blast

lemma the_two_accounts_of_wonder_in_the_fourth_reply_can_differ_on_a_great_good:
  fixes great evil difficultToJudge :: "'o \<Rightarrow> bool"
  assumes "great good" "\<not> evil good" "difficultToJudge good"
  shows "(\<not> (great good \<and> evil good) \<and> (great good \<and> difficultToJudge good)) \<and>
    \<not> (\<forall>x. great x \<and> difficultToJudge x \<longrightarrow> great x \<and> evil x)"
  using assms by blast

lemma sharing_a_present_suspension_of_judgment_does_not_determine_whether_inquiry_will_follow:
  fixes judges inquires :: "'p \<Rightarrow> bool"
  assumes "\<not> judges wondering \<and> \<not> judges stunned" "inquires wondering" "\<not> inquires stunned"
  shows "(\<not> judges wondering \<and> inquires wondering) \<and> (\<not> judges stunned \<and> \<not> inquires stunned) \<and> \<not> (\<forall>p. \<not> judges p \<longrightarrow> \<not> inquires p)"
  using assms by blast

lemma a_hopeful_inquirer_can_enjoy_discovery_in_prospect_and_fear_an_error_of_judgment:
  fixes sees knows inquires hopes enjoys fearsError :: "'p \<Rightarrow> bool"
  assumes effect: "sees p" and cause: "\<not> knows p" and wonder: "\<forall>x. sees x \<longrightarrow> \<not> knows x \<longrightarrow> inquires x"
    and expectation: "hopes p" and delight: "\<forall>x. inquires x \<longrightarrow> hopes x \<longrightarrow> enjoys x" and risk: "fearsError p"
  shows "(inquires p \<and> enjoys p \<and> fearsError p) \<and> \<not> (\<forall>x. enjoys x \<longrightarrow> \<not> fearsError x)"
  using wonder_pleases_through_hope_of_understanding[OF effect cause wonder expectation delight] risk wonder effect cause by blast

end
