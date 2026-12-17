theory Knowing_That_God_Is
  imports Aquinas_Existence Sacred_Doctrine
begin

lemma recognizing_the_approaching_person_can_leave_peters_identity_unknown:
  "\<exists>(referent :: bool \<Rightarrow> unit) (recognizes :: bool \<Rightarrow> bool).
     referent True = referent False \<and> recognizes True \<and> \<not> recognizes False"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ "\<lambda>d. d"]) simp

lemma grasping_a_description_does_not_itself_supply_an_instance:
  "\<exists>(grasped :: bool \<Rightarrow> bool) (instantiated :: bool \<Rightarrow> bool).
    (\<forall>d. grasped d) \<and> (\<exists>d. grasped d \<and> \<not> instantiated d) \<and> (\<exists>d. instantiated d)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>d. d"]) auto

lemma the_denial_of_all_truth_leaves_a_further_question_about_first_truth:
  assumes "(\<not> (\<exists>p. true_of p)) \<Longrightarrow> true_of refusal"
  shows "(\<exists>p. true_of p) \<and> \<not> (true_of refusal \<and> \<not> (\<exists>p. true_of p))" using assms by blast

lemma the_psalmists_example_rules_out_universal_evidence_to_hearers:
  assumes "denies fool p" "\<And>h x. evident h x \<Longrightarrow> \<not> denies h x"
  shows "\<not> (\<forall>h. evident h p)" using assms by blast

lemma demonstration_and_faith_can_give_two_learners_access_to_one_preamble:
  assumes "demonstrates scholar p" "\<And>h x. demonstrates h x \<Longrightarrow> knows_by_proof h x"
    "\<not> knows_by_proof learner p" "receives learner p"
  shows "(\<exists>h. knows_by_proof h p) \<and> (\<exists>h. receives h p \<and> \<not> knows_by_proof h p) \<and> scholar \<noteq> learner"
  using assms by metis

lemma understanding_a_divine_attribute_through_effects_requires_an_existential_judgment:
  assumes "\<exists>e a. made e \<and> understood e a" "\<And>e a. understood e a \<Longrightarrow> learns_existence e"
  shows "\<exists>e. made e \<and> learns_existence e" using assms by blast

lemma a_disproportionate_effect_can_identify_an_existing_cause_without_comprehension:
  assumes observed: "exists_now effect" and depends: "exists_now effect \<Longrightarrow> \<exists>c. causes c effect"
    and priority: "\<And>c. causes c effect \<Longrightarrow> exists_now c" and meaning: "\<And>c. causes c effect \<Longrightarrow> proper c"
    and disproportion: "\<And>c. proper c \<Longrightarrow> \<not> comprehended c"
  shows "\<exists>c. exists_now c \<and> proper c \<and> \<not> comprehended c"
  using proper_cause_from_effect[where exists_now=exists_now and effect=effect and causes=causes and proper=proper, OF observed depends priority meaning] disproportion by blast

lemma the_speakers_self_attribution_in_exodus_supplies_a_revealed_premise:
  assumes "speaker = god" "claims_to_be speaker" "\<And>s. s = god \<Longrightarrow> claims_to_be s \<Longrightarrow> exists_in_reality s"
  shows "\<exists>s. s = god \<and> exists_in_reality s" using assms by blast

lemma permission_of_an_evil_can_satisfy_the_condition_of_good_providence:
  assumes "\<exists>e. evil e \<and> permitted e" "\<And>e. permitted e \<Longrightarrow> evil e \<Longrightarrow> \<exists>g. good g \<and> can_draw e g"
  shows "(\<exists>e g. evil e \<and> permitted e \<and> good g \<and> can_draw e g) \<and>
    \<not> (\<exists>e. evil e \<and> permitted e \<and> \<not> (\<exists>g. good g \<and> can_draw e g))" using assms by blast

lemma a_natural_or_voluntary_cause_can_itself_depend_on_a_first_principle:
  assumes "explains nature event" "explains choice act" "depends nature first" "depends choice first"
    "\<And>x y. depends x y \<Longrightarrow> x \<noteq> y"
  shows "(\<exists>a. explains a event \<and> depends a first \<and> a \<noteq> first) \<and>
    (\<exists>a. explains a act \<and> depends a first \<and> a \<noteq> first)" using assms by blast

lemma individual_lapses_leave_open_the_absence_of_a_common_empty_time:
  "\<exists>exists_at :: bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>x. \<exists>t. \<not> exists_at x t) \<and> (\<forall>t. \<exists>x. exists_at x t)"
  by (rule exI[of _ "(=)"]) (auto simp: all_bool_eq ex_bool_eq)

lemma degrees_alone_do_not_supply_a_maximum:
  "(\<exists>a b :: nat. a < b) \<and> \<not> (\<exists>m :: nat. \<forall>x. x \<le> m)"
proof
  show "\<exists>a b :: nat. a < b" using lessI by blast
  show "\<not> (\<exists>m :: nat. \<forall>x. x \<le> m)" by (meson not_less_eq_eq le_refl)
qed

lemma a_director_for_each_process_does_not_entail_one_director_of_all:
  "\<exists>directs :: bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>p. \<exists>d. directs d p) \<and> \<not> (\<exists>d. \<forall>p. directs d p)"
  by (rule exI[of _ "(=)"]) (auto simp: all_bool_eq ex_bool_eq)

lemma evident_truth_in_general_need_not_make_first_truth_evident:
  "\<exists>(carries_truth :: bool \<Rightarrow> bool) (evident :: bool \<Rightarrow> bool).
    (\<exists>p. carries_truth p \<and> evident p) \<and> carries_truth True \<and> \<not> evident True"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>p. \<not> p"]) auto

lemma observed_evil_excludes_infinite_good_given_the_objectors_opposition:
  assumes "\<exists>e. evil e" "infinite_good \<Longrightarrow> \<forall>e. \<not> evil e"
  shows "\<not> infinite_good" using assms by blast

lemma identifying_the_first_principles_of_two_causal_series_requires_unity:
  assumes natural: "higher nature event" and voluntary: "higher choice act" and wf: "wfP higher"
    and unique: "\<And>a b. \<not> (\<exists>p. higher p a) \<Longrightarrow> \<not> (\<exists>p. higher p b) \<Longrightarrow> a = b"
  shows "\<exists>f. in_series higher f event \<and> in_series higher f act \<and> \<not> (\<exists>p. higher p f)"
proof -
  have n: "\<exists>m. higher m event" using natural by blast
  have v: "\<exists>m. higher m act" using voluntary by blast
  from first_way[where moves=higher and changed=event, OF n wf]
    obtain a where na: "in_series higher a event" and fa: "\<not> (\<exists>p. higher p a)" by blast
  from first_way[where moves=higher and changed=act, OF v wf]
    obtain b where vb: "in_series higher b act" and fb: "\<not> (\<exists>p. higher p b)" by blast
  from unique[OF fa fb] na vb fa show ?thesis by metis
qed

lemma treating_god_as_subject_includes_the_course_and_its_way:
  assumes scope: "\<And>t. studied t \<Longrightarrow> t = god \<or> related t" and self: "aspect god god"
    and reference: "\<And>t. related t \<Longrightarrow> aspect t god"
    and criterion: "\<And>a. (\<forall>t. studied t \<longrightarrow> aspect t a) \<Longrightarrow> subject a"
    and course: "related course" and way: "related christ" and plan: "\<And>t. related t \<Longrightarrow> studied t"
  shows "subject god \<and> studied course \<and> studied christ"
proof -
  have "subject god" by (rule god_is_subject[where studied=studied and related_to_god=related and under_aspect=aspect])
    (use scope self reference criterion in auto)
  then show ?thesis using plan course way by blast
qed

end
