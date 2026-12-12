theory Contemplation_And_Its_Limits
  imports Apprehension_And_Fruition Attainment_Of_The_End
begin

lemma productive_likeness_leaves_the_unproduced_principal_object_outside_its_scope:
  fixes god artifact :: "'g" and productive knows made :: "'g \<Rightarrow> bool"
  assumes "productive artifact" "\<And>x. productive x \<Longrightarrow> made x" "knows god" "\<not> made god"
  shows "made artifact \<and> knows god \<and> \<not> productive god \<and> artifact \<noteq> god" using assms by metis

lemma directing_to_a_good_and_possessing_truth_in_act_have_different_conditions:
  fixes counsel vision :: "'s" and directs possesses perfected :: "'s \<Rightarrow> bool"
  assumes "directs counsel" "\<not> possesses counsel" "possesses vision" "\<And>s. possesses s \<Longrightarrow> perfected s"
  shows "perfected vision \<and> \<not> (\<forall>s. directs s \<longrightarrow> possesses s) \<and> vision \<noteq> counsel" using assms by metis

lemma attention_to_ones_own_acts_does_not_identify_the_self_with_the_extrinsic_end:
  fixes self god act vision :: "'g" and regulates contemplates :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "regulates act self" "contemplates vision god" "god \<noteq> self"
  shows "(\<exists>x. regulates x self) \<and> (\<exists>x g. contemplates x g \<and> g \<noteq> self)" using assms by blast

lemma the_further_end_of_the_directed_action_excludes_practical_direction_as_final:
  fixes ultimate :: "'a" and practical contemplative :: "'a \<Rightarrow> bool" and serves :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes division: "practical ultimate \<or> contemplative ultimate"
    and action: "\<And>a. practical a \<Longrightarrow> \<exists>b c. serves a b \<and> serves b c" and completion: "final_good serves ultimate"
  shows "contemplative ultimate"
proof -
  have bridge: "\<forall>a. practical a \<longrightarrow> (\<exists>b. serves a b)" using action by blast
  show ?thesis by (rule contemplation_and_finality[where practical=practical and contemplative=contemplative and
    subordinate=serves and act=ultimate, OF division bridge completion])
qed

lemma the_best_operation_of_the_best_faculty_is_specified_by_the_divine_object:
  fixes a :: "'a" and intellect :: "'p" and god :: "'g" and faculty :: "'a \<Rightarrow> 'p" and obj :: "'a \<Rightarrow> 'g"
    and best :: "'a \<Rightarrow> bool" and contemplates :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "best a" "\<And>x. best x \<Longrightarrow> faculty x = intellect \<and> obj x = god"
    "\<And>x. faculty x = intellect \<Longrightarrow> obj x = god \<Longrightarrow> contemplates x god"
  shows "faculty a = intellect \<and> contemplates a god" using assms by blast

lemma a_secondary_practical_share_can_coexist_with_the_primacy_of_contemplation:
  fixes view action :: "'a" and shared_above shared_below human_share :: "'a \<Rightarrow> bool" and higher :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "shared_above view" "shared_below action" "\<And>a b. shared_above a \<Longrightarrow> shared_below b \<Longrightarrow> higher a b" "human_share action"
  shows "higher view action \<and> human_share action" using assms by blast

lemma the_three_speculative_habits_can_exhaust_an_order_without_exhausting_perfection:
  fixes science wisdom understanding beyond :: "'g" and present :: "'g \<Rightarrow> bool"
  assumes "\<And>x. present x \<Longrightarrow> x = science \<or> x = wisdom \<or> x = understanding"
    "beyond \<noteq> science \<and> beyond \<noteq> wisdom \<and> beyond \<noteq> understanding"
  shows "\<not> present beyond" using assms by blast

lemma intrinsic_desire_for_science_is_compatible_with_partial_participation:
  fixes science ultimate further :: "'g" and for_itself desired :: "'g \<Rightarrow> bool" and within_good :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes intrinsic: "for_itself science" and part: "within_good science ultimate" and wanted: "desired further"
    and scope: "\<And>x. desired x \<Longrightarrow> within_good x ultimate" and gap: "\<not> within_good further science"
  shows "for_itself science \<and> within_good science ultimate \<and> science \<noteq> ultimate"
  by (rule a_science_can_be_sought_for_itself_and_belong_to_a_more_complete_good[where science=science and
    ultimate=ultimate and further=further and for_itself=for_itself and desired=desired and within_good=within_good, OF intrinsic part wanted scope gap])

lemma actualization_with_respect_to_one_truth_leaves_open_another_truth:
  fixes learned further :: "'g" and known required :: "'g \<Rightarrow> bool"
  assumes "known learned" "required further" "\<not> known further"
  shows "(\<exists>g. known g) \<and> \<not> (\<forall>g. required g \<longrightarrow> known g) \<and> learned \<noteq> further" using assms by metis

lemma jeremiahs_prohibition_excludes_acquired_wisdom_under_the_rule_for_final_glory:
  fixes wisdom :: "'g" and ultimate may_glory :: "'g \<Rightarrow> bool"
  assumes "\<And>x. ultimate x \<Longrightarrow> may_glory x" "\<not> may_glory wisdom"
  shows "\<not> ultimate wisdom" using assms by blast

lemma a_sensible_form_can_instruct_without_disclosing_a_separate_essence:
  fixes stone separate :: "'g" and by_science through_principles from_sense participates :: "'g \<Rightarrow> bool"
  assumes known: "by_science stone" and light: "\<And>g. from_sense g \<Longrightarrow> participates g"
    and inference: "\<forall>g. by_science g \<longrightarrow> through_principles g" and origin: "\<forall>g. through_principles g \<longrightarrow> from_sense g"
    and beyond: "\<not> from_sense separate"
  shows "participates stone \<and> \<not> by_science separate \<and> stone \<noteq> separate"
proof -
  have limited: "\<not> by_science separate" by (rule scope_of_speculative_science[where byScience=by_science and
    throughPrinciples=through_principles and fromSense=from_sense and separateEssence=separate, OF inference origin beyond])
  show ?thesis using limited known light inference origin by metis
qed

lemma a_particular_prudent_like_instinct_does_not_supply_the_rational_account_of_actions:
  fixes animal :: "'p" and instinct reason prudent :: "'p \<Rightarrow> bool"
  assumes "instinct animal" "\<not> reason animal" "\<And>x. prudent x \<Longrightarrow> reason x"
  shows "instinct animal \<and> \<not> prudent animal \<and> \<not> (\<forall>x. instinct x \<longrightarrow> prudent x)" using assms by blast

lemma likeness_by_union_can_outrank_likeness_by_causal_proportion:
  fixes production contemplation :: "'a" and divine :: "'g" and proportion :: "'a \<Rightarrow> bool"
    and united :: "'a \<Rightarrow> 'g \<Rightarrow> bool" and closer :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "proportion production" "united contemplation divine" "\<And>x y. united x divine \<Longrightarrow> proportion y \<Longrightarrow> closer x y" "\<And>x. \<not> closer x x"
  shows "closer contemplation production \<and> contemplation \<noteq> production" using assms by metis

lemma a_borrowed_intelligible_perfection_points_to_a_higher_source:
  fixes stone :: "'g" and lower instructs higher :: "'g \<Rightarrow> bool" and participates :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "lower stone" "instructs stone" "\<And>x. lower x \<Longrightarrow> instructs x \<Longrightarrow> \<exists>y. participates x y \<and> higher y" "\<And>x. lower x \<Longrightarrow> \<not> higher x"
  shows "\<exists>source. participates stone source \<and> higher source \<and> stone \<noteq> source" using assms by metis

end
