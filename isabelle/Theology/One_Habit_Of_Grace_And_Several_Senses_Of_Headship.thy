theory One_Habit_Of_Grace_And_Several_Senses_Of_Headship
  imports The_Head_And_The_Different_Recipients_Of_Its_Influence
begin

lemma the_objection_from_adam_requires_the_same_mode_of_transmission_for_the_gift_as_for_the_inherited_fault:
  fixes act inherited :: "'f"
    and corresponding :: "'f \<Rightarrow> 'g"
  assumes "act \<noteq> inherited"
    "\<forall> x y. corresponding x = corresponding y \<longrightarrow> x = y"
  shows "corresponding act \<noteq> corresponding inherited"
  using assms by blast

lemma transmission_through_a_corrupted_nature_and_communication_by_personal_action_have_different_intermediaries:
  fixes adamFault christGift :: "'a"
    and transmitted mediatedByNature personalAction :: "'a \<Rightarrow> bool"
  assumes "transmitted adamFault \<and> mediatedByNature adamFault"
    "personalAction christGift"
    "\<forall> a. personalAction a \<longrightarrow> transmitted a"
    "\<not> mediatedByNature christGift"
  shows "(transmitted adamFault \<and> mediatedByNature adamFault) \<and> transmitted christGift \<and> \<not> (\<forall> a. transmitted a \<longrightarrow> mediatedByNature a)"
  using assms by blast

lemma distinguishing_two_acts_entails_two_habits_only_when_distinct_acts_require_distinct_habits:
  fixes sanctifiesSelf sanctifiesOther :: "'a"
    and habitOf :: "'a \<Rightarrow> 'h"
  assumes "sanctifiesSelf \<noteq> sanctifiesOther"
    "\<forall> a b. a \<noteq> b \<longrightarrow> habitOf a \<noteq> habitOf b"
  shows "habitOf sanctifiesSelf \<noteq> habitOf sanctifiesOther"
  using assms by blast

lemma the_same_habit_can_ground_the_perfection_of_its_bearer_and_through_that_perfection_a_communication_to_another:
  fixes grace :: "'g"
    and member :: "'p"
    and perfects eminent :: "'g \<Rightarrow> bool"
    and gives :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "perfects grace"
    "eminent grace"
    "\<forall> g. perfects g \<longrightarrow> eminent g \<longrightarrow> (\<forall> p. gives g p)"
  shows "\<exists> g. g = grace \<and> perfects g \<and> gives g member"
proof -
  have h: "\<exists>one. one = grace \<and> perfects one \<and> (\<forall>p. gives one p)"
    by (rule one_habit_with_personal_and_communicative_effects[where g=grace and eminent=eminent]) (use assms in blast)+
  from h show ?thesis by blast
qed

lemma three_descriptions_need_pairwise_distinct_referents_for_the_number_of_descriptions_to_settle_the_number_of_gifts:
  fixes union personal :: "'g"
  assumes "personal \<noteq> union"
  shows "\<exists> head. personal \<noteq> union \<and> head = personal"
  using assms by blast

lemma the_grace_of_the_head_is_identified_with_the_personal_fullness_from_which_john_says_others_receive:
  fixes grace :: "'g"
    and member :: "'p"
    and perfects :: "'g \<Rightarrow> bool"
    and receivedFrom groundsHeadship :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "perfects grace"
    "receivedFrom member grace"
    "\<forall> p g. receivedFrom p g \<longrightarrow> groundsHeadship p g"
  shows "\<exists> g. perfects g \<and> groundsHeadship member g"
  using assms by blast

lemma sauls_title_as_head_in_israel_transfers_to_unqualified_ecclesial_headship_only_with_a_rule_about_the_office:
  fixes israel church :: "'c"
    and governs isEcclesialHead :: "'c \<Rightarrow> bool"
  assumes "governs israel"
    "israel = church"
    "\<forall> c. governs c \<longrightarrow> isEcclesialHead c"
  shows "isEcclesialHead church"
  using assms by blast

lemma the_edifying_word_of_ephesians_counts_as_causal_headship_only_with_an_unqualified_transfer_from_giving_grace:
  fixes speaker :: "'p"
    and edifies givesGrace sourceWithin :: "'p \<Rightarrow> bool"
  assumes "edifies speaker"
    "\<forall> p. edifies p \<longrightarrow> givesGrace p"
    "\<forall> p. givesGrace p \<longrightarrow> sourceWithin p"
  shows "sourceWithin speaker"
  using assms by blast

lemma shared_names_of_shepherd_and_foundation_transfer_to_head_only_if_the_same_rule_governs_all_three_titles:
  fixes shepherd foundation head :: "'t"
    and shared :: "'t \<Rightarrow> bool"
  assumes "shared shepherd"
    "shared foundation"
    "shared shepherd \<longrightarrow> shared foundation \<longrightarrow> shared head"
  shows "shared head"
  using assms by blast

lemma a_member_can_share_pastoral_office_while_the_name_of_the_sole_door_belongs_to_christ:
  fixes christ minister :: "'p"
    and pastor door :: "'p \<Rightarrow> bool"
  assumes "pastor christ \<and> door christ"
    "pastor minister"
    "\<forall> p. door p \<longrightarrow> p = christ"
    "minister \<noteq> christ"
  shows "(pastor christ \<and> door christ) \<and> (pastor minister \<and> \<not> door minister) \<and> \<not> (\<forall> p. pastor p \<longrightarrow> door p)"
  using assms by blast

lemma the_head_from_whom_the_whole_body_grows_is_unique_if_the_interior_source_of_growth_is_unique:
  fixes christ :: "'p"
    and nourishesWhole headInwardly :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. headInwardly p \<longrightarrow> nourishesWhole p"
    "\<forall> p. nourishesWhole p \<longrightarrow> p = christ"
    "headInwardly christ"
  shows "headInwardly christ \<and> (\<forall> p. headInwardly p \<longrightarrow> p = christ)"
  using assms by blast

lemma the_objection_against_calling_the_devil_head_requires_headship_to_cause_the_evil_of_the_will_inwardly:
  fixes directs inducesInwardly head :: "bool"
  assumes "\<not> inducesInwardly"
    "head \<longrightarrow> directs"
    "directs \<longrightarrow> inducesInwardly"
  shows "\<not> head"
  using assms by blast

lemma external_suggestion_and_the_interiors_own_consent_can_enter_one_fault_without_identifying_their_causes:
  fixes act :: "'a"
    and suggested consents inwardlyCaused :: "'a \<Rightarrow> bool"
  assumes "suggested act"
    "consents act"
    "\<forall> a. consents a \<longrightarrow> \<not> inwardlyCaused a"
  shows "(suggested act \<and> \<not> inwardlyCaused act) \<and> \<not> (\<forall> a. suggested a \<longrightarrow> inwardlyCaused a)"
  using assms by blast

lemma a_single_unsuggested_fault_refutes_the_thesis_that_every_sin_requires_a_particular_external_suggestion:
  fixes fault :: "'a"
    and isWrong suggested :: "'a \<Rightarrow> bool"
  assumes "isWrong fault"
    "\<not> suggested fault"
  shows "\<not> (\<forall> a. isWrong a \<longrightarrow> suggested a)"
  using assms by blast

lemma opposed_particular_aims_destroy_unity_only_if_the_body_requires_a_single_particular_converted_good:
  fixes first second :: "'a"
    and aimsAt :: "'a \<Rightarrow> 'g"
    and united :: "bool"
  assumes "aimsAt first \<noteq> aimsAt second"
    "united \<longrightarrow> aimsAt first = aimsAt second"
  shows "\<not> united"
  using assms by blast

lemma the_gloss_on_jobs_wicked_person_transfers_a_statement_from_individual_members_to_the_head:
  fixes person head devil :: "'p"
    and saidOf referredTo :: "'p \<Rightarrow> bool"
  assumes "saidOf person"
    "saidOf person \<longrightarrow> referredTo head"
    "head = devil"
  shows "saidOf person \<and> referredTo devil"
  using assms by blast

lemma two_distinct_heads_in_one_respect_are_excluded_by_the_uniqueness_premise:
  fixes devil antichrist :: "'p"
    and head :: "'p \<Rightarrow> bool"
  assumes "head devil"
    "\<forall> p q. head p \<longrightarrow> head q \<longrightarrow> p = q"
    "devil \<noteq> antichrist"
  shows "\<not> head antichrist"
  using assms by blast

lemma membership_in_one_body_excludes_every_kind_of_headship_only_under_an_unrestricted_incompatibility:
  fixes antichrist :: "'p"
    and member head :: "'p \<Rightarrow> bool"
  assumes "member antichrist"
    "\<forall> p. head p \<longrightarrow> \<not> member p"
  shows "\<not> head antichrist"
  using assms by blast

lemma the_corresponding_head_can_stand_under_one_head_and_over_others_without_becoming_a_rival_first_principle:
  fixes higher lower follower :: "'p"
    and headOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "headOf higher lower"
    "headOf lower follower"
  shows "(\<exists> x y z. headOf x y \<and> headOf y z) \<and> \<not> (\<forall> x y z. headOf x y \<longrightarrow> \<not> headOf y z)"
  using assms by blast

lemma a_later_persons_lack_of_influence_on_earlier_sinners_excludes_universal_causal_headship:
  fixes earlier antichrist :: "'p"
    and wicked :: "'p \<Rightarrow> bool"
    and influenced :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "wicked earlier"
    "\<not> influenced antichrist earlier"
  shows "\<not> (\<forall> p. wicked p \<longrightarrow> influenced antichrist p)"
  using assms by blast

lemma the_job_gloss_moves_from_the_wicked_body_to_the_figure_of_its_head_without_identifying_each_member_with_the_head:
  fixes member antichrist :: "'p"
    and earlierLines laterLines :: "'p \<Rightarrow> bool"
  assumes "earlierLines member"
    "laterLines antichrist"
    "\<not> laterLines member"
  shows "(earlierLines member \<and> laterLines antichrist) \<and> member \<noteq> antichrist"
  using assms by blast

lemma calling_antichrist_the_fulfillment_of_an_evil_pattern_does_not_give_the_devil_a_personal_union_with_him:
  fixes devil antichrist :: "'p"
    and imprint indwells personallyAssumes :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and divine :: "'p \<Rightarrow> bool"
  assumes "imprint devil antichrist"
    "\<not> divine devil"
    "\<forall> p q. indwells p q \<longrightarrow> divine p"
    "\<not> personallyAssumes devil antichrist"
  shows "imprint devil antichrist \<and> \<not> indwells devil antichrist \<and> \<not> personallyAssumes devil antichrist"
  using assms by blast

end
