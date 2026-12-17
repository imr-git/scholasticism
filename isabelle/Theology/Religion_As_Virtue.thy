theory Religion_As_Virtue
  imports Justice_And_Annexed_Virtues
begin

lemma several_accounts_of_religions_name_refer_to_a_common_end:
  fixes referredTo :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and recollection renewedChoice bond :: "'a"
    and god :: "'g"
  assumes "referredTo recollection god"
    "referredTo renewedChoice god"
    "referredTo bond god"
  shows "\<exists> g. referredTo recollection g \<and> referredTo renewedChoice g \<and> referredTo bond g"
  using assms by blast

lemma rendering_honor_due_to_god_orders_the_agent_to_its_recipient:
  fixes offersDueHonor rightlyOrdered goodAct :: "'a \<Rightarrow> bool"
    and worship :: "'a"
  assumes "offersDueHonor worship"
    "\<forall> a. offersDueHonor a \<longrightarrow> rightlyOrdered a"
    "\<forall> a. rightlyOrdered a \<longrightarrow> goodAct a"
  shows "goodAct worship"
  using assms by blast

lemma creation_and_governance_share_one_formal_ground_of_reverence:
  fixes formalReason :: "'a \<Rightarrow> 'r"
    and kindOfWorship :: "'a \<Rightarrow> 'k"
    and forCreation forGovernance :: "'a"
  assumes "formalReason forCreation = formalReason forGovernance"
    "\<forall> a b. formalReason a = formalReason b \<longrightarrow> kindOfWorship a = kindOfWorship b"
  shows "kindOfWorship forCreation = kindOfWorship forGovernance"
  using assms by blast

lemma the_distinctive_excellence_of_god_specifies_a_distinct_honor:
  fixes excellenceHonored :: "'h \<Rightarrow> 'r"
    and worship civilHonor :: "'h"
  assumes "excellenceHonored worship \<noteq> excellenceHonored civilHonor"
  shows "worship \<noteq> civilHonor"
  using assms by metis

lemma the_immediate_object_of_worship_and_the_one_honored_are_distinct_roles:
  fixes reachesGodAsEnd directlyHasGodAsObject :: "'v \<Rightarrow> bool"
    and religion :: "'v"
  assumes "reachesGodAsEnd religion"
    "\<not> directlyHasGodAsObject religion"
  shows "\<not> (\<forall> v. reachesGodAsEnd v \<longrightarrow> directlyHasGodAsObject v)"
  using assms by blast

lemma the_immediate_order_to_divine_honor_explains_religions_rank_among_moral_virtues:
  fixes immediatelyHonors indirectlyServes :: "'v \<Rightarrow> bool"
    and higherInOrder :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and worship other :: "'v"
  assumes "immediatelyHonors worship"
    "indirectlyServes other"
    "\<forall> v w. immediatelyHonors v \<longrightarrow> indirectlyServes w \<longrightarrow> higherInOrder v w"
  shows "higherInOrder worship other"
  using assms by blast

lemma an_outward_sign_can_dispose_the_person_to_inward_reverence:
  fixes perceived evokesAttention :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and inwardReverence :: "'p \<Rightarrow> bool"
    and worshipper :: "'p"
    and sign :: "'s"
  assumes "perceived worshipper sign"
    "\<forall> p s. perceived p s \<longrightarrow> evokesAttention p s"
    "\<forall> p s. evokesAttention p s \<longrightarrow> inwardReverence p"
  shows "inwardReverence worshipper"
  using assms by blast

lemma sanctity_can_refer_works_of_other_virtues_to_divine_service:
  fixes hasOtherVirtuousObject referredToGod explicitlyCultic :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "hasOtherVirtuousObject work"
    "referredToGod work"
    "\<not> explicitlyCultic work"
  shows "\<exists> a. hasOtherVirtuousObject a \<and> referredToGod a \<and> \<not> explicitlyCultic a"
  using assms by blast

end
