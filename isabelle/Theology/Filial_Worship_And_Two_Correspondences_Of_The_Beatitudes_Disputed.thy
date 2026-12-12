theory Filial_Worship_And_Two_Correspondences_Of_The_Beatitudes_Disputed
  imports Equity_Legislative_Intention_And_The_Scope_Of_Judgment_Disputed Filial_Piety_And_Beatitude Moral_Gifts
begin

lemma the_earlier_distinction_of_gift_and_moral_virtue_by_their_movers_does_not_make_the_shared_name_univocal:
  fixes sourceOfMotion :: "'h \<Rightarrow> 'p"
    and filialGift filialVirtue :: "'h"
    and spirit reason :: "'p"
  assumes "sourceOfMotion filialGift = spirit"
    "sourceOfMotion filialVirtue = reason"
    "spirit \<noteq> reason"
  shows "filialGift \<noteq> filialVirtue"
  by (rule distinct_movers_explain_the_distinction_of_gifts[where mover=sourceOfMotion and spirit=spirit and reason=reason]) (use assms in auto)+

lemma the_objection_from_religions_rank_requires_the_order_of_the_moral_virtues_to_fix_the_order_of_gifts:
  fixes higherMoral preferredForGift :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and religion piety :: "'v"
  assumes "higherMoral religion piety"
    "\<forall> a b. higherMoral a b \<longrightarrow> preferredForGift a b"
  shows "preferredForGift religion piety"
  using assms by blast

lemma the_objection_from_the_cessation_of_misery_identifies_the_continuing_act_of_piety_with_aid_to_the_miserable:
  fixes remainsAsPiety relievesMisery :: "'a \<Rightarrow> bool"
    and blessedAct :: "'a"
  assumes "\<not> relievesMisery blessedAct"
    "\<forall> a. remainsAsPiety a \<longrightarrow> relievesMisery a"
  shows "\<not> remainsAsPiety blessedAct"
  using assms by blast

lemma isaiahs_listing_of_piety_as_a_gift_can_be_interpreted_through_pauls_filial_invocation:
  fixes filialBySpirit responsiveToSpirit manifestsGift :: "'a \<Rightarrow> bool"
    and worship :: "'a"
  assumes "filialBySpirit worship"
    "\<forall> a. filialBySpirit a \<longrightarrow> responsiveToSpirit a"
    "\<forall> a. responsiveToSpirit a \<longrightarrow> manifestsGift a"
  shows "manifestsGift worship"
  by (rule filial_reverence_moved_by_the_spirit_falls_under_the_account_of_a_gift[where filialReverenceBySpirit=filialBySpirit and responsiveToSpirit=responsiveToSpirit]) (use assms in auto)+

lemma the_parental_service_of_the_moral_virtue_has_a_specific_ground_in_proximate_origin:
  fixes proximateOrigin properPietalDebt owesDistinctService :: "'p \<Rightarrow> bool"
    and parent :: "'p"
  assumes "proximateOrigin parent"
    "\<forall> p. proximateOrigin p \<longrightarrow> properPietalDebt p"
    "\<forall> p. properPietalDebt p \<longrightarrow> owesDistinctService p"
  shows "owesDistinctService parent"
  by (rule a_connatural_principle_gives_piety_its_proper_kind_of_debt[where proximateOrigin=proximateOrigin and properPietalDebt=properPietalDebt]) (use assms in auto)+

lemma the_three_comparisons_of_parental_service_religion_and_the_gift_of_piety_form_a_consistent_order:
  fixes outranks :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and temporalPiety religion filialGift :: "'v"
  assumes "outranks religion temporalPiety"
    "outranks filialGift religion"
    "\<forall> a b c. outranks a b \<longrightarrow> outranks b c \<longrightarrow> outranks a c"
  shows "outranks religion temporalPiety \<and> outranks filialGift temporalPiety"
  using assms by blast

lemma the_gifts_enduring_response_to_the_spirit_can_remain_when_the_earthly_matter_of_works_of_mercy_has_ceased:
  fixes subjectToGod followsSpirit earthlyNeed :: "'a \<Rightarrow> bool"
    and blessed :: "'a"
  assumes "subjectToGod blessed"
    "\<forall> a. subjectToGod a \<longrightarrow> followsSpirit a"
    "\<not> earthlyNeed blessed"
  shows "followsSpirit blessed \<and> \<not> earthlyNeed blessed"
  by (rule the_essence_of_a_gift_remains_in_glory[where subjectToGod=subjectToGod]) (use assms in auto)+

lemma the_hunger_for_justice_and_the_beatitude_of_mercy_have_a_claim_by_object_without_settling_the_ordinal_correspondence:
  fixes corresponds :: "'b \<Rightarrow> bool"
    and justice meekness :: "'b"
  assumes "corresponds justice"
    "meekness \<noteq> justice"
    "\<forall> a b. corresponds a \<longrightarrow> corresponds b \<longrightarrow> a = b"
  shows "\<not> corresponds meekness"
  using assms by blast

lemma coordination_of_knowledge_and_piety_yields_a_common_beatitude_only_under_the_corresponding_relation_of_object:
  fixes beatitudeOf :: "'g \<Rightarrow> 'b"
    and knowledge piety :: "'g"
    and mourning :: "'b"
  assumes "beatitudeOf knowledge = mourning"
    "beatitudeOf piety = beatitudeOf knowledge"
  shows "beatitudeOf piety = mourning"
  using assms by metis

lemma a_closer_fit_for_goodness_and_kindness_would_exclude_meekness_only_with_exclusive_correspondence:
  fixes corresponds :: "'f \<Rightarrow> bool"
    and kindness meekness :: "'f"
  assumes "corresponds kindness"
    "meekness \<noteq> kindness"
    "\<forall> a b. corresponds a \<longrightarrow> corresponds b \<longrightarrow> a = b"
  shows "\<not> corresponds meekness"
  using assms by blast

lemma augustines_adaptation_of_meekness_to_piety_is_consistent_with_a_distinction_of_their_immediate_objects:
  fixes removesObstacle assistsPiety immediateObject :: "'a \<Rightarrow> bool"
    and meekness :: "'a"
  assumes "removesObstacle meekness"
    "\<forall> a. removesObstacle a \<longrightarrow> assistsPiety a"
    "\<not> immediateObject meekness"
  shows "\<exists> a. assistsPiety a \<and> \<not> immediateObject a"
  by (rule a_beatitude_can_suit_piety_by_removing_an_obstacle[where removesObstacleToPiety=removesObstacle and meekness=meekness]) (use assms in auto)+

lemma the_same_beatitude_by_object_and_different_beatitudes_by_order_are_jointly_possible:
  "\<exists>obj::bool \<Rightarrow> nat. \<exists>ord::bool \<Rightarrow> nat.
    obj False = obj True \<and> ord False \<noteq> ord True"
  apply (rule exI[where x="\<lambda>_. 3"])
  apply (rule exI[where x="\<lambda>p. if p then 2 else 3"])
  by simp

lemma goodness_and_kindness_can_be_direct_fruits_while_meekness_contributes_by_removing_an_impediment:
  fixes direct removesObstacle assists :: "'f \<Rightarrow> bool"
    and goodness kindness meekness :: "'f"
  assumes "direct goodness"
    "direct kindness"
    "removesObstacle meekness"
    "\<forall> f. removesObstacle f \<longrightarrow> assists f"
  shows "direct goodness \<and> direct kindness \<and> assists meekness"
  using assms by blast

end
