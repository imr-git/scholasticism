theory Aquinas_MembershipByGraceAndThePersistenceOfCreatedNatures
  imports Aquinas_WhatRemainsOfAnOfficeWhenItsEndHasBeenAttained
begin

lemma the_inability_to_change_natural_grade_excludes_equal_glory_only_if_glory_is_fixed_by_natural_grade_for_both_subjects:
  fixes human angel :: "'essence"
    and grant :: "'essence \<Rightarrow> 'glory"
  assumes "human \<noteq> angel"
    "\<forall> x y. grant x = grant y \<longrightarrow> x = y"
  shows "grant human \<noteq> grant angel \<and> \<not> (\<exists> n. n = human \<and> grant n = grant angel)"
  using assms by blast

lemma failure_to_hold_every_angelic_office_excludes_membership_only_on_a_universal_office_requirement:
  fixes saint :: "'person"
    and sharedRank guards :: "'person \<Rightarrow> bool"
  assumes "sharedRank saint"
    "\<not> guards saint"
  shows "(sharedRank saint \<and> \<not> guards saint) \<and> \<not> (\<forall> p. sharedRank p \<longrightarrow> guards p)"
  using assms by blast

lemma a_spirits_claim_to_be_a_dead_person_does_not_identify_its_nature_if_the_claim_can_be_counterfeited:
  fixes spirit departed :: "'speaker"
    and claimsToBe :: "'speaker \<Rightarrow> 'speaker \<Rightarrow> bool"
    and demon humanSoul :: "'speaker \<Rightarrow> bool"
  assumes "claimsToBe spirit departed"
    "demon spirit \<and> humanSoul departed"
    "\<forall> x. demon x \<longrightarrow> \<not> humanSoul x"
  shows "(claimsToBe spirit departed \<and> spirit \<noteq> departed) \<and> \<not> (\<forall> a b. claimsToBe a b \<longrightarrow> a = b)"
  using assms by metis

lemma christs_comparison_with_angels_in_the_marriage_question_supplies_a_shared_condition_without_erasing_natural_difference:
  fixes risen angel :: "'person"
    and marries dies :: "'person \<Rightarrow> bool"
    and nature rank :: "'person \<Rightarrow> nat"
  assumes "\<not> marries risen \<and> \<not> dies risen"
    "\<not> marries angel \<and> \<not> dies angel"
    "nature risen \<noteq> nature angel"
    "rank risen \<noteq> rank angel"
  shows "((\<not> marries risen \<and> \<not> dies risen) \<and> (\<not> marries angel \<and> \<not> dies angel)) \<and> risen \<noteq> angel \<and> \<not> (\<forall> a b. \<not> marries a \<longrightarrow> \<not> marries b \<longrightarrow> \<not> dies a \<longrightarrow> \<not> dies b \<longrightarrow> rank a = rank b)"
  using assms by metis

lemma the_same_completed_rank_can_belong_to_two_different_natures_when_the_determining_gift_of_glory_is_equal:
  fixes saint angel :: "'being"
    and glory :: "'being \<Rightarrow> 'gift"
    and rank :: "'gift \<Rightarrow> 'being"
    and nature :: "'being \<Rightarrow> 'essence"
  assumes "glory saint = glory angel"
    "nature saint \<noteq> nature angel"
  shows "(rank (glory saint) = rank (glory angel) \<and> saint \<noteq> angel) \<and> \<not> (\<forall> a b. rank (glory a) = rank (glory b) \<longrightarrow> nature a = nature b)"
  using a_human_being_can_share_an_angelic_rank_by_grace[where saint=saint and angel=angel and glory=glory and orderAtGlory=rank, OF assms(1)] assms(2) by metis

lemma membership_by_merit_in_existing_angelic_ranks_excludes_a_separate_order_for_the_rest_of_the_saved:
  fixes saint :: "'person"
    and rank :: "'person \<Rightarrow> 'rank"
    and existed :: "'rank \<Rightarrow> bool"
    and admitted :: "'person \<Rightarrow> bool"
  assumes "admitted saint"
    "\<forall> p. admitted p \<longrightarrow> existed (rank p)"
  shows "existed (rank saint) \<and> \<not> (\<exists> p. admitted p \<and> \<not> existed (rank p))"
  using restoring_within_existing_orders_need_not_add_a_tenth_order[where rank=rank and ranksBefore=existed and enters=admitted, OF assms(2)] assms by blast

lemma the_same_end_can_unite_two_kinds_of_citizen_in_one_society_without_one_kind_becoming_the_other:
  fixes saint angel :: "'member"
    and god :: "'end"
    and desired :: "'member \<Rightarrow> 'end"
    and citizenship :: "'end \<Rightarrow> 'society"
    and human :: "'member \<Rightarrow> bool"
  assumes "desired saint = god \<and> desired angel = god"
    "human saint \<and> \<not> human angel"
  shows "(citizenship (desired saint) = citizenship (desired angel) \<and> saint \<noteq> angel) \<and> \<not> (\<forall> a b. citizenship (desired a) = citizenship (desired b) \<longrightarrow> (human a \<longleftrightarrow> human b))"
  using assms by metis

lemma the_rule_linking_the_gracious_and_natural_ranks_of_two_angels_need_not_prescribe_the_glory_of_a_human_recipient:
  fixes saint lower higher :: "'subject"
    and natural glorious :: "'subject \<Rightarrow> nat"
  assumes "natural lower < natural higher \<and> glorious lower < glorious higher"
    "glorious saint = glorious higher"
    "natural saint \<noteq> natural higher"
  shows "(glorious lower < glorious saint \<and> natural lower < natural higher) \<and> \<not> (\<forall> a b. glorious a = glorious b \<longrightarrow> natural a = natural b)"
  using assms by metis

lemma an_express_commission_of_a_saint_can_authorize_help_beyond_the_natural_range_of_the_departed_soul:
  fixes distress :: "'event"
    and natural determined disclosed known commissioned helps :: "'event \<Rightarrow> bool"
  assumes "\<forall> e. natural e \<longrightarrow> determined e"
    "\<not> determined distress"
    "disclosed distress"
    "\<forall> e. disclosed e \<longrightarrow> known e"
    "commissioned distress"
    "\<forall> e. known e \<longrightarrow> commissioned e \<longrightarrow> helps e"
  shows "(helps distress \<and> \<not> natural distress) \<and> \<not> (\<forall> e. helps e \<longrightarrow> natural e)"
  using an_earthly_event_outside_the_departed_souls_ordinary_associations_can_still_be_specially_disclosed[where event=distress and natural=natural and determined=determined and revealed=disclosed and knownSomehow=known, OF assms(1-4)] assms(5,6) by blast

lemma sharing_the_penalty_assigned_to_a_demon_does_not_transform_the_damned_human_into_a_demon:
  fixes damned demon :: "'being"
    and penalty :: "'being \<Rightarrow> 'destiny"
    and humanSoul :: "'being \<Rightarrow> bool"
  assumes "penalty damned = penalty demon"
    "humanSoul damned \<and> \<not> humanSoul demon"
  shows "(penalty damned = penalty demon \<and> damned \<noteq> demon) \<and> \<not> (\<forall> a b. penalty a = penalty b \<longrightarrow> (humanSoul a \<longleftrightarrow> humanSoul b))"
  using assms by metis

end
