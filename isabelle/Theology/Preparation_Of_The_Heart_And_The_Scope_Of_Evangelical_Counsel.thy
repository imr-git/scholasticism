theory Preparation_Of_The_Heart_And_The_Scope_Of_Evangelical_Counsel
  imports Mercy_Fellowship_And_Kinds_Of_Love_Disputed The_Liberty_Of_Grace_And_The_Right_Of_The_Preacher
begin

lemma the_three_expounded_prohibitions_leave_a_missing_case_under_a_requirement_of_separate_comment_on_each_decalogue_precept:
  fixes other :: "'c"
    and command discussed :: "'c \<Rightarrow> bool"
    and adequate :: "bool"
  assumes "command other \<and> \<not> discussed other"
    "adequate \<longrightarrow> (\<forall> c. command c \<longrightarrow> discussed c)"
  shows "\<not> adequate"
  using assms by blast

lemma seeing_reverence_in_a_necessary_oath_does_not_make_frequent_voluntary_swearing_a_good_to_be_chosen_for_itself:
  fixes necessaryOath needlessOath :: "'a"
    and required licit preferableWithout :: "'a \<Rightarrow> bool"
  assumes "required necessaryOath"
    "\<forall> a. required a \<longrightarrow> licit a"
    "preferableWithout needlessOath"
    "\<forall> a. preferableWithout a \<longrightarrow> \<not> required a"
  shows "licit necessaryOath \<and> (\<not> required needlessOath \<and> necessaryOath \<noteq> needlessOath)"
  using assms by metis

lemma the_three_judicial_examples_do_not_exhaust_the_legal_class_when_another_previous_rule_was_also_judicial:
  fixes restitution :: "'r"
    and judicial singledOut :: "'r \<Rightarrow> bool"
    and sufficient :: "bool"
  assumes "judicial restitution \<and> \<not> singledOut restitution"
    "sufficient \<longrightarrow> (\<forall> r. judicial r \<longrightarrow> singledOut r)"
  shows "\<not> sufficient"
  using assms by blast

lemma a_claim_to_restoration_can_be_justified_while_cupidity_as_the_motive_for_asserting_it_is_excluded:
  fixes debtorCase :: "'c"
    and owesRestoration justiceGround greedGround motivePermitted :: "'c \<Rightarrow> bool"
  assumes "owesRestoration debtorCase"
    "\<forall> c. owesRestoration c \<longrightarrow> justiceGround c"
    "greedGround debtorCase"
    "\<forall> c. greedGround c \<longrightarrow> \<not> motivePermitted c"
  shows "(justiceGround debtorCase \<and> \<not> motivePermitted debtorCase) \<and> \<not> (\<forall> c. justiceGround c \<longrightarrow> motivePermitted c)"
  using assms by blast

lemma silence_on_a_ceremonial_precept_signifies_insufficient_moral_instruction_only_if_every_mosaic_category_must_be_reset:
  fixes rite :: "'c"
    and oldPrecept restated :: "'c \<Rightarrow> bool"
    and completeTeaching :: "bool"
  assumes "oldPrecept rite \<and> \<not> restated rite"
    "completeTeaching \<longrightarrow> (\<forall> c. oldPrecept c \<longrightarrow> restated c)"
  shows "\<not> completeTeaching"
  using assms by blast

lemma john_four_can_locate_true_worship_beyond_either_named_place_without_eliminating_the_obligation_to_worship:
  fixes worshiper :: "'p"
    and owesWorship inSpirit boundToMountain boundToJerusalem :: "'p \<Rightarrow> bool"
  assumes "owesWorship worshiper"
    "inSpirit worshiper"
    "\<forall> p. inSpirit p \<longrightarrow> \<not> boundToMountain p \<and> \<not> boundToJerusalem p"
  shows "owesWorship worshiper \<and> \<not> boundToMountain worshiper \<and> \<not> boundToJerusalem worshiper"
  using assms by blast

lemma the_three_named_works_exclude_another_work_from_the_warning_only_if_exemplification_cannot_extend_to_a_class:
  fixes service :: "'w"
    and good named covered :: "'w \<Rightarrow> bool"
  assumes "good service \<and> \<not> named service"
    "\<forall> w. covered w \<longrightarrow> named w"
  shows "good service \<and> \<not> covered service"
  using assms by blast

lemma a_work_of_neighbor_love_can_fall_under_the_heading_of_almsgiving_and_its_public_performance_can_still_lack_the_intention_to_be_seen:
  fixes service :: "'w"
    and aidsNeighbor underAlms public seeksGlory :: "'w \<Rightarrow> bool"
  assumes "aidsNeighbor service"
    "\<forall> w. aidsNeighbor w \<longrightarrow> underAlms w"
    "public service \<and> \<not> seeksGlory service"
  shows "underAlms service \<and> (public service \<and> \<not> seeksGlory service) \<and> \<not> (\<forall> w. public w \<longrightarrow> seeksGlory w)"
  using assms by blast

lemma the_industrious_ant_in_proverbs_challenges_an_interpretation_that_forbids_all_provision:
  fixes gathering :: "'a"
    and naturalProvision unjustlyForbidden :: "'a \<Rightarrow> bool"
    and blanket :: "bool"
  assumes "naturalProvision gathering"
    "blanket \<longrightarrow> (\<forall> a. naturalProvision a \<longrightarrow> unjustlyForbidden a)"
    "\<not> unjustlyForbidden gathering"
  shows "\<not> blanket"
  using assms by blast

lemma providing_for_a_present_need_can_escape_each_of_the_four_disorders_of_temporal_care:
  fixes presentCare :: "'a"
    and needed finalEnd despairs presumes premature disordered :: "'a \<Rightarrow> bool"
  assumes "needed presentCare"
    "\<not> finalEnd presentCare \<and> \<not> despairs presentCare \<and> \<not> presumes presentCare \<and> \<not> premature presentCare"
    "\<forall> a. disordered a \<longrightarrow> finalEnd a \<or> despairs a \<or> presumes a \<or> premature a"
  shows "(needed presentCare \<and> \<not> disordered presentCare) \<and> \<not> (\<forall> a. needed a \<longrightarrow> disordered a)"
  using assms by blast

lemma a_ban_on_every_judgment_would_reach_the_act_of_justice_praised_in_the_psalm:
  fixes verdict :: "'a"
    and just assessment prohibited :: "'a \<Rightarrow> bool"
  assumes "just verdict \<and> assessment verdict"
    "\<forall> a. just a \<longrightarrow> \<not> prohibited a"
  shows "\<not> (\<forall> a. assessment a \<longrightarrow> prohibited a)"
  using assms by blast

lemma discernment_about_entrusting_what_is_holy_requires_a_judgment_while_rash_judgment_is_prohibited:
  fixes discernment rashAct :: "'a"
    and judicial rash prohibited :: "'a \<Rightarrow> bool"
  assumes "judicial discernment \<and> \<not> prohibited discernment"
    "rash rashAct"
    "\<forall> a. rash a \<longrightarrow> prohibited a"
  shows "(judicial discernment \<and> prohibited rashAct) \<and> \<not> (\<forall> a. judicial a \<longrightarrow> prohibited a)"
  using assms by blast

lemma augustines_appeal_to_these_words_identifies_the_sermon_whose_precepts_form_the_hearers_life:
  fixes sermon indicated :: "'t"
    and hearer :: "'p"
    and doesWords followsRule :: "'p \<Rightarrow> 't \<Rightarrow> bool"
  assumes "indicated = sermon"
    "doesWords hearer indicated"
    "\<forall> p. doesWords p sermon \<longrightarrow> followsRule p sermon"
  shows "followsRule hearer sermon"
  using assms by metis

lemma hearing_professing_or_working_a_sign_can_leave_the_obedience_that_matthew_requires_unfulfilled:
  fixes hearer :: "'p"
    and hears professes worksSign performs fulfills :: "'p \<Rightarrow> bool"
  assumes "hears hearer"
    "\<not> performs hearer"
    "\<forall> p. fulfills p \<longrightarrow> performs p"
    "professes hearer \<and> worksSign hearer"
  shows "\<not> (\<forall> p. hears p \<longrightarrow> fulfills p) \<and> \<not> (\<forall> p. professes p \<and> worksSign p \<longrightarrow> fulfills p)"
proof -
  note hearing = hearing_the_sermon_alone_falls_short_of_fulfilling_it[where hears=hears and performs=performs and fulfills=fulfills and listener=hearer, OF assms(1-3)]
  from hearing assms(2-4) show ?thesis by blast
qed

lemma a_fixed_counsel_cannot_be_individually_suitable_to_everyone_if_two_hearers_differ_in_suitability:
  fixes first second :: "'p"
    and fit :: "'p \<Rightarrow> bool"
  assumes "fit first \<and> \<not> fit second"
  shows "(\<exists> p. fit p) \<and> \<not> (\<forall> p. fit p)"
  using assms by blast

lemma the_invitation_if_you_wish_can_address_all_while_first_corinthians_denies_a_snare_for_the_unsuited_hearer:
  fixes willing unwilling :: "'p"
    and addressed fit undertakes :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. addressed p"
    "fit willing \<and> \<not> fit unwilling"
    "\<forall> p. undertakes p \<longrightarrow> fit p"
  shows "(addressed willing \<and> addressed unwilling) \<and> \<not> undertakes unwilling \<and> \<not> (\<forall> p. addressed p \<longrightarrow> undertakes p)"
  using assms by blast

lemma unbounded_particular_improvements_defeat_a_largest_particular_achievement_even_when_counsel_concerns_the_better:
  fixes better :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "\<forall> x. (\<exists> y. better y x)"
  shows "\<not> (\<exists> x. (\<forall> y. \<not> better y x))"
  using assms by blast

lemma many_different_particular_renunciations_can_fall_under_one_determinate_general_counsel:
  fixes first second :: "'a"
    and poverty :: "'k"
    and kind :: "'a \<Rightarrow> 'k"
  assumes "first \<noteq> second"
    "kind first = poverty \<and> kind second = poverty"
  shows "(kind first = kind second \<and> first \<noteq> second) \<and> \<not> (\<forall> x y. kind x = kind y \<longrightarrow> x = y)"
  using assms by metis

lemma omitting_obedience_would_leave_one_perfection_uncounseled_if_only_an_explicitly_named_heading_counts:
  fixes obedience :: "'k"
    and perfection named :: "'k \<Rightarrow> bool"
  assumes "perfection obedience"
    "\<not> named obedience"
  shows "\<not> (\<forall> k. perfection k \<longrightarrow> named k)"
  using assms by blast

lemma hearing_the_shepherd_and_following_him_supplies_the_obedient_dimension_of_follow_me:
  fixes disciple :: "'p"
    and follows hears respondsInObedience :: "'p \<Rightarrow> bool"
  assumes "follows disciple"
    "hears disciple"
    "\<forall> p. follows p \<longrightarrow> hears p \<longrightarrow> respondsInObedience p"
  shows "follows disciple \<and> respondsInObedience disciple"
  using assms by blast

lemma a_single_duty_also_contributing_to_perfection_refutes_an_exhaustive_distribution_of_every_perfect_act_to_optional_counsel:
  fixes love :: "'a"
    and perfects necessary :: "'a \<Rightarrow> bool"
  assumes "perfects love \<and> necessary love"
  shows "\<not> (\<forall> a. perfects a \<longrightarrow> \<not> necessary a)"
  using assms by blast

lemma required_readiness_to_help_an_enemy_can_coexist_with_an_extraordinary_gift_remaining_optional_when_no_special_need_arises:
  fixes enemy :: "'p"
    and eligible hostile commonBenefit specialGift mustOfferSpecial ready :: "'p \<Rightarrow> bool"
  assumes "eligible enemy"
    "hostile enemy"
    "\<forall> p. eligible p \<longrightarrow> commonBenefit p"
    "\<not> specialGift enemy"
    "ready enemy"
    "\<not> mustOfferSpecial enemy"
  shows "(hostile enemy \<and> commonBenefit enemy \<and> ready enemy) \<and> (\<not> specialGift enemy \<and> \<not> mustOfferSpecial enemy) \<and> \<not> (\<forall> p. ready p \<longrightarrow> mustOfferSpecial p)"
proof -
  note ordinary = including_an_enemy_in_common_benefits_is_consistent_with_having_no_extraordinary_private_gift_for_them[where eligible=eligible and enemy=hostile and receivesCommon=commonBenefit and receivesSpecial=specialGift and person=enemy, OF assms(1-4)]
  from ordinary assms(5,6) show ?thesis by blast
qed

lemma proverbs_on_a_wise_friends_counsel_applies_to_christ_under_two_distinct_personal_predicates:
  fixes christ :: "'p"
    and advice :: "'c"
    and wise friend :: "'p \<Rightarrow> bool"
    and gives :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and helpful :: "'c \<Rightarrow> bool"
  assumes "wise christ \<and> friend christ"
    "gives christ advice"
    "\<forall> p c. wise p \<longrightarrow> friend p \<longrightarrow> gives p c \<longrightarrow> helpful c"
  shows "helpful advice"
  using assms by blast

lemma using_temporal_goods_without_making_them_ones_end_can_leave_total_renunciation_a_counsel_rather_than_a_condition_of_beatitude:
  fixes renunciation :: "'a"
    and user :: "'p"
    and expedites obligatory counsel :: "'a \<Rightarrow> bool"
    and attainsEnd hasRenounced :: "'p \<Rightarrow> bool"
  assumes "expedites renunciation"
    "attainsEnd user \<and> \<not> hasRenounced user"
    "obligatory renunciation \<longrightarrow> (\<forall> p. attainsEnd p \<longrightarrow> hasRenounced p)"
    "\<forall> a. expedites a \<longrightarrow> \<not> obligatory a \<longrightarrow> counsel a"
  shows "(counsel renunciation \<and> \<not> obligatory renunciation) \<and> \<not> (\<forall> p. attainsEnd p \<longrightarrow> hasRenounced p)"
proof -
  have counter: "\<not> (\<forall> p. attainsEnd p \<longrightarrow> hasRenounced p)" using assms(2) by blast
  have optional: "\<not> obligatory renunciation" using assms(3) counter by blast
  note classification = evangelical_counsel_respects_the_distinction_from_necessity[where expedites=expedites and obligatory=obligatory and counsel=counsel and renunciation=renunciation, OF assms(1) optional assms(4)]
  from classification counter show ?thesis by blast
qed

end
