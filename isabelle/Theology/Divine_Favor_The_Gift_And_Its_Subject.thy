theory Divine_Favor_The_Gift_And_Its_Subject
  imports Moral_Essence_Of_Grace Aquinas_TheGoodOfExistenceAndTheFaultOfTheSinner Continuing_Aid_And_Perseverance_To_The_End
begin

lemma josephs_favor_with_the_warden_does_not_alone_decide_the_causal_order_of_divine_favor:
  fixes warden god :: "'a"
    and joseph :: "'p"
    and favors causesGood :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "favors warden joseph"
    "\<not> causesGood warden joseph"
    "favors god joseph"
    "\<forall> a b p. favors a p \<longrightarrow> favors b p \<longrightarrow> \<not> causesGood a p \<longrightarrow> \<not> causesGood b p"
  shows "\<not> causesGood god joseph"
  using assms by blast

lemma the_loved_good_in_joseph_can_explain_the_wardens_favor_and_itself_be_an_effect_of_divine_love:
  fixes goodInJoseph humanFavor divineLove :: "'k"
    and explains :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "explains goodInJoseph humanFavor"
    "explains divineLove goodInJoseph"
    "\<forall> a b. explains a b \<longrightarrow> \<not> explains b a"
  shows "(explains goodInJoseph humanFavor \<and> explains divineLove goodInJoseph) \<and> \<not> explains goodInJoseph divineLove"
proof -
  note directions = human_affection_can_follow_an_appraisal_while_divine_love_explains_the_created_goodness_it_bestows[where humanAppraisal=goodInJoseph and humanAffection=humanFavor and divineGiving=divineLove and createdGood=goodInJoseph and explains=explains, OF assms]
  from directions show ?thesis by blast
qed

lemma the_life_of_the_body_and_the_life_of_the_soul_count_as_immediate_in_the_same_way_only_under_an_extra_analogy:
  fixes embodied spiritual :: "'s"
    and immediateForm intermediateGift :: "'s \<Rightarrow> bool"
  assumes "immediateForm embodied"
    "immediateForm embodied \<longrightarrow> immediateForm spiritual"
    "\<forall> s. immediateForm s \<longrightarrow> \<not> intermediateGift s"
  shows "\<not> intermediateGift spiritual"
  using assms by blast

lemma an_efficient_agent_can_give_a_form_that_immediately_informs_its_subject:
  fixes giver :: "'a"
    and formOfLife :: "'f"
    and soul :: "'s"
    and produces :: "'a \<Rightarrow> 'f \<Rightarrow> bool"
    and informs :: "'f \<Rightarrow> 's \<Rightarrow> bool"
    and givesLife :: "'a \<Rightarrow> 's \<Rightarrow> bool"
  assumes "produces giver formOfLife"
    "informs formOfLife soul"
    "\<forall> a f s. produces a f \<longrightarrow> informs f s \<longrightarrow> givesLife a s"
  shows "givesLife giver soul \<and> (\<exists> f. produces giver f \<and> informs f soul)"
  using assms by blast

lemma a_special_gloss_of_grace_as_remission_entails_only_nonimputation_if_two_further_restrictions_are_assumed:
  fixes graceInGreeting :: "'g"
    and remission nonimputed changeInRecipient :: "'g \<Rightarrow> bool"
  assumes "remission graceInGreeting"
    "\<forall> g. remission g \<longrightarrow> nonimputed g"
    "\<forall> g. nonimputed g \<longrightarrow> \<not> changeInRecipient g"
  shows "nonimputed graceInGreeting \<and> \<not> changeInRecipient graceInGreeting"
  using assms by blast

lemma the_special_meaning_of_grace_in_pauls_greeting_can_include_remission_without_exhausting_general_grace:
  fixes remission reconciliation :: "'g"
    and inGreeting generalGrace isRemission inwardEffect :: "'g \<Rightarrow> bool"
  assumes "inGreeting remission \<and> isRemission remission"
    "\<forall> g. inGreeting g \<longrightarrow> generalGrace g"
    "generalGrace reconciliation \<and> \<not> isRemission reconciliation"
    "\<forall> g. isRemission g \<longrightarrow> inwardEffect g"
  shows "(generalGrace remission \<and> inwardEffect remission) \<and> \<not> (\<forall> g. generalGrace g \<longrightarrow> isRemission g)"
  using assms by blast

lemma loss_of_lights_effect_in_the_recipient_accounts_for_blindness_in_augustines_analogy:
  fixes transgressor :: "'p"
    and deserted losesIllumination blind :: "'p \<Rightarrow> bool"
  assumes "deserted transgressor"
    "\<forall> p. deserted p \<longrightarrow> losesIllumination p"
    "\<forall> p. losesIllumination p \<longrightarrow> blind p"
  shows "losesIllumination transgressor \<and> blind transgressor"
  using assms by blast

lemma favor_gives_rise_to_an_unmerited_good_and_the_gift_to_gratitude_without_making_the_recipient_eternal:
  fixes disciple :: "'p"
    and speciallyLoved willsEternal receivesGood hasReasonToThank effectCoeternal :: "'p \<Rightarrow> bool"
  assumes "speciallyLoved disciple"
    "\<forall> p. speciallyLoved p \<longrightarrow> willsEternal p"
    "\<forall> p. willsEternal p \<longrightarrow> receivesGood p"
    "\<forall> p. receivesGood p \<longrightarrow> hasReasonToThank p"
    "\<not> effectCoeternal disciple"
  shows "(receivesGood disciple \<and> hasReasonToThank disciple) \<and> \<not> (\<forall> p. speciallyLoved p \<longrightarrow> effectCoeternal p)"
proof -
  note given = divine_love_produces_a_good_in_the_recipient[where speciallyLoved=speciallyLoved and willsEternalGood=willsEternal and receivesSupernaturalGood=receivesGood and a=disciple, OF assms(1-3)]
  from given assms(1,4,5) show ?thesis by blast
qed

lemma calling_a_quality_an_efficient_agent_on_its_own_subject_would_make_the_subject_act_upon_itself:
  fixes grace :: "'f"
    and soul :: "'s"
    and qualityIn actsUpon :: "'f \<Rightarrow> 's \<Rightarrow> bool"
    and selfActs :: "'s \<Rightarrow> bool"
  assumes "actsUpon grace soul"
    "\<forall> f s. qualityIn f s \<longrightarrow> actsUpon f s \<longrightarrow> selfActs s"
    "\<not> selfActs soul"
  shows "\<not> qualityIn grace soul"
  using assms by blast

lemma justice_makes_its_bearer_just_by_formal_attribution_without_a_second_efficient_action_by_the_bearer:
  fixes soul :: "'s"
    and justice :: "'f"
    and has :: "'s \<Rightarrow> 'f \<Rightarrow> bool"
    and just selfEfficient :: "'s \<Rightarrow> bool"
  assumes "has soul justice"
    "\<forall> s. has s justice \<longrightarrow> just s"
    "\<not> selfEfficient soul"
  shows "just soul \<and> \<not> (\<forall> s. has s justice \<longrightarrow> selfEfficient s)"
  using assms by blast

lemma the_ranking_of_grace_above_nature_excludes_a_quality_only_if_all_excellence_is_ranked_by_mode_of_being:
  fixes grace soul :: "'f"
    and quality :: "'f \<Rightarrow> bool"
    and superior :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "superior grace soul"
    "\<forall> f. quality f \<longrightarrow> \<not> superior f soul"
  shows "\<not> quality grace"
  using assms by blast

lemma a_participated_divine_good_may_exceed_the_soul_in_excellence_while_depending_on_it_as_its_subject:
  fixes grace soul :: "'f"
    and inheres moreExcellent lessIndependent :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "moreExcellent grace soul"
    "inheres grace soul"
    "\<forall> f s. inheres f s \<longrightarrow> lessIndependent f s"
  shows "(moreExcellent grace soul \<and> lessIndependent grace soul) \<and> \<not> (\<forall> f s. moreExcellent f s \<longrightarrow> \<not> lessIndependent f s)"
  using assms by blast

lemma a_quality_would_have_to_remain_apart_from_its_subject_only_if_its_loss_were_the_annihilation_of_an_independently_created_thing:
  fixes grace :: "'f"
    and survivesLoss quality :: "'f \<Rightarrow> bool"
  assumes "survivesLoss grace"
    "\<forall> f. quality f \<longrightarrow> \<not> survivesLoss f"
  shows "\<not> quality grace"
  using assms by blast

lemma new_creation_can_designate_a_person_newly_qualified_without_postulating_an_independent_substance_of_grace:
  fixes disciple :: "'p"
    and grace :: "'f"
    and nowHas previouslyHad :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and madeNew priorMerit :: "'p \<Rightarrow> bool"
  assumes "nowHas disciple grace \<and> \<not> previouslyHad disciple grace"
    "\<forall> p f. nowHas p f \<longrightarrow> \<not> previouslyHad p f \<longrightarrow> madeNew p"
    "\<not> priorMerit disciple"
  shows "madeNew disciple \<and> \<not> (\<forall> p. madeNew p \<longrightarrow> priorMerit p)"
  using assms by blast

lemma the_oil_which_gladdens_the_face_supplies_an_argument_about_quality_through_its_appearance_and_attraction:
  fixes grace :: "'f"
    and brightness attractsHolyLove quality :: "'f \<Rightarrow> bool"
  assumes "brightness grace \<and> attractsHolyLove grace"
    "\<forall> f. brightness f \<longrightarrow> quality f"
  shows "quality grace \<and> attractsHolyLove grace"
  using assms by blast

lemma a_single_motion_and_an_abiding_quality_are_two_distinct_effects_of_gratuitous_divine_action:
  fixes disciple :: "'s"
    and motion :: "'e"
    and ordered stable hasQuality :: "'s \<Rightarrow> bool"
    and movedAt :: "'s \<Rightarrow> 'e \<Rightarrow> bool"
    and enduringEffect :: "'e \<Rightarrow> bool"
  assumes "ordered disciple"
    "\<forall> s. ordered s \<longrightarrow> stable s"
    "\<forall> s. stable s \<longrightarrow> ordered s \<longrightarrow> hasQuality s"
    "movedAt disciple motion \<and> \<not> enduringEffect motion"
  shows "hasQuality disciple \<and> (\<exists> e. movedAt disciple e \<and> \<not> enduringEffect e)"
proof -
  note disposition = an_abiding_principle_disposes_its_subject_for_supernatural_action[where orderedToGlory=ordered and stablePrinciple=stable and supernaturalQuality=hasQuality and a=disciple, OF assms(1-3)]
  from disposition assms(4) show ?thesis by blast
qed

end
