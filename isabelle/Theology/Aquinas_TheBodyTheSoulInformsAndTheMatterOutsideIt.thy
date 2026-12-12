theory Aquinas_TheBodyTheSoulInformsAndTheMatterOutsideIt
  imports Aquinas_ApostolicPreachingAndWhatTheAngelsLearnFromItsFulfilment
begin

lemma the_contrast_between_peters_prayer_and_his_rebuke_does_not_identify_a_natural_power_over_matter:
  fixes tabitha rebuke :: "'event"
    and prayer exercise gift :: "'event \<Rightarrow> bool"
  assumes "prayer tabitha \<and> \<not> exercise tabitha"
    "exercise rebuke"
    "\<forall> e. exercise e \<longrightarrow> gift e"
  shows "(prayer tabitha \<and> exercise rebuke \<and> gift rebuke \<and> tabitha \<noteq> rebuke) \<and> \<not> (\<forall> e. prayer e \<longrightarrow> exercise e)"
  using assms by metis

lemma the_use_of_a_popular_expression_for_envy_does_not_by_itself_establish_that_an_eye_can_physically_harm_another_person:
  fixes apostolic physical :: "'reading"
    and attested assertsEffect :: "'reading \<Rightarrow> bool"
  assumes "attested apostolic"
    "\<not> assertsEffect apostolic"
    "assertsEffect physical"
  shows "(attested apostolic \<and> apostolic \<noteq> physical) \<and> \<not> (\<forall> r. attested r \<longrightarrow> assertsEffect r)"
  using assms by metis

lemma the_souls_affecting_its_own_living_body_leaves_open_its_power_over_a_body_to_which_it_is_not_united:
  fixes own external :: "'body"
    and united response :: "'body \<Rightarrow> bool"
    and rank :: "'body \<Rightarrow> nat"
  assumes "united own \<and> response own"
    "\<not> united external"
    "rank external < rank own"
    "\<forall> b. response b \<longrightarrow> united b"
  shows "(response own \<and> rank external < rank own \<and> \<not> response external) \<and> \<not> (\<forall> x y. response x \<longrightarrow> rank y < rank x \<longrightarrow> response y)"
  using assms by blast

lemma the_exclusive_obedience_of_matter_to_the_creators_nod_still_allows_an_agent_to_use_existing_bodily_causes:
  fixes creator minister :: "'agent"
    and atWill applies :: "'agent \<Rightarrow> bool"
  assumes "\<forall> x. atWill x \<longrightarrow> x = creator"
    "applies minister"
    "minister \<noteq> creator"
  shows "(applies minister \<and> \<not> atWill minister) \<and> \<not> (\<forall> x. applies x \<longrightarrow> atWill x)"
  using assms by metis

lemma a_soul_can_use_a_bodily_cause_without_possessing_either_of_the_two_modes_of_directly_giving_form_to_external_matter:
  fixes soul god :: "'agent"
    and composite direct employs :: "'agent \<Rightarrow> bool"
  assumes "soul \<noteq> god"
    "\<not> composite soul"
    "\<forall> x. direct x \<longrightarrow> x = god \<or> composite x"
    "employs soul"
  shows "(employs soul \<and> \<not> direct soul) \<and> \<not> (\<forall> a. employs a \<longrightarrow> direct a)"
  using a_human_soul_cannot_immediately_reform_extrinsic_matter[where soul=soul and god=god and bodilyComposite=composite and immediatelyForms=direct, OF assms(1-3)] assms(4) by blast

lemma the_power_gregory_ascribes_to_the_children_of_god_has_the_same_gift_character_as_their_adoptive_sonship:
  fixes peter :: "'agent"
    and event :: "'sign"
    and adopted :: "'agent \<Rightarrow> bool"
    and byGift byNature :: "'agent \<Rightarrow> 'sign \<Rightarrow> bool"
  assumes "adopted peter"
    "byGift peter event"
    "\<not> byNature peter event"
  shows "(adopted peter \<and> byGift peter event \<and> \<not> byNature peter event) \<and> \<not> (\<forall> x e. adopted x \<longrightarrow> byGift x e \<longrightarrow> byNature x e)"
  using assms by blast

lemma a_bodily_intermediate_in_the_historical_account_of_a_look_blocks_the_inference_to_direct_control_of_external_matter:
  fixes imagination organism medium recipient :: "'cause"
    and affects :: "'cause \<Rightarrow> 'cause \<Rightarrow> bool"
  assumes "affects imagination organism"
    "affects organism medium"
    "affects medium recipient"
    "\<not> affects imagination recipient"
  shows "(\<exists> x y. affects imagination x \<and> affects x y \<and> affects y recipient) \<and> \<not> (\<forall> x y z w. affects x y \<longrightarrow> affects y z \<longrightarrow> affects z w \<longrightarrow> affects x w)"
  using assms by blast

lemma the_organic_seat_of_sensitive_appetite_limits_the_direct_bodily_concomitant_of_a_human_apprehension:
  fixes own external :: "'body"
    and united reacts changesThrough :: "'body \<Rightarrow> bool"
  assumes "united own \<and> reacts own"
    "\<not> united external"
    "\<forall> b. reacts b \<longrightarrow> united b"
    "changesThrough external"
  shows "(reacts own \<and> \<not> reacts external \<and> changesThrough external) \<and> \<not> (\<forall> b. changesThrough b \<longrightarrow> reacts b)"
  using assms by blast

end
