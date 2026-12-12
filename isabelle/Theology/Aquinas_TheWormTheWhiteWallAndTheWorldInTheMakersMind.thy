theory Aquinas_TheWormTheWhiteWallAndTheWorldInTheMakersMind
  imports Aquinas_TheEqualEggsTheMirrorAndTheLivingImage
begin

lemma a_likeness_received_according_to_capacity_does_not_give_every_effect_the_same_grade_of_resemblance:
  fixes mind stone :: "'effect"
    and likeness intellectual properImage :: "'effect \<Rightarrow> bool"
  assumes "likeness mind \<and> likeness stone"
    "intellectual mind \<and> \<not> intellectual stone"
    "\<forall> x. properImage x \<longrightarrow> intellectual x"
  shows "(likeness stone \<and> \<not> properImage stone) \<and> \<not> (\<forall> x. likeness x \<longrightarrow> properImage x)"
  using assms by blast

lemma having_the_strongest_resemblance_in_causal_reach_does_not_imply_having_the_strongest_resemblance_in_intellectual_nature:
  fixes ray mind :: "'thing"
    and reach understanding :: "'thing \<Rightarrow> nat"
  assumes "reach mind < reach ray"
    "understanding ray < understanding mind"
  shows "\<not> (\<forall> x y. reach x < reach y \<longrightarrow> understanding x \<le> understanding y)"
  using assms by (metis not_less)

lemma the_goodness_of_the_created_whole_need_not_be_a_maximum_of_each_perfection_found_in_its_parts:
  fixes cosmos human :: "'subject"
    and rangeOfGoods closeness :: "'subject \<Rightarrow> nat"
  assumes "rangeOfGoods human < rangeOfGoods cosmos"
    "closeness cosmos < closeness human"
  shows "\<not> (\<forall> x y. rangeOfGoods x < rangeOfGoods y \<longrightarrow> closeness x \<le> closeness y)"
  using assms by (metis not_less)

lemma the_world_fashioned_after_a_pattern_in_the_divine_mind_need_not_itself_be_a_mind:
  fixes world :: "'work"
    and model :: "'pattern"
    and conceived :: "'pattern \<Rightarrow> bool"
    and realizes :: "'work \<Rightarrow> 'pattern \<Rightarrow> bool"
    and thinks :: "'work \<Rightarrow> bool"
  assumes "conceived model \<and> realizes world model"
    "\<not> thinks world"
  shows "(\<exists> p. conceived p \<and> realizes world p) \<and> \<not> (\<forall> w p. conceived p \<longrightarrow> realizes w p \<longrightarrow> thinks w)"
  using assms by blast

lemma augustines_reason_for_setting_humans_above_beasts_requires_a_mind_and_excludes_a_merely_living_subject_from_the_intellectual_image:
  fixes animal :: "'being"
    and alive perceives understands image :: "'being \<Rightarrow> bool"
  assumes "alive animal"
    "perceives animal"
    "\<not> understands animal"
    "\<forall> x. image x \<longrightarrow> understands x"
  shows "(alive animal \<and> perceives animal \<and> \<not> image animal) \<and> \<not> (\<forall> x. perceives x \<longrightarrow> image x)"
  using being_and_life_alone_do_not_constitute_the_divine_image[where plant=animal and lives=alive and intellectual=understands and image=image, OF assms(1,3,4)] assms(2) by blast

lemma a_derivative_white_patch_and_a_bronze_portrait_distinguish_a_shared_accident_from_a_representative_figure:
  fixes patch portrait original :: "'thing"
    and color specific figure derived image :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "color patch original \<and> derived patch original \<and> \<not> specific patch original \<and> \<not> figure patch original"
    "figure portrait original \<and> derived portrait original"
    "\<forall> x y. image x y \<longleftrightarrow> derived x y \<and> (specific x y \<or> figure x y)"
  shows "(\<not> image patch original \<and> image portrait original) \<and> patch \<noteq> portrait \<and> \<not> (\<forall> x y. color x y \<longrightarrow> derived x y \<longrightarrow> image x y)"
  using color_copied_onto_a_wall_fails_the_specific_likeness_required_for_a_portrait[where patch=patch and drawing=portrait and animal=original and color=color and specific=specific and figure=figure and fromModel=derived and image=image, OF assms] by metis

lemma three_nested_grades_of_resemblance_leave_intellectual_life_as_a_stricter_condition_than_being_or_living:
  fixes stone plant mind :: "'being"
    and existsInWorld lives understands :: "'being \<Rightarrow> bool"
  assumes "\<forall> x. understands x \<longrightarrow> lives x"
    "\<forall> x. lives x \<longrightarrow> existsInWorld x"
    "existsInWorld stone \<and> \<not> lives stone"
    "lives plant \<and> \<not> understands plant"
    "understands mind"
  shows "(existsInWorld mind \<and> lives mind \<and> understands mind) \<and> \<not> (\<forall> x. existsInWorld x \<longrightarrow> lives x) \<and> \<not> (\<forall> x. lives x \<longrightarrow> understands x)"
  using assms by blast

lemma a_likeness_derived_from_god_is_a_broader_condition_than_the_proper_image_which_requires_intellectual_nature:
  fixes stone human :: "'being"
    and derives thinks broad narrow :: "'being \<Rightarrow> bool"
  assumes "derives stone \<and> derives human"
    "\<not> thinks stone \<and> thinks human"
    "\<forall> x. broad x \<longleftrightarrow> derives x"
    "\<forall> x. narrow x \<longleftrightarrow> derives x \<and> thinks x"
  shows "(broad stone \<and> \<not> narrow stone) \<and> narrow human \<and> (\<forall> x. narrow x \<longrightarrow> broad x) \<and> \<not> (\<forall> x. broad x \<longrightarrow> narrow x)"
  using assms by blast

lemma affirming_the_likeness_available_to_an_effect_does_not_make_the_limit_of_its_capacity_disappear:
  fixes received capacity threshold :: "nat"
  assumes "received = capacity"
    "capacity < threshold"
  shows "received < threshold \<and> \<not> threshold \<le> received"
  using assms by arith

lemma equalizing_the_range_of_a_causal_comparison_does_not_identify_the_faculty_that_produces_the_effect:
  fixes sun knowing :: "'agent"
    and recipient :: "'recipient"
    and benefits :: "'agent \<Rightarrow> 'recipient \<Rightarrow> bool"
    and understands :: "'agent \<Rightarrow> bool"
  assumes "benefits sun recipient \<and> benefits knowing recipient"
    "\<not> understands sun \<and> understands knowing"
  shows "(benefits sun recipient \<and> benefits knowing recipient) \<and> \<not> (\<forall> x y r. benefits x r \<longrightarrow> benefits y r \<longrightarrow> (understands x \<longleftrightarrow> understands y))"
  using assms by blast

lemma an_image_located_in_one_part_of_the_universe_can_be_attributed_to_the_whole_under_that_qualification:
  fixes human stone :: "'part"
    and inWorld image :: "'part \<Rightarrow> bool"
  assumes "inWorld human \<and> image human"
    "inWorld stone \<and> \<not> image stone"
  shows "(\<exists> p. inWorld p \<and> image p) \<and> (\<exists> p. inWorld p \<and> \<not> image p) \<and> \<not> (\<forall> p. inWorld p \<longrightarrow> image p)"
  using assms by blast

lemma every_creature_may_follow_an_exemplar_in_the_makers_mind_while_only_some_share_the_relevant_intellectual_perfection:
  fixes rock human :: "'being"
    and plan :: "'being \<Rightarrow> 'pattern"
    and realizes :: "'being \<Rightarrow> 'pattern \<Rightarrow> bool"
    and thinks proper :: "'being \<Rightarrow> bool"
  assumes "\<forall> x. realizes x (plan x)"
    "\<not> thinks rock \<and> thinks human"
    "\<forall> x. proper x \<longleftrightarrow> thinks x"
  shows "(realizes rock (plan rock) \<and> \<not> proper rock) \<and> (realizes human (plan human) \<and> proper human) \<and> \<not> (\<forall> x. realizes x (plan x) \<longrightarrow> proper x)"
  using assms by blast

end
