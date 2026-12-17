theory Aquinas_TheCorruptionOfACompositeAndTheContinuedLifeOfItsForm
  imports Aquinas_MaterialConstitutionAndTheReceptivityOfIntellect
begin

lemma shared_bodily_generation_breath_and_death_support_a_common_fate_of_souls_only_under_an_extension_from_body_to_soul:
  fixes human beast :: "'kind"
    and fromEarth breathes mortalSoul :: "'kind \<Rightarrow> bool"
  assumes "fromEarth human \<and> fromEarth beast"
    "breathes human \<and> breathes beast"
    "mortalSoul beast"
    "\<forall> x y. fromEarth x \<longrightarrow> fromEarth y \<longrightarrow> breathes x \<longrightarrow> breathes y \<longrightarrow> mortalSoul x \<longrightarrow> mortalSoul y"
  shows "mortalSoul human \<and> mortalSoul beast"
  using assms by blast

lemma creation_from_nothing_yields_a_future_of_nonexistence_only_if_origin_settles_the_end_and_the_possibility_is_realized:
  fixes body soul :: "'kind"
    and fromNothing canCease willCease :: "'kind \<Rightarrow> bool"
  assumes "fromNothing body \<and> fromNothing soul"
    "\<forall> x. fromNothing x \<longrightarrow> canCease x"
    "\<forall> x. canCease x \<longrightarrow> willCease x"
  shows "(canCease body \<and> canCease soul) \<and> willCease body \<and> willCease soul"
  using assms by blast

lemma postmortem_thought_would_be_impossible_if_every_proper_act_still_required_a_bodily_image:
  fixes separated :: "'kind"
    and hasBody hasImage understands existsAt :: "'kind \<Rightarrow> bool"
  assumes "\<not> hasBody separated"
    "\<forall> t. hasImage t \<longrightarrow> hasBody t"
    "\<forall> t. understands t \<longrightarrow> hasImage t"
    "\<forall> t. existsAt t \<longrightarrow> understands t"
  shows "\<not> understands separated \<and> \<not> existsAt separated"
  using assms by blast

lemma dionysiuss_distribution_of_life_from_the_good_distinguishes_the_indestructible_life_of_souls_from_an_animals_share_in_life:
  fixes human brute :: "'kind"
    and livesFromGood intellectual dies :: "'kind \<Rightarrow> bool"
  assumes "livesFromGood human \<and> intellectual human"
    "\<forall> x. intellectual x \<longrightarrow> \<not> dies x"
    "livesFromGood brute \<and> dies brute"
  shows "((livesFromGood human \<and> \<not> dies human) \<and> (livesFromGood brute \<and> dies brute)) \<and> \<not> (\<forall> x. livesFromGood x \<longrightarrow> \<not> dies x)"
  using assms by blast

lemma a_subsistent_principle_of_understanding_cannot_perish_merely_through_the_death_of_another_subject:
  fixes soul :: "'person"
    and bodily byOrgan ownAct subsists perishesIncidentally :: "'person \<Rightarrow> bool"
    and canKnow :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. canKnow soul x"
    "\<forall> p. bodily p \<or> byOrgan p \<longrightarrow> (\<exists> x. \<not> canKnow p x)"
    "\<forall> p. \<not> byOrgan p \<longrightarrow> ownAct p"
    "\<forall> p. ownAct p \<longrightarrow> subsists p"
    "\<forall> p. perishesIncidentally p \<longrightarrow> \<not> subsists p"
  shows "(ownAct soul \<and> subsists soul) \<and> \<not> perishesIncidentally soul"
  proof -
  note h = the_way_of_operating_supports_subsistence_when_intellect_has_an_act_which_the_body_does_not_share_as_its_organ[where mind=soul and bodily=bodily and byOrgan=byOrgan and ownAct=ownAct and subsists=subsists and canKnow=canKnow, OF assms(1-4)]
  show ?thesis using h assms(5) by blast
qed

lemma the_direct_corruption_of_a_subsisting_form_would_require_a_recipient_from_which_the_form_could_be_separated:
  fixes soul :: "'kind"
    and subsistentForm corruptible losesForm material dependent :: "'kind \<Rightarrow> bool"
  assumes "subsistentForm soul"
    "dependent soul"
    "\<forall> x. corruptible x \<longrightarrow> losesForm x"
    "\<forall> x. losesForm x \<longrightarrow> material x"
    "\<forall> x. subsistentForm x \<longrightarrow> \<not> material x"
  shows "(dependent soul \<and> \<not> corruptible soul) \<and> \<not> (\<forall> x. dependent x \<longrightarrow> corruptible x)"
  using a_subsistent_angelic_form_has_no_material_subject_from_which_its_form_could_be_separated[where spirit=soul and angel=subsistentForm and corruptible=corruptible and losesForm=losesForm and material=material and dependent=dependent, OF assms] .

lemma one_science_can_receive_the_accounts_of_opposites_together_even_if_the_opposed_qualities_cannot_be_present_together_bodily:
  fixes intellect :: "'person"
    and hot cold :: "'kind"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and expels :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and corruptible :: "'person \<Rightarrow> bool"
  assumes "knows intellect hot \<and> knows intellect cold"
    "\<forall> x y. expels x y \<longrightarrow> \<not> (knows intellect x \<and> knows intellect y)"
    "corruptible intellect \<longrightarrow> (\<exists> x y. knows intellect x \<and> knows intellect y \<and> expels x y)"
  shows "\<not> expels hot cold \<and> \<not> corruptible intellect"
  using assms by blast

lemma the_sign_from_the_desire_to_remain_depends_on_understanding_being_across_all_times_and_on_natural_desire_reaching_its_object:
  fixes soul :: "'person"
    and graspsBeing desiresBeing lives :: "'person \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<forall> t. graspsBeing soul t"
    "(\<forall> t. graspsBeing soul t) \<longrightarrow> (\<forall> t. desiresBeing soul t)"
    "\<forall> p. (\<forall> t. desiresBeing p t) \<longrightarrow> (\<forall> t. lives p t)"
  shows "(\<forall> t. desiresBeing soul t) \<and> \<not> (\<exists> t. \<not> lives soul t)"
  using assms by blast

lemma agreement_in_earthly_origin_breath_and_bodily_death_is_consistent_with_different_origins_and_destinies_for_the_souls:
  fixes human brute :: "'kind"
    and earthlyBody breathes bodilyDeath intelligent livingSoul :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. earthlyBody x \<and> breathes x \<and> bodilyDeath x"
    "intelligent human \<and> \<not> intelligent brute"
    "\<forall> x. livingSoul x \<longleftrightarrow> intelligent x"
  shows "((bodilyDeath human \<and> bodilyDeath brute) \<and> (livingSoul human \<and> \<not> livingSoul brute)) \<and> \<not> (\<forall> x y. breathes x \<longrightarrow> breathes y \<longrightarrow> (livingSoul x \<longleftrightarrow> livingSoul y))"
  using assms by blast

lemma the_speakers_explicitly_introduced_in_wisdom_are_a_model_for_aquinass_inference_about_the_voice_in_ecclesiastes:
  fixes earlier closing :: "'kind"
    and reported adopted deniesReturn affirmsReturn :: "'kind \<Rightarrow> bool"
  assumes "reported earlier \<and> deniesReturn earlier"
    "adopted closing \<and> affirmsReturn closing"
    "\<forall> x y. deniesReturn x \<longrightarrow> affirmsReturn y \<longrightarrow> adopted y \<longrightarrow> \<not> adopted x"
  shows "(reported earlier \<and> \<not> adopted earlier) \<and> adopted closing \<and> earlier \<noteq> closing"
  using assms by metis

lemma a_creator_can_withhold_conservation_even_when_the_creature_has_no_internal_disposition_to_dissolve:
  fixes soul :: "'person"
    and sustained existsAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and contrary materialPotency intrinsicallyCorruptible :: "'person \<Rightarrow> bool"
  assumes "\<forall> t. existsAt soul t \<longrightarrow> sustained soul t"
    "\<not> contrary soul \<and> \<not> materialPotency soul"
    "\<forall> x. intrinsicallyCorruptible x \<longrightarrow> contrary x \<or> materialPotency x"
  shows "(\<forall> t. \<not> sustained soul t \<longrightarrow> \<not> existsAt soul t) \<and> \<not> intrinsicallyCorruptible soul"
  using dependence_on_continued_causation_and_the_absence_of_an_internal_principle_of_dissolution_are_compatible[where angel=soul and sustained=sustained and existsAt=existsAt and contrary=contrary and materialPotency=materialPotency and intrinsicallyCorruptible=intrinsicallyCorruptible, OF assms] .

lemma the_image_requirement_for_thought_in_union_is_compatible_with_a_different_mode_of_thinking_after_separation:
  fixes joined separated :: "'kind"
    and embodied thinks usesImage :: "'kind \<Rightarrow> bool"
  assumes "embodied joined \<and> thinks joined"
    "\<forall> t. embodied t \<longrightarrow> thinks t \<longrightarrow> usesImage t"
    "thinks separated \<and> \<not> usesImage separated"
  shows "((thinks joined \<and> usesImage joined) \<and> (thinks separated \<and> \<not> usesImage separated)) \<and> \<not> (\<forall> t. thinks t \<longrightarrow> usesImage t)"
  using assms by blast

end
