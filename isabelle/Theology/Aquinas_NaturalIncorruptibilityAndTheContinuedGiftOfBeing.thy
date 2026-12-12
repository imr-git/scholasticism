theory Aquinas_NaturalIncorruptibilityAndTheContinuedGiftOfBeing
  imports Aquinas_TheSpeciesAndTheIndividualInASeparateSubstance Lombard_Simplicity_Arguments
begin

lemma immortality_received_as_a_gift_excludes_natural_incorruptibility_only_with_an_exclusive_sense_of_gift:
  fixes angel :: "'kind"
    and gift intrinsicallyCorruptible naturallyIncorruptible :: "'kind \<Rightarrow> bool"
  assumes "gift angel"
    "\<forall> x. gift x \<longrightarrow> intrinsicallyCorruptible x"
    "\<forall> x. intrinsicallyCorruptible x \<longrightarrow> \<not> naturallyIncorruptible x"
  shows "intrinsicallyCorruptible angel \<and> \<not> naturallyIncorruptible angel"
  using assms by blast

lemma the_demiurges_speech_supports_natural_dissolubility_of_an_angel_only_if_the_angel_belongs_to_its_addressees:
  fixes angel :: "'kind"
    and addressed dissoluble preserved :: "'kind \<Rightarrow> bool"
  assumes "addressed angel"
    "\<forall> x. addressed x \<longrightarrow> dissoluble x \<and> preserved x"
  shows "(dissoluble angel \<and> preserved angel) \<and> \<not> (\<forall> x. preserved x \<longrightarrow> \<not> dissoluble x)"
  using assms by blast

lemma ceasing_without_conservation_implies_intrinsic_corruptibility_only_under_a_further_rule:
  fixes angel :: "'kind"
    and created wouldLapse corruptible :: "'kind \<Rightarrow> bool"
  assumes "created angel"
    "\<forall> x. created x \<longrightarrow> wouldLapse x"
    "\<forall> x. wouldLapse x \<longrightarrow> corruptible x"
  shows "wouldLapse angel \<and> corruptible angel"
  using assms by blast

lemma the_indefectible_life_of_the_first_minds_in_dionysius_is_received_from_the_good:
  fixes angel :: "'kind"
    and intellectual receivesLife diesNaturally :: "'kind \<Rightarrow> bool"
  assumes "intellectual angel"
    "\<forall> x. intellectual x \<longrightarrow> receivesLife x \<and> \<not> diesNaturally x"
  shows "(receivesLife angel \<and> \<not> diesNaturally angel) \<and> \<not> (\<forall> x. receivesLife x \<longrightarrow> diesNaturally x)"
  using assms by blast

lemma the_circle_keeps_roundness_as_a_circle_while_the_bronze_can_survive_the_loss_of_its_round_shape:
  fixes earlier later :: "'kind"
    and bronze circle round :: "'kind \<Rightarrow> bool"
  assumes "bronze earlier \<and> circle earlier"
    "bronze later \<and> \<not> round later"
    "\<forall> t. circle t \<longrightarrow> round t"
  shows "((bronze earlier \<and> round earlier) \<and> (bronze later \<and> \<not> circle later)) \<and> earlier \<noteq> later"
  using assms by metis

lemma a_subsistent_angelic_form_has_no_material_subject_from_which_its_form_could_be_separated:
  fixes spirit :: "'kind"
    and angel corruptible losesForm material dependent :: "'kind \<Rightarrow> bool"
  assumes "angel spirit"
    "dependent spirit"
    "\<forall> x. corruptible x \<longrightarrow> losesForm x"
    "\<forall> x. losesForm x \<longrightarrow> material x"
    "\<forall> x. angel x \<longrightarrow> \<not> material x"
  shows "(dependent spirit \<and> \<not> corruptible spirit) \<and> \<not> (\<forall> x. dependent x \<longrightarrow> corruptible x)"
  using a_subsisting_form_is_naturally_incorruptible[where angel=angel and corruptible=corruptible and losesForm=losesForm and material=material] assms by blast

lemma the_timelessness_of_an_intelligible_object_supports_the_sign_from_operation_only_with_a_bridge_to_the_agents_mode_of_being:
  fixes mind :: "'person"
    and truth :: "'kind"
    and timeless :: "'kind \<Rightarrow> bool"
    and apprehends aboveTimeInAct :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intrinsicDecay :: "'person \<Rightarrow> bool"
  assumes "timeless truth"
    "apprehends mind truth"
    "\<forall> x q. timeless q \<longrightarrow> apprehends x q \<longrightarrow> aboveTimeInAct x q"
    "\<forall> x q. aboveTimeInAct x q \<longrightarrow> \<not> intrinsicDecay x"
  shows "aboveTimeInAct mind truth \<and> \<not> intrinsicDecay mind"
  using assms by blast

lemma preservation_of_life_during_a_change_of_moral_state_distinguishes_enduring_life_from_perfect_immutability:
  fixes soul :: "'kind"
    and livesOn changesAffection perfectlyImmutable :: "'kind \<Rightarrow> bool"
  assumes "livesOn soul"
    "changesAffection soul"
    "\<forall> x. perfectlyImmutable x \<longrightarrow> \<not> changesAffection x"
  shows "(\<exists> x. livesOn x \<and> \<not> perfectlyImmutable x) \<and> \<not> (\<forall> x. livesOn x \<longrightarrow> perfectlyImmutable x)"
  using an_immortal_soul_in_one_sense_can_still_change_in_affection[where soul=soul and livesOn=livesOn and variesInAffection=changesAffection and strictlyImmortal=perfectlyImmutable] assms by blast

lemma a_heavenly_body_preserved_by_the_creators_will_does_not_establish_intrinsic_dissolubility_of_an_angel:
  fixes star other angel :: "'kind"
    and addressed revolving christsAngel :: "'kind \<Rightarrow> bool"
  assumes "addressed star \<and> revolving star"
    "addressed other \<and> \<not> revolving other"
    "christsAngel angel \<and> \<not> revolving angel"
    "\<not> christsAngel star"
  shows "(star \<noteq> other \<and> star \<noteq> angel) \<and> (\<not> (\<forall> x. addressed x \<longrightarrow> revolving x) \<and> \<not> (\<forall> x. addressed x \<longrightarrow> christsAngel x))"
  using assms by metis

lemma dependence_on_continued_causation_and_the_absence_of_an_internal_principle_of_dissolution_are_compatible:
  fixes angel :: "'person"
    and sustained existsAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and contrary materialPotency intrinsicallyCorruptible :: "'person \<Rightarrow> bool"
  assumes "\<forall> t. existsAt angel t \<longrightarrow> sustained angel t"
    "\<not> contrary angel \<and> \<not> materialPotency angel"
    "\<forall> x. intrinsicallyCorruptible x \<longrightarrow> contrary x \<or> materialPotency x"
  shows "(\<forall> t. \<not> sustained angel t \<longrightarrow> \<not> existsAt angel t) \<and> \<not> intrinsicallyCorruptible angel"
  using assms by blast

end
