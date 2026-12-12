theory Visible_Signs_And_The_Prototype_Of_Religious_Honor_Disputed
  imports Time_Of_A_Sign_And_Proportion_To_The_End_Of_Worship_Disputed Idolatry_And_Honor Worship_And_Mediation
begin

lemma a_difference_between_unbelief_and_its_outward_profession_prevents_transfer_of_every_classification:
  fixes manifestsUnbelief strictlyOpinion outwardCult :: "'a \<Rightarrow> bool"
    and ritual :: "'a"
  assumes "manifestsUnbelief ritual"
    "outwardCult ritual"
    "\<forall> a. outwardCult a \<longrightarrow> \<not> strictlyOpinion a"
  shows "\<exists> a. manifestsUnbelief a \<and> \<not> strictlyOpinion a"
  using assms by blast

lemma a_single_name_for_the_act_of_worship_does_not_yet_classify_it_as_an_act_of_virtue:
  fixes performsCult properlyDirected :: "'a \<Rightarrow> bool"
    and misdirected :: "'a"
  assumes "performsCult misdirected"
    "\<not> properlyDirected misdirected"
  shows "\<not> (\<forall> a. performsCult a \<longrightarrow> properlyDirected a)"
  using assms by blast

lemma the_inference_from_an_idols_nothingness_to_no_action_requires_an_equivocation_about_what_exists:
  fixes receivesAnActOfCult possessesDivinity :: "'p \<Rightarrow> bool"
    and imageObject :: "'p"
  assumes "receivesAnActOfCult imageObject"
    "\<not> possessesDivinity imageObject"
  shows "\<exists> p. receivesAnActOfCult p \<and> \<not> possessesDivinity p"
  using assms by blast

lemma divine_honor_given_to_a_creature_does_not_require_the_presence_of_a_material_image:
  fixes worshipsCreature usesImage :: "'a \<Rightarrow> bool"
    and directWorship :: "'a"
  assumes "worshipsCreature directWorship"
    "\<not> usesImage directWorship"
  shows "\<not> (\<forall> a. worshipsCreature a \<longrightarrow> usesImage a)"
  using assms by blast

lemma pauls_description_of_athens_supports_a_common_instance_of_the_two_terms_in_acts:
  fixes idolatrous superstitious :: "'a \<Rightarrow> bool"
    and athenianPractice :: "'a"
  assumes "idolatrous athenianPractice"
    "superstitious athenianPractice"
  shows "\<exists> a. idolatrous a \<and> superstitious a"
  using assms by blast

lemma an_exterior_profession_of_unbelief_and_an_interior_false_opinion_can_have_distinct_moral_descriptions:
  fixes outwardProfession falseOpinion :: "'a \<Rightarrow> bool"
    and performance assent :: "'a"
  assumes "outwardProfession performance"
    "\<not> falseOpinion performance"
    "falseOpinion assent"
  shows "(\<exists> a. outwardProfession a \<and> \<not> falseOpinion a) \<and> performance \<noteq> assent"
  using assms by auto

lemma tribute_to_a_pretender_can_be_a_payment_without_being_a_payment_to_the_right_ruler:
  fixes receivedTribute entitledToTribute :: "'p \<Rightarrow> bool"
    and pretender :: "'p"
  assumes "receivedTribute pretender"
    "\<not> entitledToTribute pretender"
  shows "\<not> (\<forall> p. receivedTribute p \<longrightarrow> entitledToTribute p)"
  using assms by blast

lemma the_denial_of_divine_power_in_the_figure_is_compatible_with_its_material_existence:
  fixes materiallyExists bearsDivinePower :: "'p \<Rightarrow> bool"
    and figure :: "'p"
  assumes "materiallyExists figure"
    "\<not> bearsDivinePower figure"
  shows "\<not> (\<forall> p. materiallyExists p \<longrightarrow> bearsDivinePower p)"
  using assms by blast

lemma a_name_drawn_from_habitual_use_of_an_image_can_extend_to_worship_without_one:
  fixes creatureCult calledIdolatry usesVisibleImage :: "'a \<Rightarrow> bool"
    and directCult :: "'a"
  assumes "creatureCult directCult"
    "\<not> usesVisibleImage directCult"
    "\<forall> a. creatureCult a \<longrightarrow> calledIdolatry a"
  shows "\<exists> a. calledIdolatry a \<and> \<not> usesVisibleImage a"
  using assms by blast

lemma the_cherubim_in_exodus_establish_the_use_of_images_without_specifying_them_as_the_recipients_of_divine_worship:
  fixes authorizedImage intrinsicallyDueLatria :: "'i \<Rightarrow> bool"
    and cherub :: "'i"
  assumes "authorizedImage cherub"
    "\<not> intrinsicallyDueLatria cherub"
  shows "\<not> (\<forall> i. authorizedImage i \<longrightarrow> intrinsicallyDueLatria i)"
  using assms by blast

lemma the_premise_that_superiors_deserve_reverence_leaves_the_kind_of_reverence_undetermined:
  fixes superior dueLatria :: "'p \<Rightarrow> bool"
    and saint god :: "'p"
  assumes "superior saint"
    "saint \<noteq> god"
    "\<forall> p. dueLatria p \<longrightarrow> p = god"
  shows "\<not> (\<forall> p. superior p \<longrightarrow> dueLatria p)"
  using assms by (rule superiority_over_someone_does_not_establish_a_claim_to_divine_worship)

lemma the_objection_from_interior_faith_needs_the_outward_act_to_be_morally_indifferent_as_a_sign:
  fixes retainsInwardFaith enactsContrarySign :: "'a \<Rightarrow> bool"
    and dissemblingAct :: "'a"
  assumes "retainsInwardFaith dissemblingAct"
    "enactsContrarySign dissemblingAct"
  shows "\<not> (\<forall> a. retainsInwardFaith a \<longrightarrow> \<not> enactsContrarySign a)"
  using assms by blast

lemma the_gloss_on_exodus_distinguishes_an_outward_and_an_inward_object_of_the_prohibition:
  fixes outwardAdoration inwardCult forbidden :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. outwardAdoration a \<longrightarrow> forbidden a"
    "\<forall> a. inwardCult a \<longrightarrow> forbidden a"
  shows "\<forall> a. outwardAdoration a \<or> inwardCult a \<longrightarrow> forbidden a"
  using assms by blast

lemma the_image_of_christ_receives_relative_honor_by_reference_to_the_person_it_represents:
  fixes image :: "'i"
    and christ :: "'p"
    and represents :: "'i \<Rightarrow> 'p"
    and latria :: "'p \<Rightarrow> bool"
    and relative intrinsic :: "'i \<Rightarrow> bool"
  assumes "represents image = christ"
    "latria christ"
    "\<forall> i. relative i \<longleftrightarrow> latria (represents i)"
    "\<not> intrinsic image"
  shows "relative image \<and> \<not> intrinsic image"
  by (rule relative_honour_of_an_image_follows_its_prototype[where represents=represents and christ=christ and latria=latria]) (use assms in auto)+

end
