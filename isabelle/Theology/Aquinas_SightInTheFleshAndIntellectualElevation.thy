theory Aquinas_SightInTheFleshAndIntellectualElevation
  imports Aquinas_VisionComprehensionAndLikeness
begin

lemma the_bodily_reading_of_jobs_two_sayings_requires_both_an_organ_and_its_object:
  fixes promise confession :: "'kind"
    and inFlesh saysEye bodily :: "'kind \<Rightarrow> bool"
  assumes "inFlesh promise \<and> saysEye confession"
    "\<forall> k. inFlesh k \<longrightarrow> bodily k"
    "\<forall> k. saysEye k \<longrightarrow> bodily k"
  shows "bodily promise \<and> bodily confession"
  using assms by auto

lemma augustines_conditional_yields_the_objection_only_if_the_new_eye_already_has_the_proposed_power:
  fixes eye :: "'kind"
    and seesIncorporeal canBeRaised :: "'kind \<Rightarrow> bool"
  assumes "seesIncorporeal eye"
    "\<forall> f. seesIncorporeal f \<longrightarrow> canBeRaised f"
  shows "\<exists> f. seesIncorporeal f \<and> canBeRaised f"
  using assms by auto

lemma inferring_an_original_sensation_of_god_from_isaiahs_image_requires_identity_of_its_intended_object:
  fixes image god :: "'kind"
    and signifies receivedFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and sensed :: "'kind \<Rightarrow> bool"
  assumes "signifies image god"
    "\<exists> x. receivedFrom image x \<and> sensed x"
    "\<forall> x. receivedFrom image x \<longrightarrow> signifies image god \<longrightarrow> x = god"
  shows "sensed god"
  using assms by auto

lemma augustines_letter_to_paulina_excludes_the_bodily_mode_even_in_the_angelic_life:
  fixes futureVision :: "'kind"
    and accordingToBody ordinaryVisibleMode :: "'kind \<Rightarrow> bool"
  assumes "\<not> ordinaryVisibleMode futureVision"
    "\<forall> k. accordingToBody k \<longrightarrow> ordinaryVisibleMode k"
  shows "\<not> accordingToBody futureVision"
  using assms by auto

lemma the_organ_argument_applies_to_imagination_as_well_as_to_external_sight:
  fixes god :: "'kind"
    and eye imagination :: "'person"
    and sensitive organic :: "'person \<Rightarrow> bool"
    and sees :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and bodily :: "'kind \<Rightarrow> bool"
  assumes "sensitive eye \<and> sensitive imagination"
    "\<forall> f. sensitive f \<longrightarrow> organic f"
    "\<forall> f x. organic f \<longrightarrow> sees f x \<longrightarrow> bodily x"
    "\<not> bodily god"
  shows "\<not> sees eye god \<and> \<not> sees imagination god"
  using bodily_sense_cannot_see_incorporeal_essence[OF assms(2,3,4)] assms(1) by blast

lemma job_can_speak_of_the_resurrected_knower_in_the_flesh_and_of_the_eye_of_the_heart:
  fixes job :: "'person"
    and embodied inwardVision usesEye :: "'person \<Rightarrow> bool"
  assumes "embodied job"
    "inwardVision job"
    "\<forall> p. inwardVision p \<longrightarrow> \<not> usesEye p"
  shows "(\<exists> p. embodied p \<and> inwardVision p) \<and> \<not> (\<forall> p. embodied p \<longrightarrow> usesEye p)"
  using assms by auto

lemma seeing_a_renewed_body_can_make_its_governor_immediately_recognizable_to_another_power:
  fixes body :: "'kind"
    and seen manifestGovernance :: "'kind \<Rightarrow> bool"
    and intellectIsClear :: "bool"
    and recognizesGovernor :: "'kind \<Rightarrow> bool"
  assumes "seen body"
    "manifestGovernance body"
    "intellectIsClear"
    "\<forall> k. seen k \<longrightarrow> manifestGovernance k \<longrightarrow> intellectIsClear \<longrightarrow> recognizesGovernor k"
  shows "\<exists> k. seen k \<and> recognizesGovernor k"
  using assms by auto

lemma an_image_in_a_prophet_can_signify_one_other_than_the_sensible_form_it_presents:
  fixes image god :: "'kind"
    and seenInImagination :: "'kind \<Rightarrow> bool"
    and signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "seenInImagination image"
    "signifies image god"
    "image \<noteq> god"
  shows "\<exists> x. seenInImagination x \<and> signifies x god \<and> x \<noteq> god"
  using assms by auto

lemma the_mirror_argument_requires_an_angelic_self_image_to_present_its_exemplar_essentially:
  fixes angel god :: "'kind"
    and naturallyKnows :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and reflects :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "naturallyKnows angel angel"
    "reflects angel god"
    "\<forall> x y. naturallyKnows x x \<longrightarrow> reflects x y \<longrightarrow> naturallyKnows x y"
  shows "naturallyKnows angel god"
  using assms by auto

lemma the_angelic_perfection_objection_assumes_every_inaccessibility_would_be_a_defect_in_what_is_due:
  fixes god :: "'kind"
    and maximal accessible :: "'kind \<Rightarrow> bool"
    and privativeDefect :: "bool"
  assumes "maximal god"
    "\<forall> k. maximal k \<longrightarrow> \<not> accessible k \<longrightarrow> privativeDefect"
    "\<not> privativeDefect"
  shows "accessible god"
  using assms by auto

lemma the_objection_transfers_the_limit_of_material_sense_to_every_created_faculty:
  fixes intellect :: "'kind"
    and naturallyAccessible accessible :: "'kind \<Rightarrow> bool"
  assumes "accessible intellect"
    "\<forall> f. \<not> naturallyAccessible f \<longrightarrow> \<not> accessible f"
  shows "naturallyAccessible intellect"
  using assms by auto

lemma joining_pauls_gift_with_johns_account_of_eternal_life_places_vision_under_grace:
  fixes sees enjoysLife receivesGrace naturalAlone :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. sees p \<longrightarrow> enjoysLife p"
    "\<forall> p. enjoysLife p \<longrightarrow> receivesGrace p"
    "\<forall> p. sees p \<longrightarrow> receivesGrace p \<longrightarrow> \<not> naturalAlone p"
  shows "\<forall> p. sees p \<longrightarrow> receivesGrace p \<and> \<not> naturalAlone p"
  using assms by auto

lemma naturally_distinguishing_universal_form_from_individual_matter_separates_intellect_from_sense:
  fixes humanNature angel :: "'kind"
    and consideredUniversally existsInMatter subsistsImmaterially ownBeing :: "'kind \<Rightarrow> bool"
  assumes "consideredUniversally humanNature \<and> existsInMatter humanNature"
    "subsistsImmaterially angel \<and> \<not> ownBeing angel"
    "\<forall> k. existsInMatter k \<longrightarrow> \<not> ownBeing k"
  shows "\<not> (\<forall> k. consideredUniversally k \<longrightarrow> ownBeing k) \<and> \<not> (\<forall> k. subsistsImmaterially k \<longrightarrow> ownBeing k)"
  using assms by auto

lemma the_angelic_mirror_is_an_instance_of_the_limit_on_essential_vision_through_a_created_species:
  fixes mirror :: "'kind"
    and created represents finiteMode essentialThrough indicatesGod :: "'kind \<Rightarrow> bool"
  assumes "created mirror \<and> indicatesGod mirror"
    "\<forall> f. created f \<longrightarrow> finiteMode f"
    "\<forall> f. finiteMode f \<longrightarrow> \<not> represents f"
    "\<forall> f. essentialThrough f \<longrightarrow> represents f"
  shows "indicatesGod mirror \<and> \<not> essentialThrough mirror"
  using no_created_species_suffices_for_vision[OF assms(2,3,4)] assms(1) by blast

lemma the_angel_can_have_every_due_excellence_while_lacking_a_higher_one:
  fixes divineExcellence :: "'kind"
    and due has :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. due k \<longrightarrow> has k"
    "\<not> has divineExcellence"
  shows "(\<exists> k. \<not> has k \<and> \<not> due k) \<and> \<not> (\<exists> k. due k \<and> \<not> has k)"
  using assms by auto

lemma abstraction_supplies_a_distinction_between_the_intellect_and_an_organic_sense_in_the_elevation_argument:
  fixes eye human angel :: "'kind"
    and abstracts immaterial canBeElevated :: "'kind \<Rightarrow> bool"
  assumes "\<not> abstracts eye \<and> abstracts human \<and> abstracts angel"
    "\<forall> f. abstracts f \<longrightarrow> immaterial f"
    "\<forall> f. immaterial f \<longrightarrow> canBeElevated f"
  shows "canBeElevated human \<and> canBeElevated angel \<and> \<not> (\<forall> f. abstracts f)"
  using assms by auto

end
