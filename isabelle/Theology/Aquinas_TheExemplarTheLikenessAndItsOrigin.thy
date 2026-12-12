theory Aquinas_TheExemplarTheLikenessAndItsOrigin
  imports Aquinas_OneInteriorWordAndTheManyThingsItExpresses
begin

lemma the_single_exemplar_of_the_three_divine_persons_is_common_under_the_reading_taken_from_fulgentius:
  fixes speaker partner :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and invites sharesImage :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "invites speaker partner"
    "\<forall> p q. invites p q \<longrightarrow> p \<noteq> q"
    "sharesImage speaker partner"
    "\<forall> p q. sharesImage p q \<longrightarrow> nature p = nature q"
  shows "(speaker \<noteq> partner \<and> nature speaker = nature partner) \<and> \<not> (\<forall> p q. invites p q \<longrightarrow> nature p \<noteq> nature q)"
  using the_plural_utterance_and_the_shared_image_exclude_both_a_solitary_speaker_and_an_alien_partner[where speaker=speaker and partner=partner and nature=nature and invites=invites and joinsInOurImage=sharesImage, OF assms] by blast

lemma treating_hilarys_species_as_an_unqualified_essential_form_would_distribute_image_to_the_original:
  fixes son father :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and named :: "'person \<Rightarrow> bool"
    and form :: "'kind \<Rightarrow> bool"
  assumes "named son"
    "nature son = nature father"
    "\<forall> p. named p \<longleftrightarrow> form (nature p)"
  shows "named father \<and> (\<forall> x y. nature x = nature y \<longrightarrow> named x \<longrightarrow> named y)"
  using assms by metis

lemma requiring_every_act_of_imitation_to_be_temporally_later_would_exclude_a_coeternal_image:
  fixes son father :: "'kind"
    and image later :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x y. image x y \<longrightarrow> later x y"
    "\<not> later son father"
  shows "\<not> image son father"
  using assms by blast

lemma augustines_challenge_to_self_reference_distinguishes_the_images_bearer_from_its_original_without_dividing_nature:
  fixes son father :: "'person"
    and image :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'kind"
    and relative :: "'person \<Rightarrow> bool"
  assumes "image son father"
    "\<forall> p. \<not> image p p"
    "\<forall> x y. image x y \<longrightarrow> nature x = nature y"
    "\<forall> x y. image x y \<longrightarrow> relative x"
  shows "relative son \<and> son \<noteq> father \<and> nature son = nature father"
  using being_someones_image_presupposes_a_distinction_from_the_original_it_manifests[where son=son and father=father and imageOf=image and nature=nature, OF assms(1-3)] assms(1,4) by blast

lemma color_copied_onto_a_wall_fails_the_specific_likeness_required_for_a_portrait:
  fixes patch drawing animal :: "'kind"
    and color specific figure fromModel image :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "color patch animal \<and> fromModel patch animal \<and> \<not> specific patch animal \<and> \<not> figure patch animal"
    "figure drawing animal \<and> fromModel drawing animal"
    "\<forall> x y. image x y \<longleftrightarrow> fromModel x y \<and> (specific x y \<or> figure x y)"
  shows "(\<not> image patch animal \<and> image drawing animal) \<and> \<not> (\<forall> x y. color x y \<longrightarrow> fromModel x y \<longrightarrow> image x y)"
  using assms by blast

lemma augustines_equal_eggs_are_a_counterexample_to_inferring_image_from_equality_and_resemblance:
  fixes first second reflection person :: "'kind"
    and resembles derived image equal :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "resembles first second \<and> equal first second \<and> \<not> derived first second"
    "image reflection person \<and> \<not> equal reflection person"
    "\<forall> x y. image x y \<longleftrightarrow> resembles x y \<and> derived x y"
  shows "\<not> (\<forall> x y. equal x y \<longrightarrow> resembles x y \<longrightarrow> image x y) \<and> \<not> (\<forall> x y. image x y \<longrightarrow> equal x y)"
  using an_image_requires_likeness_with_origin[where image=image and resembles=resembles and derived=derived, OF assms(3)] assms(1,2) by blast

lemma a_divine_image_with_its_specific_likeness_received_from_another_marks_a_personal_origin:
  fixes son father :: "'person"
    and derived similar image :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and personal :: "'person \<Rightarrow> bool"
  assumes "derived son father"
    "similar son father"
    "\<forall> x y. image x y \<longleftrightarrow> derived x y \<and> similar x y"
    "\<forall> x y. derived x y \<longrightarrow> personal x"
    "\<forall> x. \<not> derived x x"
  shows "(image son father \<and> personal son) \<and> son \<noteq> father"
  using assms by metis

lemma reversing_the_relation_from_exemplar_to_image_changes_the_subject_that_derives_from_another:
  fixes human god :: "'person"
    and imageOf exemplarOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "imageOf human god"
    "\<forall> x y. exemplarOf x y \<longleftrightarrow> imageOf y x"
    "\<forall> x y. imageOf x y \<longrightarrow> \<not> imageOf y x"
  shows "(exemplarOf god human \<and> \<not> imageOf god human) \<and> \<not> (\<forall> x y. exemplarOf x y \<longrightarrow> imageOf x y)"
  using assms by blast

lemma the_same_form_received_in_one_direction_can_ground_a_relative_name_without_a_second_species:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and equal received :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "nature father = nature son"
    "\<forall> p q. nature p = nature q \<longrightarrow> equal p q"
    "received son father"
    "\<not> received father son"
  shows "(equal son father \<and> equal father son) \<and> \<not> (\<forall> p q. equal p q \<longrightarrow> received p q)"
  using the_images_received_equality_is_reciprocal_in_perfection_and_asymmetric_in_its_origin[where father=father and son=son and nature=nature and equalInPerfection=equal and receivesFrom=received, OF assms] by blast

lemma a_coeternal_likeness_received_from_another_suffices_to_refute_temporal_posteriority_as_a_condition_of_imitation:
  fixes son father :: "'person"
    and fromSource like later :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromSource son father"
    "like son father"
    "\<not> later son father"
  shows "(fromSource son father \<and> like son father) \<and> \<not> (\<forall> p q. fromSource p q \<longrightarrow> like p q \<longrightarrow> later p q)"
  using assms by blast

lemma the_image_title_and_the_word_title_follow_the_same_relational_rule_in_lombards_reception_of_augustine:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "imageOf son father"
    "\<forall> x. \<not> imageOf x x"
    "nature son = nature father"
  shows "son \<noteq> father \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> imageOf p father \<longrightarrow> imageOf q father)"
  using the_personal_term_word_is_not_distributed_with_the_essence[where father=father and son=son and word="%p. imageOf p father" and nature=nature] assms by metis

lemma augustines_sole_image_and_the_fathers_being_imaged_do_not_imply_a_second_personal_image:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "imageOf son father"
    "\<forall> i p. imageOf i p \<longrightarrow> i = son \<and> p = father"
    "father \<noteq> son"
    "nature son = nature father"
  shows "(\<exists> x. imageOf x father) \<and> \<not> (\<exists> original. imageOf father original) \<and> \<not> (\<forall> p. (\<exists> i. imageOf i p) \<longrightarrow> (\<exists> original. imageOf p original))"
  using the_fathers_being_the_original_of_the_image_does_not_make_him_a_second_image[where father=father and son=son and nature=nature and imageOf=imageOf, OF assms] by blast

lemma the_one_exemplar_for_all_three_persons_excludes_unequal_natures_under_fulgentiuss_explicit_condition:
  fixes father son spirit :: "'person"
    and model :: "'kind"
    and nature exemplar :: "'person \<Rightarrow> 'kind"
    and unequal :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
    "exemplar father = model \<and> exemplar son = model \<and> exemplar spirit = model"
    "\<forall> p q. unequal (nature p) (nature q) \<longrightarrow> exemplar p \<noteq> exemplar q"
  shows "(\<not> unequal (nature father) (nature son) \<and> \<not> unequal (nature father) (nature spirit) \<and> \<not> unequal (nature son) (nature spirit)) \<and> father \<noteq> spirit"
  using fulgentiuss_singular_image_excludes_unequal_divine_natures_with_the_added_premise_about_their_exemplars[where father=father and son=son and spirit=spirit and common=model and nature=nature and exemplar=exemplar and unequal=unequal] assms by blast

lemma belonging_to_the_common_model_for_human_creation_and_being_the_personal_image_have_different_extensions:
  fixes father son :: "'person"
    and model :: "'kind"
    and nature :: "'person \<Rightarrow> 'kind"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "imageOf son father"
    "\<forall> i p. imageOf i p \<longrightarrow> i = son \<and> p = father"
    "father \<noteq> son"
    "nature father = model"
    "nature son = model"
  shows "(nature father = model \<and> \<not> (\<exists> p. imageOf father p)) \<and> \<not> (\<forall> p. nature p = model \<longrightarrow> (\<exists> orig. imageOf p orig))"
  using the_common_model_of_human_creation_can_belong_to_the_father_and_the_son_while_only_the_son_is_the_personal_image[where father=father and son=son and model=model and nature=nature and imageOf=imageOf] assms by blast

end
