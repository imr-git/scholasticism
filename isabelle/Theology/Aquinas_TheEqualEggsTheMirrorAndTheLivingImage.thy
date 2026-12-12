theory Aquinas_TheEqualEggsTheMirrorAndTheLivingImage
  imports Aquinas_TheFarmersOfficeTheRibAndThePossibilitiesOfTheFirstCreation Lombard_Appropriation_Arguments
begin

lemma the_prophets_question_about_a_work_made_by_a_craftsman_does_not_exhaust_every_kind_of_image:
  fixes figure mind :: "'thing"
    and carved compared livingImage :: "'thing \<Rightarrow> bool"
  assumes "carved figure \<and> compared figure"
    "\<forall> x. compared x \<longrightarrow> carved x"
    "livingImage mind \<and> \<not> carved mind"
  shows "(compared figure \<and> \<not> compared mind) \<and> \<not> (\<forall> x. livingImage x \<longrightarrow> compared x)"
  using assms by blast

lemma the_sons_exclusive_title_as_perfect_image_can_coexist_with_the_apostles_image_predication_of_a_created_human:
  fixes human son :: "'subject"
    and image madeTo perfect :: "'subject \<Rightarrow> bool"
  assumes "madeTo human"
    "image human"
    "human \<noteq> son"
    "perfect son"
    "\<forall> x. perfect x \<longrightarrow> x = son"
  shows "(perfect son \<and> \<not> perfect human) \<and> (\<exists> x. madeTo x \<and> image x) \<and> \<not> (\<forall> x. image x \<longrightarrow> x = son)"
  using being_made_to_the_image_does_not_exclude_being_called_an_image[where human=human and son=son and image=image and madeTo=madeTo, OF assms(1-3)] assms(3-5) by blast

lemma hilarys_equal_image_distinguishes_the_son_from_the_original_while_leaving_the_creature_outside_this_specific_relation:
  fixes son father human :: "'person"
    and perfectImage :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'essence"
  assumes "perfectImage son father"
    "\<forall> x. \<not> perfectImage x x"
    "\<forall> x y. perfectImage x y \<longrightarrow> nature x = nature y"
    "nature human \<noteq> nature father"
  shows "(son \<noteq> father \<and> nature son = nature father) \<and> \<not> perfectImage human father"
  using being_someones_image_presupposes_a_distinction_from_the_original_it_manifests[where son=son and father=father and imageOf=perfectImage and nature=nature, OF assms(1-3)] assms(3,4) by blast

lemma genesis_assigns_an_exemplar_to_the_human_creature_without_reversing_the_direction_of_its_making:
  fixes human divine :: "'subject"
    and madeTo :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
    and created :: "'subject \<Rightarrow> bool"
  assumes "madeTo human divine"
    "\<forall> x y. madeTo x y \<longrightarrow> created x"
    "\<not> created divine"
  shows "(madeTo human divine \<and> \<not> madeTo divine human) \<and> human \<noteq> divine"
  using assms by metis

lemma the_two_eggs_and_the_mirror_make_independent_tests_of_the_relation_between_image_likeness_and_equality:
  fixes first second reflection person partridge hen :: "'thing"
    and resembles derived image equal :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "resembles first second \<and> equal first second \<and> \<not> derived first second"
    "image reflection person \<and> \<not> equal reflection person"
    "\<forall> x y. image x y \<longleftrightarrow> resembles x y \<and> derived x y"
    "resembles partridge hen \<and> \<not> equal partridge hen"
  shows "(\<not> (\<forall> x y. equal x y \<longrightarrow> resembles x y \<longrightarrow> image x y) \<and> \<not> (\<forall> x y. image x y \<longrightarrow> equal x y)) \<and> \<not> (\<forall> x y. resembles x y \<longrightarrow> equal x y)"
  using augustines_equal_eggs_are_a_counterexample_to_inferring_image_from_equality_and_resemblance[where first=first and second=second and reflection=reflection and person=person and resembles=resembles and derived=derived and image=image and equal=equal, OF assms(1-3)] assms(4) by blast

lemma the_derivation_of_a_human_likeness_and_the_gap_from_its_exemplar_support_an_imperfect_image:
  fixes human god :: "'subject"
    and resembles derived image perfect equal :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes "resembles human god"
    "derived human god"
    "\<forall> x y. resembles x y \<longrightarrow> derived x y \<longrightarrow> image x y"
    "\<forall> x y. perfect x y \<longrightarrow> equal x y"
    "\<not> equal human god"
  shows "(image human god \<and> \<not> perfect human god) \<and> \<not> (\<forall> x y. image x y \<longrightarrow> perfect x y)"
  using derivative_likeness_can_be_an_imperfect_image[where human=human and god=god and resembles=resembles and fromExemplar=derived and image=image and perfect=perfect and equalInPerfection=equal, OF assms] by blast

lemma the_human_artisan_and_the_divine_maker_are_assigned_to_different_images_in_the_answer_to_isaiah:
  fixes idol mind :: "'image"
    and humanWork divineWork adequate living :: "'image \<Rightarrow> bool"
  assumes "humanWork idol"
    "\<forall> x. humanWork x \<longrightarrow> \<not> adequate x"
    "divineWork mind \<and> living mind \<and> \<not> humanWork mind"
  shows "(\<not> adequate idol \<and> living mind \<and> divineWork mind) \<and> \<not> (\<forall> x. divineWork x \<longrightarrow> humanWork x)"
  using assms by blast

lemma a_royal_son_and_a_stamped_coin_can_represent_one_ruler_without_sharing_one_mode_of_nature:
  fixes king son coin human :: "'subject"
    and nature :: "'subject \<Rightarrow> 'essence"
    and depicts aware :: "'subject \<Rightarrow> bool"
  assumes "depicts son \<and> depicts coin"
    "nature son = nature king"
    "nature coin \<noteq> nature king"
    "aware human \<and> \<not> aware coin"
  shows "((depicts son \<and> nature son = nature king) \<and> (depicts coin \<and> nature coin \<noteq> nature king)) \<and> son \<noteq> coin \<and> human \<noteq> coin \<and> \<not> (\<forall> x. depicts x \<longrightarrow> nature x = nature king)"
  using assms by metis

lemma agreement_by_proportion_between_creator_and_creature_can_survive_the_denial_of_one_species_or_one_numerical_being:
  fixes human god :: "'being"
    and species :: "'being \<Rightarrow> 'species"
    and proportional :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "proportional human god"
    "species human \<noteq> species god"
  shows "(proportional human god \<and> human \<noteq> god) \<and> \<not> (\<forall> x y. proportional x y \<longrightarrow> species x = species y)"
  using assms by metis

end
