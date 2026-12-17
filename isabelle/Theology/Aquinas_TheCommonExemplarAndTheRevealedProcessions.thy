theory Aquinas_TheCommonExemplarAndTheRevealedProcessions
  imports Aquinas_ReasonGraceAndTheImageOfTheBlessed Lombard_Relational_Reference_Arguments
begin

lemma fulgentiuss_common_model_for_the_three_persons_blocks_a_difference_of_natures_without_collapsing_the_persons:
  fixes father son spirit :: "'person"
    and common :: "'model"
    and nature :: "'person \<Rightarrow> 'essence"
    and exemplar :: "'person \<Rightarrow> 'model"
    and unequal :: "'essence \<Rightarrow> 'essence \<Rightarrow> bool"
  assumes "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
    "exemplar father = common \<and> exemplar son = common \<and> exemplar spirit = common"
    "\<forall> x y. unequal (nature x) (nature y) \<longrightarrow> exemplar x \<noteq> exemplar y"
  shows "(father \<noteq> son \<and> \<not> unequal (nature father) (nature son)) \<and> (father \<noteq> spirit \<and> \<not> unequal (nature father) (nature spirit)) \<and> (son \<noteq> spirit \<and> \<not> unequal (nature son) (nature spirit))"
  using fulgentiuss_singular_image_excludes_unequal_divine_natures_with_the_added_premise_about_their_exemplars[where father=father and son=son and spirit=spirit and common=common and nature=nature and exemplar=exemplar and unequal=unequal, OF assms] by blast

lemma sharing_the_goodness_of_an_exemplar_preserves_the_difference_between_the_uncreated_model_and_its_created_participant:
  fixes god human :: "'subject"
    and relevant :: "'good \<Rightarrow> bool"
    and possesses :: "'subject \<Rightarrow> 'good \<Rightarrow> bool"
    and created :: "'subject \<Rightarrow> bool"
  assumes "\<forall> g. relevant g \<longrightarrow> possesses god g \<and> possesses human g"
    "\<not> created god \<and> created human"
  shows "(\<forall> g. relevant g \<longrightarrow> possesses human g) \<and> human \<noteq> god \<and> \<not> (\<forall> x y. (\<forall> g. relevant g \<longrightarrow> (possesses x g \<longleftrightarrow> possesses y g)) \<longrightarrow> (created x \<longleftrightarrow> created y))"
  using assms by metis

lemma knowing_ones_own_created_mind_cannot_by_itself_identify_a_divine_property_that_the_causal_power_of_all_three_has_in_common:
  fixes creation origin :: "'claim"
    and natural viaEffect common personal :: "'claim \<Rightarrow> bool"
  assumes "\<forall> k. natural k \<longrightarrow> viaEffect k"
    "\<forall> k. viaEffect k \<longrightarrow> common k"
    "\<forall> k. personal k \<longrightarrow> \<not> common k"
    "natural creation \<and> personal origin"
  shows "(natural creation \<and> \<not> natural origin) \<and> creation \<noteq> origin"
  using the_inference_from_a_created_effect_cannot_single_out_a_personal_property_when_its_causal_power_is_common[where production=creation and origin=origin and natural=natural and byEffects=viaEffect and shared=common and personal=personal, OF assms] assms(4) by blast

lemma the_sons_proper_title_image_and_the_fathers_place_as_his_original_do_not_decide_which_model_human_creation_follows:
  fixes father son :: "'person"
    and common :: "'essence"
    and nature :: "'person \<Rightarrow> 'essence"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "imageOf son father"
    "\<forall> i p. imageOf i p \<longrightarrow> i = son \<and> p = father"
    "father \<noteq> son"
    "nature son = nature father"
    "nature father = common"
  shows "(imageOf son father \<and> \<not> (\<exists> p. imageOf father p)) \<and> nature son = common \<and> nature father = common"
  using the_fathers_being_the_original_of_the_image_does_not_make_him_a_second_image[where father=father and son=son and nature=nature and imageOf=imageOf, OF assms(1,2,3,4)] assms(4,5) by simp

lemma hilarys_distinction_of_the_speaker_and_the_one_addressed_does_not_require_two_exemplars_of_human_creation:
  fixes speaker addressed :: "'person"
    and model :: "'person \<Rightarrow> 'model"
    and invites :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "invites speaker addressed"
    "\<forall> x y. invites x y \<longrightarrow> x \<noteq> y"
    "model speaker = model addressed"
  shows "(speaker \<noteq> addressed \<and> model speaker = model addressed) \<and> \<not> (\<forall> x y. model x = model y \<longrightarrow> x = y)"
  using assms by blast

lemma the_minds_imitation_of_intellectual_nature_can_also_represent_relations_of_origin_when_word_and_love_supply_the_comparison:
  fixes human :: "'mind"
    and imitates operations portrays :: "'mind \<Rightarrow> bool"
  assumes "imitates human"
    "\<forall> x. imitates x \<longrightarrow> operations x"
    "\<forall> x. operations x \<longrightarrow> portrays x"
  shows "(imitates human \<and> portrays human) \<and> \<not> (\<forall> x. imitates x \<longrightarrow> \<not> portrays x)"
  using a_likeness_of_intellectual_nature_can_represent_procession[where mind=human and imitatesNature=imitates and wordAndLove=operations and representsPersons=portrays, OF assms] by blast

lemma the_shared_natural_account_admits_two_assignments_until_the_revealed_trinitarian_premise_selects_the_reading_of_personal_relations:
  fixes full bare :: "'reading"
    and natural personal :: "'reading \<Rightarrow> bool"
  assumes "natural full \<and> natural bare"
    "personal full \<and> \<not> personal bare"
  shows "(natural full \<and> personal full) \<and> (natural bare \<and> \<not> personal bare) \<and> \<not> (\<forall> r. natural r \<longrightarrow> personal r) \<and> full \<noteq> bare"
  using assms by blast

lemma a_common_perfection_and_its_personal_derivation_can_be_represented_in_one_image_so_neither_of_the_first_two_objections_establishes_exclusion:
  fixes human :: "'mind"
    and representsNature innerActs representsOrigin :: "'mind \<Rightarrow> bool"
  assumes "representsNature human"
    "\<forall> x. representsNature x \<longrightarrow> innerActs x"
    "\<forall> x. innerActs x \<longrightarrow> representsOrigin x"
  shows "(\<exists> x. representsNature x \<and> representsOrigin x) \<and> \<not> (\<forall> x. representsNature x \<longrightarrow> \<not> representsOrigin x)"
  using the_minds_imitation_of_intellectual_nature_can_also_represent_relations_of_origin_when_word_and_love_supply_the_comparison[where human=human and imitates=representsNature and operations=innerActs and portrays=representsOrigin, OF assms] by blast

lemma seeing_the_triad_in_ones_own_mind_and_believing_the_divine_trinity_have_different_objects_and_epistemic_conditions:
  fixes mind god :: "'object"
    and sees believes :: "'object \<Rightarrow> bool"
    and images :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "sees mind"
    "believes god \<and> \<not> sees god"
    "images mind god"
  shows "(sees mind \<and> believes god \<and> mind \<noteq> god) \<and> \<not> (\<forall> x y. sees x \<longrightarrow> images x y \<longrightarrow> sees y)"
  using assms by blast

lemma the_plural_our_and_the_essential_equality_of_father_and_son_exclude_making_the_son_alone_the_created_minds_exemplar:
  fixes human son father other :: "'subject"
    and nature :: "'subject \<Rightarrow> 'essence"
    and image madeTo speaker :: "'subject \<Rightarrow> bool"
    and imageOf like :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes "madeTo human"
    "image human"
    "human \<noteq> son"
    "speaker other"
    "other \<noteq> father"
    "imageOf son father"
    "\<forall> x. imageOf son x \<longrightarrow> x = father"
    "nature son = nature father"
    "like human son"
    "\<forall> x y z. like x y \<longrightarrow> nature y = nature z \<longrightarrow> like x z"
  shows "(like human son \<and> like human father) \<and> \<not> (\<forall> x. speaker x \<longrightarrow> imageOf son x) \<and> imageOf son father"
  using the_pauline_image_predicate_and_the_plural_possessive_make_two_independent_objections_to_restricting_the_image_to_the_son[where human=human and son=son and father=father and other=other and image=image and madeTo=madeTo and speaker=speaker and imageOf=imageOf, OF assms(1,2,3,4,5,6,7)] assms(8,9,10) by blast

lemma the_terminus_of_a_work_can_be_a_created_image_even_when_its_exemplar_remains_uncreated:
  fixes model likeness human :: "'subject"
    and created :: "'subject \<Rightarrow> bool"
    and inMind madeTo :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes "\<not> created model"
    "madeTo likeness model"
    "\<forall> x y. madeTo x y \<longrightarrow> created x"
    "inMind likeness human"
  shows "(inMind likeness human \<and> created likeness) \<and> (madeTo likeness model \<and> \<not> madeTo model likeness) \<and> likeness \<noteq> model"
  using the_uncreated_exemplar_and_the_created_likeness_in_the_mind_stand_at_different_ends_of_the_relation_of_portrayal[where model=model and likeness=likeness and human=human and created=created and inMind=inMind and madeTo=madeTo, OF assms] by blast

end
