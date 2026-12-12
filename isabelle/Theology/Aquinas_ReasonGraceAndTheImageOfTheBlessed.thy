theory Aquinas_ReasonGraceAndTheImageOfTheBlessed
  imports Aquinas_TheSealOfLikenessTheRankOfIntellectAndTheTwoFires Lombard_Image_Soul_And_Paradise_Arguments
begin

lemma pauls_ascription_of_glory_to_a_woman_does_not_of_itself_exclude_her_from_the_intellectual_image:
  fixes man woman :: "'person"
    and rational image :: "'person \<Rightarrow> bool"
    and gloryOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "gloryOf woman man"
    "rational woman"
    "\<forall> x. rational x \<longrightarrow> image x"
  shows "(gloryOf woman man \<and> image woman) \<and> \<not> (\<forall> x y. gloryOf x y \<longrightarrow> \<not> image x)"
  using assms by blast

lemma a_restriction_on_predestined_conformity_to_the_son_excludes_its_universality_without_excluding_the_natural_image:
  fixes subject :: "'person"
    and human destined conforms capable :: "'person \<Rightarrow> bool"
  assumes "human subject \<and> \<not> destined subject"
    "\<forall> x. conforms x \<longrightarrow> destined x"
    "\<forall> x. human x \<longrightarrow> capable x"
  shows "(capable subject \<and> \<not> conforms subject) \<and> \<not> (\<forall> x. human x \<longrightarrow> conforms x)"
  using assms by blast

lemma a_loss_of_moral_likeness_does_not_show_that_a_sinner_has_lost_the_capacity_to_know_and_love_god:
  fixes sinner :: "'person"
    and sinful moral natural image :: "'person \<Rightarrow> bool"
  assumes "sinful sinner \<and> natural sinner"
    "\<forall> x. sinful x \<longrightarrow> \<not> moral x"
    "\<forall> x. natural x \<longrightarrow> image x"
  shows "(\<not> moral sinner \<and> image sinner) \<and> \<not> (\<forall> x. \<not> moral x \<longrightarrow> \<not> image x)"
  using assms by blast

lemma the_man_who_walks_in_an_image_while_storing_up_wealth_can_still_possess_reason_while_misdirecting_its_use:
  fixes collector :: "'person"
    and human image storesVainly ordersWell :: "'person \<Rightarrow> bool"
  assumes "human collector \<and> storesVainly collector"
    "\<forall> x. human x \<longrightarrow> image x"
    "\<forall> x. storesVainly x \<longrightarrow> \<not> ordersWell x"
  shows "(image collector \<and> \<not> ordersWell collector) \<and> \<not> (\<forall> x. image x \<longrightarrow> ordersWell x)"
  using assms by blast

lemma a_natural_capacity_common_to_every_human_does_not_make_everyone_a_subject_of_gracious_renewal_or_of_perfected_love:
  fixes sinner pilgrim :: "'person"
    and human capable natural just gracious complete glorious :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. human x \<longrightarrow> capable x"
    "\<forall> x. capable x \<longrightarrow> natural x"
    "\<forall> x. glorious x \<longrightarrow> complete x"
    "\<forall> x. gracious x \<longleftrightarrow> just x"
    "(human sinner \<and> \<not> just sinner) \<and> (human pilgrim \<and> just pilgrim \<and> \<not> complete pilgrim)"
  shows "(\<forall> x. human x \<longrightarrow> natural x) \<and> (natural sinner \<and> \<not> gracious sinner) \<and> (gracious pilgrim \<and> \<not> glorious pilgrim) \<and> \<not> (\<forall> x. human x \<longrightarrow> glorious x)"
  using the_natural_image_is_universal_while_glory_is_a_further_perfection[where human=human and capableOfGod=capable and naturalImage=natural and perfectLove=complete and gloriousImage=glorious, OF assms(1,2,3)] assms(3,4,5) by blast

lemma the_same_trinitarian_exemplar_can_be_the_end_of_two_created_minds_even_when_only_one_has_attained_perfected_love:
  fixes pilgrim blessed :: "'person"
    and trinity :: "'model"
    and exemplar :: "'person \<Rightarrow> 'model"
    and attained :: "'person \<Rightarrow> bool"
  assumes "exemplar pilgrim = trinity \<and> exemplar blessed = trinity"
    "\<not> attained pilgrim \<and> attained blessed"
  shows "(exemplar pilgrim = exemplar blessed \<and> pilgrim \<noteq> blessed) \<and> \<not> (\<forall> x y. exemplar x = exemplar y \<longrightarrow> (attained x \<longleftrightarrow> attained y))"
  using assms by metis

lemma the_exemplar_of_the_whole_trinity_and_the_attained_likeness_in_a_blessed_person_are_distinct_in_the_relation_of_portrayal:
  fixes trinity likeness human :: "'subject"
    and created attained :: "'subject \<Rightarrow> bool"
    and inMind madeTo :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes "\<not> created trinity"
    "madeTo likeness trinity"
    "\<forall> x y. madeTo x y \<longrightarrow> created x"
    "inMind likeness human"
    "attained likeness"
  shows "(attained likeness \<and> created likeness \<and> likeness \<noteq> trinity) \<and> (madeTo likeness trinity \<and> \<not> madeTo trinity likeness)"
  using the_uncreated_exemplar_and_the_created_likeness_in_the_mind_stand_at_different_ends_of_the_relation_of_portrayal[where model=trinity and likeness=likeness and human=human and created=created and inMind=inMind and madeTo=madeTo, OF assms(1,2,3,4)] assms(5) by blast

lemma the_plural_recipients_in_genesis_both_bear_the_principal_image_while_a_directed_relation_of_origin_does_not_reverse:
  fixes man woman :: "'person"
    and human rational image :: "'person \<Rightarrow> bool"
    and fromFirst :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "human man \<and> human woman"
    "\<forall> x. human x \<longrightarrow> rational x"
    "\<forall> x. rational x \<longrightarrow> image x"
    "fromFirst woman man"
    "\<forall> x y. fromFirst x y \<longrightarrow> \<not> fromFirst y x"
  shows "(image man \<and> image woman) \<and> (fromFirst woman man \<and> \<not> fromFirst man woman) \<and> \<not> (\<forall> x y. image x \<longrightarrow> image y \<longrightarrow> (fromFirst x y \<longleftrightarrow> fromFirst y x))"
  using assms by blast

lemma the_negation_of_one_acquired_grade_cannot_be_used_to_deny_the_created_capacity_presupposed_by_both:
  fixes person :: "'person"
    and natural renewed blessed :: "'person \<Rightarrow> bool"
  assumes "natural person"
    "\<not> renewed person \<and> \<not> blessed person"
  shows "(natural person \<and> \<not> renewed person \<and> \<not> blessed person) \<and> \<not> (\<forall> x. natural x \<longrightarrow> renewed x \<or> blessed x)"
  using assms by blast

end
