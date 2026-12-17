theory Aquinas_PerfectLikenessAndTheDistinctModesOfProcession
  imports Lombard_Image_Soul_And_Paradise_Arguments Aquinas_TheExemplarTheLikenessAndItsOrigin
begin

lemma the_spirit_as_the_sons_image_in_damascenes_text_challenges_the_unqualified_restriction_of_the_title:
  fixes son father spirit :: "'person"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and proper :: "'person \<Rightarrow> bool"
  assumes "imageOf son father \<and> imageOf spirit son"
    "\<forall> p q. imageOf p q \<longrightarrow> proper p"
    "spirit \<noteq> son"
  shows "(proper son \<and> proper spirit) \<and> \<not> (\<forall> p. proper p \<longrightarrow> p = son)"
  using assms by blast

lemma taking_every_received_likeness_to_be_an_image_would_include_the_spirit_in_the_same_classification:
  fixes father spirit son :: "'person"
    and fromSource resembles imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromSource spirit father"
    "resembles spirit father"
    "\<forall> x y. fromSource x y \<longrightarrow> resembles x y \<longrightarrow> imageOf x y"
    "spirit \<noteq> son"
  shows "imageOf spirit father \<and> \<not> (\<forall> x. imageOf x father \<longrightarrow> x = son)"
  using assms by blast

lemma the_same_human_subject_is_named_image_in_paul_and_made_to_the_image_in_genesis:
  fixes human son :: "'person"
    and image madeTo :: "'person \<Rightarrow> bool"
  assumes "madeTo human"
    "image human"
    "human \<noteq> son"
  shows "(\<exists> x. madeTo x \<and> image x) \<and> \<not> (\<forall> x. image x \<longrightarrow> x = son)"
  using being_made_to_the_image_does_not_exclude_being_called_an_image[where human=human and son=son and image=image and madeTo=madeTo, OF assms] .

lemma augustines_analogy_between_filiation_and_image_yields_an_exclusive_personal_application:
  fixes son father :: "'person"
    and begotten imageOfFather :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. imageOfFather p \<longleftrightarrow> begotten p"
    "\<forall> p. begotten p \<longleftrightarrow> p = son"
    "father \<noteq> son"
  shows "(\<forall> p. imageOfFather p \<longleftrightarrow> p = son) \<and> \<not> imageOfFather father"
  using assms by blast

lemma the_two_canonical_texts_supply_filial_witnesses_for_image_and_impress:
  fixes colossians hebrews :: "'kind"
    and son :: "'person"
    and asImage asImpress testifies :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "asImage colossians son"
    "asImpress hebrews son"
    "\<forall> t p. asImage t p \<longrightarrow> testifies t p"
    "\<forall> t p. asImpress t p \<longrightarrow> testifies t p"
    "colossians \<noteq> hebrews"
  shows "\<exists> a c. a \<noteq> c \<and> testifies a son \<and> testifies c son"
  using assms by blast

lemma a_difference_in_shared_notions_can_coexist_with_equal_perfection_and_likeness_of_nature:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and principle :: "'person \<Rightarrow> bool"
    and like :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "principle father \<and> principle son \<and> \<not> principle spirit"
    "nature spirit = nature father"
    "\<forall> p q. nature p = nature q \<longrightarrow> like p q"
  shows "(like spirit father \<and> \<not> principle spirit) \<and> \<not> (\<forall> p. like p father \<longrightarrow> principle p)"
  using assms by blast

lemma three_proposed_obstacles_exhaust_the_reported_denial_only_under_the_authors_restrictions_on_originals:
  fixes fromSon fromFather fromBoth :: "'kind"
    and candidate admissible :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. candidate x \<longrightarrow> x = fromSon \<or> x = fromFather \<or> x = fromBoth"
    "\<not> admissible fromSon"
    "\<not> admissible fromFather"
    "\<not> admissible fromBoth"
  shows "\<not> (\<exists> x. candidate x \<and> admissible x)"
  using assms by metis

lemma the_two_persons_can_be_one_principle_so_the_number_of_persons_alone_cannot_multiply_the_exemplar:
  fixes father son :: "'person"
    and principle :: "'person \<Rightarrow> 'kind"
    and opposed :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p q. principle p \<noteq> principle q \<longrightarrow> opposed p q"
    "\<not> opposed father son"
    "father \<noteq> son"
  shows "principle father = principle son \<and> \<not> (\<forall> x y. principle x = principle y \<longrightarrow> x = y)"
  using one_spirative_power_of_father_and_son[where father=father and son=son and principleOf=principle and opposedAsPrinciple=opposed, OF assms(1,2)] assms(3) by blast

lemma the_likeness_belonging_to_the_mode_of_a_word_distinguishes_it_from_the_likeness_received_by_divine_love:
  fixes son spirit :: "'person"
    and likenessByMode image receivesLikeNature :: "'person \<Rightarrow> bool"
  assumes "likenessByMode son"
    "\<not> likenessByMode spirit"
    "\<forall> p. image p \<longleftrightarrow> likenessByMode p"
    "receivesLikeNature son \<and> receivesLikeNature spirit"
  shows "(image son \<and> \<not> image spirit) \<and> \<not> (\<forall> p. receivesLikeNature p \<longrightarrow> image p)"
  using the_son_as_image_by_his_mode_of_origin[where son=son and spirit=spirit and likenessByOrigin=likenessByMode and image=image, OF assms(1-3)] assms(4) by blast

lemma perfect_likeness_can_license_damascenes_image_title_without_assigning_the_spirit_the_filial_mode_of_origin:
  fixes son spirit :: "'person"
    and perfectLike :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and broad :: "'person \<Rightarrow> bool"
    and filial :: "'person \<Rightarrow> bool"
  assumes "perfectLike spirit son"
    "\<forall> x. perfectLike x son \<longrightarrow> broad x"
    "filial son \<and> \<not> filial spirit"
  shows "(broad spirit \<and> \<not> filial spirit) \<and> \<not> (\<forall> x. broad x \<longrightarrow> filial x)"
  using assms by blast

lemma divine_love_is_a_counterexample_to_identifying_likeness_received_in_procession_with_procession_by_way_of_representation:
  fixes spirit :: "'person"
    and proceeds like representing :: "'person \<Rightarrow> bool"
  assumes "proceeds spirit \<and> like spirit"
    "\<not> representing spirit"
  shows "\<not> (\<forall> p. proceeds p \<longrightarrow> like p \<longrightarrow> representing p)"
  using assms by blast

lemma the_kings_son_and_his_coin_show_why_bearing_an_image_can_survive_a_difference_of_nature:
  fixes coin impression king son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and contains depicts named :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "contains coin impression"
    "depicts impression king"
    "coin \<noteq> impression"
    "\<forall> x y z. contains x y \<longrightarrow> depicts y z \<longrightarrow> named x z"
    "nature coin \<noteq> nature king"
    "nature son = nature king"
  shows "(named coin king \<and> nature coin \<noteq> nature king) \<and> nature son = nature king \<and> \<not> (\<forall> x. named x king \<longrightarrow> nature x = nature king)"
  using image_may_name_the_bearer_of_what_represents_the_exemplar[where bearer=coin and portrait=impression and exemplar=king and contains=contains and represents=depicts and namedImage=named, OF assms(1-4)] assms(5,6) by blast

lemma an_imperfect_created_image_can_tend_to_perfection_while_the_perfect_image_lacks_that_distance:
  fixes human son :: "'person"
    and image perfect toward :: "'person \<Rightarrow> bool"
  assumes "image human \<and> \<not> perfect human"
    "image son \<and> perfect son"
    "\<forall> p. toward p \<longleftrightarrow> image p \<and> \<not> perfect p"
  shows "(toward human \<and> image human) \<and> \<not> toward son"
  using assms by blast

end
