theory Aquinas_SharedAngelicNatureAndTheComparisonWithSelfLove
  imports Aquinas_TheGoodSoughtForOneselfAndThePersonWhoReceivesIt Lombard_Ordered_Affection_And_Enemies_Arguments
begin

lemma different_cognitive_media_preclude_equal_modes_of_loving_only_under_the_transference_of_the_way_an_object_is_known:
  fixes self other :: "'person"
    and medium manner :: "'person \<Rightarrow> 'kind"
  assumes "medium self \<noteq> medium other"
    "\<forall> a b. manner a = manner b \<longrightarrow> medium a = medium b"
  shows "manner self \<noteq> manner other \<and> self \<noteq> other"
  using assms by metis

lemma derivative_affection_can_be_less_intense_while_still_wishing_the_other_a_good_in_the_same_manner:
  fixes self other :: "'person"
    and beneficent :: "'person \<Rightarrow> bool"
    and strength :: "'person \<Rightarrow> nat"
  assumes "strength other < strength self"
    "beneficent self \<and> beneficent other"
  shows "strength self \<noteq> strength other \<and> (beneficent self \<and> beneficent other)"
  using assms by auto

lemma if_natural_love_were_always_love_of_another_as_ones_end_then_a_fellow_angel_could_not_be_loved_naturally:
  fixes fallen holy :: "'person"
    and naturalLove asEnd hostility :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<not> asEnd fallen holy"
    "\<forall> a b. naturalLove a b \<longrightarrow> asEnd a b"
    "hostility fallen holy"
  shows "\<not> naturalLove fallen holy \<and> hostility fallen holy"
  using assms by blast

lemma the_generalization_from_living_things_that_love_their_like_to_angels_needs_a_principle_about_natural_likeness_beyond_animal_life:
  fixes first second :: "'person"
    and animal :: "'person \<Rightarrow> bool"
    and alike loves :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "alike first second"
    "\<not> animal first"
    "\<forall> x y. alike x y \<longrightarrow> loves x y"
  shows "loves first second \<and> \<not> (\<forall> x y. alike x y \<longrightarrow> animal x)"
  using assms by blast

lemma two_angels_can_share_a_natural_ground_for_love_without_belonging_to_one_lowest_species:
  fixes first second :: "'person"
    and commonNature :: "'kind"
    and species :: "'person \<Rightarrow> 'kind"
    and angel material :: "'person \<Rightarrow> bool"
    and shares :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and lovesUnder :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "angel first"
    "first \<noteq> second"
    "\<forall> x y. x \<noteq> y \<longrightarrow> species x = species y \<longrightarrow> material x"
    "\<forall> x. angel x \<longrightarrow> \<not> material x"
    "shares first commonNature \<and> shares second commonNature"
    "\<forall> x y n. shares x n \<longrightarrow> shares y n \<longrightarrow> lovesUnder x y n"
  shows "lovesUnder first second commonNature \<and> species first \<noteq> species second"
  using distinct_angels_differ_in_species[where speciesOf=species and angel=angel and materiallyIndividuated=material] natural_love_by_community_of_nature[where a=first and b=second and commonNature=commonNature and shares=shares and lovesUnder=lovesUnder] assms by blast

lemma a_common_civic_association_and_a_common_natural_origin_can_support_loves_of_one_neighbor_under_different_respects:
  fixes relative citizen :: "'person"
    and sameCity commonParent civicAffection kinAffection :: "'person \<Rightarrow> bool"
  assumes "sameCity relative \<and> commonParent relative"
    "sameCity citizen \<and> \<not> commonParent citizen"
    "\<forall> x. sameCity x \<longrightarrow> civicAffection x"
    "\<forall> x. commonParent x \<longrightarrow> kinAffection x"
  shows "(civicAffection relative \<and> kinAffection relative) \<and> (civicAffection citizen \<and> \<not> (\<forall> x. sameCity x \<longrightarrow> commonParent x))"
  using assms by blast

lemma knowing_that_both_subjects_exist_and_willing_for_both_are_compatible_with_unequal_cognitive_media_and_the_lovers_own_will_in_each_case:
  fixes self other :: "'person"
    and knownToExist :: "'person \<Rightarrow> bool"
    and medium willOf exercisedFor :: "'person \<Rightarrow> 'kind"
  assumes "knownToExist self \<and> knownToExist other"
    "medium self \<noteq> medium other"
    "exercisedFor self = willOf self \<and> exercisedFor other = willOf self"
    "willOf self \<noteq> willOf other"
  shows "(knownToExist self \<and> knownToExist other \<and> medium self \<noteq> medium other) \<and> exercisedFor self = exercisedFor other \<and> exercisedFor other \<noteq> willOf other"
  using assms by metis

lemma the_same_good_can_be_willed_to_oneself_and_another_without_implicating_equal_intensity_of_natural_affection:
  fixes self other :: "'person"
    and good :: "'kind"
    and wished :: "'person \<Rightarrow> 'kind"
    and degree :: "'person \<Rightarrow> nat"
  assumes "wished self = good \<and> wished other = good"
    "degree other < degree self"
  shows "wished self = wished other \<and> (degree other < degree self \<and> \<not> (\<forall> p q. wished p = wished q \<longrightarrow> degree p = degree q))"
  using wishing_equal_beatitude_does_not_force_equal_intensity_of_affection[where parent=self and stranger=other and life=good and wished=wished and intensity=degree] assms by blast

lemma a_fallen_angel_can_love_a_fellow_angel_in_respect_of_nature_while_opposing_him_in_respect_of_justice:
  fixes fallen holy :: "'person"
    and nature justice :: "'kind"
    and lovesUnder hatesUnder :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and agree differ :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "agree fallen holy nature"
    "differ fallen holy justice"
    "\<forall> x y r. agree x y r \<longrightarrow> lovesUnder x y r"
    "\<forall> x y r. differ x y r \<longrightarrow> hatesUnder x y r"
    "\<forall> x y r. lovesUnder x y r \<longrightarrow> \<not> hatesUnder x y r"
  shows "(lovesUnder fallen holy nature \<and> hatesUnder fallen holy justice) \<and> nature \<noteq> justice"
  using assms by metis

end
