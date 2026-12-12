theory Aquinas_CountingTheHeavensAsAWholeAsRegionsAndAsKindsOfVision
  imports Aquinas_BoundariesBetweenWatersAndTheScopeOfVisibleNames
begin

lemma the_unity_of_the_earth_would_imply_one_heaven_if_the_joint_genesis_pairing_required_a_unique_heaven_per_earth:
  fixes heaven :: "'person \<Rightarrow> bool"
    and earthFor :: "'person \<Rightarrow> 'kind"
    and earth :: "'kind"
  assumes "\<forall> x. heaven x \<longrightarrow> earthFor x = earth"
    "\<forall> x y. heaven x \<longrightarrow> heaven y \<longrightarrow> earthFor x = earthFor y \<longrightarrow> x = y"
  shows "\<forall> x y. heaven x \<longrightarrow> heaven y \<longrightarrow> x = y"
  using assms by metis

lemma two_wholes_cannot_each_exhaust_the_same_matter_if_material_wholes_are_determined_by_their_parts:
  fixes contains :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and whole :: "'person \<Rightarrow> bool"
  assumes "\<forall> h. whole h \<longrightarrow> (\<forall> m. contains h m)"
    "\<forall> h k. (\<forall> m. contains h m \<longleftrightarrow> contains k m) \<longrightarrow> h = k"
  shows "\<forall> h k. whole h \<longrightarrow> whole k \<longrightarrow> h = k"
  using assms by blast

lemma the_failure_to_find_a_common_definition_excludes_proper_plural_predication_only_on_a_univocity_requirement:
  fixes first second :: "'kind"
    and properPair :: "bool"
    and account :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "properPair \<longrightarrow> (\<exists> d. account first d \<and> account second d)"
    "\<not> (\<exists> d. account first d \<and> account second d)"
  shows "\<not> properPair"
  using assms by blast

lemma the_plural_invitation_of_psalm_148_requires_a_separate_language_premise_to_determine_the_number_of_bodily_wholes:
  fixes whole regions :: "'kind"
    and plural moreThanOne :: "'kind \<Rightarrow> bool"
  assumes "(plural whole \<and> \<not> moreThanOne whole) \<and> (plural regions \<and> moreThanOne regions)"
  shows "(plural whole \<and> plural regions) \<and> \<not> (\<forall> x. plural x \<longrightarrow> moreThanOne x)"
  using assms by blast

lemma one_heaven_as_the_encompassing_body_and_several_heavens_as_its_regions_satisfy_different_counting_conditions:
  fixes first second :: "'person"
    and sky :: "'kind"
    and belongs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and heaven :: "'kind \<Rightarrow> bool"
  assumes "belongs first sky \<and> belongs second sky"
    "first \<noteq> second"
    "heaven sky"
  shows "(heaven sky \<and> (\<exists> x y. x \<noteq> y \<and> belongs x sky \<and> belongs y sky)) \<and> \<not> (\<forall> x y. belongs x sky \<longrightarrow> belongs y sky \<longrightarrow> x = y)"
  proof -
  note h = one_heaven_and_several_regions[where regionA=first and regionB=second and whole=sky and belongs=belongs and commonName=heaven, OF assms]
  show ?thesis using h assms(1,2) by blast
qed

lemma three_idealized_luminosity_patterns_distinguish_the_empyrean_the_transparent_heaven_and_the_starred_heaven:
  fixes empyrean crystal stars :: "'person"
    and bright :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and first second :: "'kind"
  assumes "\<forall> p. bright empyrean p"
    "\<forall> p. \<not> bright crystal p"
    "bright stars first \<and> \<not> bright stars second"
  shows "(empyrean \<noteq> crystal \<and> empyrean \<noteq> stars \<and> crystal \<noteq> stars) \<and> first \<noteq> second"
  using assms by metis

lemma subdividing_two_sublunar_elements_into_two_regions_each_gives_four_lower_heavens_and_seven_when_the_three_upper_are_added:
  fixes elements regionsPerElement upper fixed planetary :: "nat"
  assumes "elements = 2"
    "regionsPerElement = 2"
    "upper = 3"
    "fixed = 1"
    "planetary = 7"
  shows "(elements * regionsPerElement = 4 \<and> elements * regionsPerElement + upper = 7) \<and> fixed + planetary = 8"
  using assms by simp

lemma a_permanent_reward_under_the_name_heaven_cannot_be_identified_with_a_transient_visible_region:
  fixes reward visibleSky :: "'kind"
    and permanent transient calledHeaven :: "'kind \<Rightarrow> bool"
  assumes "permanent reward \<and> calledHeaven reward"
    "transient visibleSky \<and> calledHeaven visibleSky"
    "\<forall> x. permanent x \<longrightarrow> \<not> transient x"
  shows "(calledHeaven reward \<and> calledHeaven visibleSky \<and> reward \<noteq> visibleSky) \<and> \<not> (\<forall> x. calledHeaven x \<longrightarrow> transient x)"
  using assms by blast

lemma numbering_an_intellectual_vision_third_does_not_require_that_its_object_be_a_third_bodily_region:
  fixes letters neighbour love :: "'kind"
    and visible pictured understood :: "'kind \<Rightarrow> bool"
    and order :: "'kind \<Rightarrow> nat"
  assumes "visible letters"
    "\<not> visible neighbour \<and> pictured neighbour"
    "understood love \<and> \<not> pictured love"
    "order love = 3"
  shows "((letters \<noteq> neighbour \<and> neighbour \<noteq> love) \<and> \<not> (\<forall> x. understood x \<longrightarrow> pictured x)) \<and> (order love = 3 \<and> \<not> pictured love)"
  proof -
  note h = the_letters_the_imagined_neighbour_and_the_love_grasped_in_one_command_are_three_distinct_objects_of_attention[where letters=letters and neighbour=neighbour and love=love and presentToEye=visible and pictured=pictured and understood=understood, OF assms(1,2,3)]
  show ?thesis using h assms(3,4) by blast
qed

lemma two_different_concentric_circumferences_share_one_center_without_being_the_same_circumference:
  fixes inner outer :: "'person"
    and center :: "'person \<Rightarrow> 'kind"
    and radius :: "'person \<Rightarrow> nat"
  assumes "center inner = center outer"
    "radius inner < radius outer"
  shows "(center inner = center outer \<and> inner \<noteq> outer) \<and> \<not> (\<forall> x y. center x = center y \<longrightarrow> x = y)"
  using assms by (metis less_irrefl)

lemma the_uniqueness_of_the_material_whole_is_compatible_with_distinct_subregions_of_it:
  fixes first second :: "'person"
    and witness :: "'kind"
    and contains :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and whole :: "'person \<Rightarrow> bool"
  assumes "\<forall> h. whole h \<longrightarrow> (\<forall> m. contains h m)"
    "\<forall> h k. (\<forall> m. contains h m \<longleftrightarrow> contains k m) \<longrightarrow> h = k"
    "contains first witness \<and> \<not> contains second witness"
  shows "(\<forall> h k. whole h \<longrightarrow> whole k \<longrightarrow> h = k) \<and> first \<noteq> second"
  proof -
  note h = two_wholes_cannot_each_exhaust_the_same_matter_if_material_wholes_are_determined_by_their_parts[where contains=contains and whole=whole, OF assms(1,2)]
  show ?thesis using h assms(3) by blast
qed

lemma shared_height_and_luminosity_in_act_or_potency_supply_a_common_description_without_requiring_actual_light_everywhere:
  fixes bright clearSky :: "'kind"
    and high actuallyLit canReceive :: "'kind \<Rightarrow> bool"
  assumes "high bright \<and> actuallyLit bright"
    "high clearSky \<and> canReceive clearSky \<and> \<not> actuallyLit clearSky"
  shows "((high bright \<and> (actuallyLit bright \<or> canReceive bright)) \<and> (high clearSky \<and> (actuallyLit clearSky \<or> canReceive clearSky))) \<and> \<not> (\<forall> x. high x \<longrightarrow> (actuallyLit x \<or> canReceive x) \<longrightarrow> actuallyLit x)"
  using assms by blast

end
