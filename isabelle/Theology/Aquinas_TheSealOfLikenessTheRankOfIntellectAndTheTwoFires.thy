theory Aquinas_TheSealOfLikenessTheRankOfIntellectAndTheTwoFires
  imports Aquinas_TheWormTheWhiteWallAndTheWorldInTheMakersMind Lombard_Angelic_Grace_And_Power_Arguments
begin

lemma an_exclusion_comparing_man_with_stones_plants_and_beasts_does_not_exclude_the_angels_with_whom_he_shares_understanding:
  fixes human angel :: "'being"
    and lower understands image :: "'being \<Rightarrow> bool"
  assumes "understands human \<and> understands angel"
    "\<forall> x. lower x \<longrightarrow> \<not> understands x"
    "\<forall> x. image x \<longleftrightarrow> understands x"
    "angel \<noteq> human"
  shows "(\<forall> x. lower x \<longrightarrow> \<not> image x) \<and> (image human \<and> image angel) \<and> \<not> (\<forall> x. image x \<longrightarrow> x = human)"
  using assms by blast

lemma the_absence_of_an_intermediary_between_the_mind_and_its_formative_source_does_not_impose_a_common_degree_on_every_mind_so_formed:
  fixes human angel :: "'mind"
    and formedWithoutIntermediary :: "'mind \<Rightarrow> bool"
    and capacity :: "'mind \<Rightarrow> nat"
  assumes "formedWithoutIntermediary human \<and> formedWithoutIntermediary angel"
    "capacity human < capacity angel"
  shows "(formedWithoutIntermediary human \<and> formedWithoutIntermediary angel) \<and> \<not> (\<forall> x y. formedWithoutIntermediary x \<longrightarrow> formedWithoutIntermediary y \<longrightarrow> capacity x = capacity y)"
  using assms by (metis less_irrefl_nat)

lemma whole_membership_in_a_substantial_kind_does_not_make_all_kinds_equal_in_their_intellectual_capacity:
  fixes angel human :: "'being"
    and kind :: "'being \<Rightarrow> 'kind"
    and membership :: "'being \<Rightarrow> nat"
    and capacity :: "'kind \<Rightarrow> nat"
  assumes "membership angel = membership human"
    "capacity (kind human) < capacity (kind angel)"
  shows "membership angel = membership human \<and> kind angel \<noteq> kind human \<and> \<not> (\<forall> x y. membership x = membership y \<longrightarrow> capacity (kind x) = capacity (kind y))"
  using assms by (metis less_irrefl_nat)

lemma gregorys_seal_of_likeness_can_express_a_higher_natural_grade_in_an_angel_even_when_the_angel_has_a_disordered_will:
  fixes angel human :: "'being"
    and subtlety image :: "'being \<Rightarrow> nat"
    and seeksPower imitates :: "'being \<Rightarrow> bool"
  assumes "subtlety human < subtlety angel"
    "\<forall> x y. subtlety x < subtlety y \<longrightarrow> image x < image y"
    "seeksPower angel"
    "\<forall> x. seeksPower x \<longrightarrow> \<not> imitates x"
  shows "(image human < image angel \<and> \<not> imitates angel) \<and> \<not> (\<forall> x. \<not> imitates x \<longrightarrow> image x \<le> image human)"
  using the_seal_of_likeness_expresses_natural_excellence_even_in_one_who_fails_to_imitate_god_in_will[where angel=angel and human=human and subtlety=subtlety and image=image and seeksPower=seeksPower and imitates=imitates, OF assms] by (metis not_less)

lemma angelic_precedence_in_intellect_can_coexist_with_human_precedence_in_the_analogy_of_generation_and_the_souls_presence:
  fixes angel human :: "'being"
    and intellect secondary absolute :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "intellect angel human"
    "secondary human angel"
    "\<forall> x y. intellect x y \<longrightarrow> absolute x y"
    "\<forall> x y. absolute x y \<longrightarrow> \<not> absolute y x"
  shows "(absolute angel human \<and> secondary human angel) \<and> \<not> (\<forall> x y. secondary x y \<longrightarrow> absolute x y)"
  using the_principal_and_secondary_rankings_of_images_can_differ[where angel=angel and human=human and intellectualRank=intellect and secondaryAnalogy=secondary and closerAsImage=absolute, OF assms(1,2,3)] assms(4) by blast

lemma a_generating_animal_supplies_a_counterexample_to_treating_the_secondary_likeness_of_origin_as_sufficient_for_the_divine_image:
  fixes animal :: "'being"
    and generated likesOrigin intellectual properImage :: "'being \<Rightarrow> bool"
  assumes "generated animal"
    "\<forall> x. generated x \<longrightarrow> likesOrigin x"
    "\<not> intellectual animal"
    "\<forall> x. properImage x \<longrightarrow> intellectual x"
  shows "(likesOrigin animal \<and> \<not> properImage animal) \<and> \<not> (\<forall> x. likesOrigin x \<longrightarrow> properImage x)"
  using assms by blast

lemma restricting_an_exclusion_to_lower_creatures_leaves_room_for_an_intellectual_creature_distinct_from_man:
  fixes angel human :: "'being"
    and lower intellectual :: "'being \<Rightarrow> bool"
  assumes "\<forall> x. lower x \<longrightarrow> \<not> intellectual x"
    "intellectual angel \<and> intellectual human"
    "angel \<noteq> human"
  shows "(\<not> lower angel \<and> \<not> lower human) \<and> \<not> (\<forall> x. \<not> lower x \<longrightarrow> x = human)"
  using assms by blast

lemma two_fires_in_the_highest_class_can_still_differ_in_fineness_just_as_two_minds_in_the_nearest_class_can_differ_in_likeness:
  fixes first second :: "'being"
    and top :: "'being \<Rightarrow> bool"
    and grade :: "'being \<Rightarrow> nat"
  assumes "top first \<and> top second"
    "\<forall> x y. top x \<longrightarrow> \<not> top y \<longrightarrow> grade y < grade x"
    "grade first < grade second"
  shows "(\<forall> x. \<not> top x \<longrightarrow> grade x < grade first \<and> grade x < grade second) \<and> \<not> (\<forall> x y. top x \<longrightarrow> top y \<longrightarrow> grade x = grade y)"
  using assms by (metis less_irrefl_nat)

lemma a_fixed_substantial_membership_across_times_and_individuals_is_consistent_with_a_difference_between_species:
  fixes human angel :: "'being"
    and kind :: "'being \<Rightarrow> 'kind"
    and degree :: "'kind \<Rightarrow> nat"
    and member :: "'being \<Rightarrow> 'time \<Rightarrow> nat"
  assumes "\<forall> x t. member x t = 1"
    "degree (kind human) < degree (kind angel)"
  shows "(\<forall> x y t s. member x t = member y s) \<and> kind human \<noteq> kind angel \<and> \<not> (\<forall> x y. degree (kind x) = degree (kind y))"
  using assms by (metis less_irrefl_nat)

end
