theory Aquinas_TheFarmersOfficeTheRibAndThePossibilitiesOfTheFirstCreation
  imports Aquinas_TheRibTheLoavesAndTheMeasureOfAnIncrease
begin

lemma sharing_a_species_with_the_source_of_ones_bodily_material_does_not_establish_natural_generation_by_that_source:
  fixes adam eve :: "'person"
    and species :: "'person \<Rightarrow> 'sorttag"
    and materialFrom naturalChild :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "species eve = species adam"
    "materialFrom eve adam"
    "\<not> naturalChild eve adam"
  shows "(\<exists> x y. species x = species y \<and> materialFrom x y) \<and> \<not> (\<forall> x y. species x = species y \<longrightarrow> materialFrom x y \<longrightarrow> naturalChild x y)"
  using assms by blast

lemma administering_a_material_object_and_producing_its_substantial_nature_distinguish_two_acts_on_the_same_object:
  fixes assistance forming :: "'act"
    and rib :: "'material"
    and handles :: "'act \<Rightarrow> 'material \<Rightarrow> bool"
    and givesNature :: "'act \<Rightarrow> bool"
  assumes "handles assistance rib \<and> handles forming rib"
    "\<not> givesNature assistance \<and> givesNature forming"
  shows "assistance \<noteq> forming \<and> \<not> (\<forall> a m. handles a m \<longrightarrow> givesNature a)"
  using assms by blast

lemma preexisting_as_a_capacity_need_not_mean_being_determined_by_a_created_active_cause:
  fixes actual alternative :: "'course"
    and initial fromRib :: "'course \<Rightarrow> bool"
  assumes "initial actual \<and> fromRib actual"
    "initial alternative \<and> \<not> fromRib alternative"
  shows "(\<exists> h. initial h \<and> fromRib h) \<and> \<not> (\<forall> h. initial h \<longrightarrow> fromRib h)"
  using assms by blast

lemma the_maker_on_whom_a_created_nature_subsists_is_distinct_from_the_farmer_or_angel_who_uses_existing_material:
  fixes god minister :: "'agent"
    and woman other :: "'essence"
    and depends :: "'essence \<Rightarrow> 'agent \<Rightarrow> bool"
    and makesLiving :: "'agent \<Rightarrow> 'essence \<Rightarrow> bool"
  assumes "\<forall> n. depends n god"
    "\<not> depends other minister"
    "\<forall> a. makesLiving a woman \<longrightarrow> (\<forall> n. depends n a)"
    "makesLiving god woman"
  shows "(makesLiving god woman \<and> \<not> makesLiving minister woman) \<and> god \<noteq> minister"
  using assms by blast

lemma the_materials_of_adam_and_eve_exclude_the_ordinary_mode_of_generation_on_the_same_principle:
  fixes clay rib :: "'matter"
    and god :: "'agent"
    and suitable ordinary extraordinary :: "'matter \<Rightarrow> bool"
    and producedBy :: "'matter \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "\<not> suitable clay \<and> \<not> suitable rib"
    "\<forall> m. ordinary m \<longrightarrow> suitable m"
    "(ordinary clay \<or> extraordinary clay) \<and> (ordinary rib \<or> extraordinary rib)"
    "\<forall> m x. extraordinary m \<longrightarrow> producedBy m x \<longrightarrow> x = god"
  shows "(extraordinary clay \<and> extraordinary rib) \<and> (\<forall> x. producedBy clay x \<longrightarrow> x = god) \<and> (\<forall> x. producedBy rib x \<longrightarrow> x = god)"
  proof -
  have clayCase: "extraordinary clay" by (rule formation_from_a_rib_exceeds_the_assumed_mode_of_generation[where rib=clay and naturalMatter=suitable and naturalProduction=ordinary and extraordinaryWork=extraordinary]) (use assms in auto)
  have ribCase: "extraordinary rib" by (rule formation_from_a_rib_exceeds_the_assumed_mode_of_generation[where rib=rib and naturalMatter=suitable and naturalProduction=ordinary and extraordinaryWork=extraordinary]) (use assms in auto)
  show ?thesis using clayCase ribCase assms(4) by blast
qed

lemma a_regular_rule_about_same_species_generation_does_not_classify_a_case_with_only_the_same_species_material:
  fixes firstUnion :: "'event"
    and naturalBirth sameSpeciesMaterial :: "'event \<Rightarrow> bool"
  assumes "\<forall> e. naturalBirth e \<longrightarrow> sameSpeciesMaterial e"
    "sameSpeciesMaterial firstUnion \<and> \<not> naturalBirth firstUnion"
  shows "(\<forall> e. naturalBirth e \<longrightarrow> sameSpeciesMaterial e) \<and> \<not> (\<forall> e. sameSpeciesMaterial e \<longrightarrow> naturalBirth e)"
  using assms by blast

lemma certainty_about_the_principal_maker_is_compatible_with_reserving_whether_an_angel_assisted:
  fixes farm attendanceCase :: "'activity"
    and seed rib :: "'material"
    and uses :: "'activity \<Rightarrow> 'material \<Rightarrow> bool"
    and fromNothing ministry fulfilled :: "'activity \<Rightarrow> bool"
    and god angel :: "'agent"
    and bodilyMaker :: "'agent \<Rightarrow> bool"
  assumes "uses farm seed"
    "ministry farm"
    "\<forall> a. fromNothing a \<longrightarrow> (\<forall> m. \<not> uses a m)"
    "fulfilled attendanceCase \<longrightarrow> uses attendanceCase rib \<and> ministry attendanceCase"
    "bodilyMaker god"
    "\<forall> x. bodilyMaker x \<longrightarrow> x = god"
    "angel \<noteq> god"
  shows "(bodilyMaker god \<and> \<not> bodilyMaker angel) \<and> (fulfilled attendanceCase \<longrightarrow> ministry attendanceCase \<and> \<not> fromNothing attendanceCase) \<and> \<not> (\<forall> a. ministry a \<longrightarrow> fromNothing a)"
  using a_farmer_can_serve_the_growth_of_a_tree_he_did_not_create_and_the_conditional_angelic_ministry_has_the_same_limit[where farming=farm and attendance=attendanceCase and seed=seed and rib=rib and uses=uses and fromNothing=fromNothing and ministry=ministry and fulfilled=fulfilled, OF assms(1-4)] assms(5-7) by blast

lemma the_first_creations_permission_and_the_creators_determination_leave_different_sets_of_courses_open:
  fixes actual other :: "'course"
    and admissible counsel fromSide :: "'course \<Rightarrow> bool"
  assumes "admissible actual \<and> fromSide actual"
    "admissible other \<and> \<not> fromSide other"
    "counsel actual"
    "\<forall> c. counsel c \<longrightarrow> fromSide c"
    "\<forall> c. counsel c \<longrightarrow> admissible c"
  shows "((\<exists> c. admissible c \<and> fromSide c) \<and> \<not> (\<forall> c. admissible c \<longrightarrow> fromSide c)) \<and> (counsel actual \<and> \<not> counsel other) \<and> actual \<noteq> other"
  using the_possibility_given_to_the_first_creation_and_the_determination_in_the_divine_counsel_quantify_over_different_courses[where actual=actual and alternative=other and admissible=admissible and fixedByCounsel=counsel and fromSide=fromSide, OF assms] assms(3) by metis

end
