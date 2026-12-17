theory Aquinas_TheFirstInstantOfCreationAndTheTimeOfAFreeDefect
  imports Aquinas_NaturalGoodsVoluntaryFaultAndTheReportOfPorphyry Lombard_Angelic_Innocence_Arguments
begin

lemma johns_murderer_from_the_beginning_places_homicide_at_the_creation_of_the_angel_only_if_the_two_beginnings_coincide:
  fixes gospelBeginning creation :: "'kind"
    and homicide fault :: "'kind \<Rightarrow> bool"
  assumes "homicide gospelBeginning"
    "gospelBeginning = creation"
    "\<forall> t. homicide t \<longrightarrow> fault t"
  shows "fault creation \<and> homicide creation"
  using assms by metis

lemma the_simultaneity_of_initial_formation_and_light_places_the_fault_at_creation_only_if_the_division_names_an_actual_fault_at_that_instant:
  fixes creation formed divided :: "'kind"
    and blessed sin :: "'kind \<Rightarrow> bool"
  assumes "creation = formed"
    "formed = divided"
    "blessed divided \<and> sin divided"
  shows "blessed creation \<and> sin creation"
  using assms by metis

lemma the_availability_of_merit_at_the_first_instant_yields_the_availability_of_fault_only_if_opposed_acts_have_the_same_conditions_of_origin:
  fixes merit fault :: "'kind"
    and available :: "'kind \<Rightarrow> bool"
    and opposed :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "available merit"
    "opposed merit fault"
    "\<forall> x y. available x \<longrightarrow> opposed x y \<longrightarrow> available y"
  shows "available fault \<and> available merit"
  using assms by blast

lemma a_fallen_angels_later_fault_excludes_a_right_initial_act_only_if_every_initial_merit_is_already_an_irrevocable_award:
  fixes fallen :: "'person"
    and firstRight merit confirmed laterFault firstWrong :: "'person \<Rightarrow> bool"
  assumes "laterFault fallen"
    "firstRight fallen \<or> firstWrong fallen"
    "\<forall> p. firstRight p \<longrightarrow> merit p"
    "\<forall> p. merit p \<longrightarrow> confirmed p"
    "\<forall> p. confirmed p \<longrightarrow> \<not> laterFault p"
  shows "\<not> firstRight fallen \<and> firstWrong fallen"
  using assms by blast

lemma the_goodness_of_the_whole_created_order_includes_the_original_nature_of_the_being_later_called_a_demon:
  fixes spirit :: "'person"
    and origin later :: "'kind"
    and created :: "'person \<Rightarrow> bool"
    and good evil :: "'kind \<Rightarrow> bool"
  assumes "created spirit"
    "\<forall> p. created p \<longrightarrow> good origin"
    "evil later"
    "\<forall> t. good t \<longrightarrow> \<not> evil t"
  shows "(good origin \<and> origin \<noteq> later) \<and> \<not> (\<forall> t. evil t)"
  proof -
    have g: "good origin" using assms(1,2) by blast
    have h: "origin \<noteq> later \<and> \<not> (\<forall>t. evil t)" using an_angel_who_falls_from_goodness_cannot_have_been_evil_throughout[where before=origin and after=later and good=good and evil=evil, OF g assms(3,4)] .
    show ?thesis using g h by blast
  qed

lemma claiming_a_first_voluntary_fault_and_claiming_an_evil_nature_are_distinct_explanations_even_when_both_put_evil_at_the_beginning:
  fixes refusal evilNature :: "'kind"
    and placesFaultAtOrigin makesNatureEvil :: "'kind \<Rightarrow> bool"
  assumes "placesFaultAtOrigin refusal \<and> placesFaultAtOrigin evilNature"
    "\<not> makesNatureEvil refusal \<and> makesNatureEvil evilNature"
  shows "refusal \<noteq> evilNature \<and> \<not> (\<forall> k. placesFaultAtOrigin k \<longrightarrow> makesNatureEvil k)"
  using assms by metis

lemma the_moons_being_lit_and_its_lighting_the_air_give_a_counterexample_within_the_proposed_physics_to_a_strict_temporal_order_for_every_causal_series:
  fixes litMoon litAir :: "'kind"
    and time :: "'kind \<Rightarrow> nat"
    and succeeds :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "succeeds litAir litMoon"
    "time litAir = time litMoon"
  shows "succeeds litAir litMoon \<and> \<not> (\<forall> a b. succeeds b a \<longrightarrow> time a < time b)"
  using assms less_irrefl by metis

lemma if_an_operation_begins_with_its_subject_the_initial_defect_would_have_to_come_from_its_maker:
  fixes angel :: "'person"
    and firstFault fromMaker :: "'person \<Rightarrow> bool"
    and initial faulty :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. firstFault p \<longrightarrow> (\<exists> k. initial p k \<and> faulty p k)"
    "\<forall> p k. initial p k \<longrightarrow> faulty p k \<longrightarrow> fromMaker p"
    "\<not> fromMaker angel"
  shows "\<not> firstFault angel \<and> (\<forall> k. initial angel k \<longrightarrow> \<not> faulty angel k)"
  proof -
    have r: "\<forall>p. firstFault p \<longrightarrow> fromMaker p" using assms(1,2) by blast
    have n: "\<not> firstFault angel" using no_first_instant_fault_caused_by_the_creator[where angel=angel and firstFault=firstFault and faultFromMaker=fromMaker, OF r assms(3)] .
    show ?thesis using n assms(2,3) by blast
  qed

lemma persisting_in_sin_since_its_onset_allows_a_stage_before_the_onset_at_which_the_agent_exists_without_sinning:
  fixes origin onset :: "nat"
    and sins :: "nat \<Rightarrow> bool"
  assumes "origin < onset"
    "\<forall> t. t < onset \<longrightarrow> \<not> sins t"
    "\<forall> t. onset \<le> t \<longrightarrow> sins t"
  shows "(\<not> sins origin \<and> sins onset) \<and> \<not> (\<forall> t. origin \<le> t \<longrightarrow> sins t)"
  using assms by auto

lemma foreseeing_the_later_fall_at_creation_distinguishes_the_two_groups_without_placing_the_fault_at_the_date_of_the_foreknowledge:
  fixes origin later :: "'kind"
    and fault :: "'kind \<Rightarrow> bool"
    and foresees :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "foresees origin later"
    "\<forall> x y. foresees x y \<longrightarrow> fault y"
    "\<not> fault origin"
  shows "(foresees origin later \<and> fault later) \<and> origin \<noteq> later \<and> \<not> (\<forall> x y. foresees x y \<longrightarrow> fault x)"
  using assms by metis

lemma the_positive_act_of_initial_merit_and_the_defect_of_sin_stand_in_opposed_relations_to_the_agent_who_gives_being:
  fixes merit fault :: "'kind"
    and fromGod initial :: "'kind \<Rightarrow> bool"
  assumes "initial merit \<and> fromGod merit"
    "\<not> fromGod fault"
    "\<forall> k. initial k \<longrightarrow> fromGod k"
  shows "(initial merit \<and> \<not> initial fault) \<and> merit \<noteq> fault"
  using assms by metis

lemma an_initial_merit_can_fail_to_reach_its_award_if_its_subject_immediately_places_an_impediment_to_fruition:
  fixes fallen faithful :: "'person"
    and merit awarded obstacle :: "'person \<Rightarrow> bool"
  assumes "merit fallen \<and> merit faithful"
    "\<forall> p. merit p \<longrightarrow> \<not> obstacle p \<longrightarrow> awarded p"
    "\<not> awarded fallen"
    "\<not> obstacle faithful"
  shows "(merit fallen \<and> obstacle fallen) \<and> awarded faithful \<and> \<not> (\<forall> p. merit p \<longrightarrow> awarded p)"
  proof -
    have m: "merit fallen" using assms(1) by blast
    have h: "obstacle fallen" using the_early_fall_on_the_initial_grace_hypothesis[where a=fallen and firstMerit=merit and immediateGlory=awarded and obstacle=obstacle, OF m assms(2,3)] .
    show ?thesis using h assms by blast
  qed

end
