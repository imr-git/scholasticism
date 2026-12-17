theory Aquinas_AbrahamLazarusAndTheDifferentKnowledgeOfPeersAndAngels
  imports Aquinas_TheOldMansEyeAndTheSeparatedSoulsModeOfUnderstanding Lombard_Resurrection_Memory_And_Suffrages_Arguments
begin

lemma the_greater_completeness_of_a_part_within_the_whole_can_coexist_with_less_immediate_access_to_a_separate_object:
  fixes joined apart :: "'state"
    and completion freedom :: "'state \<Rightarrow> nat"
  assumes "completion apart < completion joined"
    "freedom joined < freedom apart"
  shows "(completion apart < completion joined \<and> freedom joined < freedom apart) \<and> \<not> (\<forall> x y. completion x < completion y \<longrightarrow> freedom x \<le> freedom y)"
  using assms by (meson not_less)

lemma exhausting_presence_and_abstraction_overlooks_a_communicated_likeness_that_does_not_require_either:
  fixes angel :: "'item"
    and present abstracted communicated represented :: "'item \<Rightarrow> bool"
  assumes "\<not> present angel \<and> \<not> abstracted angel"
    "communicated angel"
    "\<forall> x. communicated x \<longrightarrow> represented x"
  shows "(represented angel \<and> \<not> present angel \<and> \<not> abstracted angel) \<and> \<not> (\<forall> x. represented x \<longrightarrow> abstracted x)"
  using assms by blast

lemma natural_knowledge_of_a_separate_spirit_entails_beatitude_only_if_knowledge_of_any_such_spirit_suffices:
  fixes person :: "'soul"
    and knowsAngel seesGod blessed :: "'soul \<Rightarrow> bool"
  assumes "knowsAngel person"
    "\<not> seesGod person"
    "\<forall> s. blessed s \<longrightarrow> seesGod s"
  shows "(knowsAngel person \<and> \<not> blessed person) \<and> \<not> (\<forall> s. knowsAngel s \<longrightarrow> blessed s)"
  using assms by blast

lemma the_rich_mans_awareness_and_his_recognition_of_abraham_and_lazarus_are_stronger_than_merely_being_a_departed_subject:
  fixes rich lazarus abraham :: "'person"
    and departed feelsPain aware :: "'person \<Rightarrow> bool"
    and recognizes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "departed rich"
    "feelsPain rich"
    "\<forall> p. feelsPain p \<longrightarrow> aware p"
    "recognizes rich lazarus \<and> recognizes rich abraham"
    "lazarus \<noteq> abraham"
  shows "(\<not> (\<forall> p. departed p \<longrightarrow> \<not> aware p)) \<and> (\<exists> x y. x \<noteq> y \<and> recognizes rich x \<and> recognizes rich y)"
  proof -
  have prior: "(\<exists>p. departed p \<and> aware p) \<and> \<not> (\<forall>p. departed p \<longrightarrow> \<not> aware p)" using the_rich_mans_report_excludes_universal_insensibility_before_the_last_judgment[where richMan=rich and departed=departed and feelsPain=feelsPain and aware=aware, OF assms(1-3)] .
  show ?thesis using prior assms(4,5) by blast
qed

lemma the_two_states_of_the_same_mind_support_different_routes_to_knowledge_of_itself:
  fixes joined apart :: "'state"
    and byAct immediate selfKnown :: "'state \<Rightarrow> bool"
  assumes "byAct joined \<and> \<not> immediate joined"
    "immediate apart"
    "\<forall> s. byAct s \<longrightarrow> selfKnown s"
    "\<forall> s. immediate s \<longrightarrow> selfKnown s"
  shows "(selfKnown joined \<and> selfKnown apart) \<and> joined \<noteq> apart \<and> \<not> (\<forall> s. selfKnown s \<longrightarrow> immediate s)"
  using assms by blast

lemma the_receivers_measure_can_make_its_natural_knowledge_of_a_peer_adequate_and_that_of_an_angel_deficient:
  fixes soul peer angel :: "'being"
    and sameGrade exceeds adequate deficient :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "sameGrade soul peer"
    "exceeds angel soul"
    "\<forall> x y. sameGrade x y \<longrightarrow> adequate x y"
    "\<forall> x y. exceeds y x \<longrightarrow> deficient x y"
    "\<forall> x y. deficient x y \<longrightarrow> \<not> adequate x y"
  shows "(adequate soul peer \<and> deficient soul angel) \<and> \<not> adequate soul angel \<and> peer \<noteq> angel"
  proof -
  have ranks: "adequate soul peer \<and> deficient soul angel" using a_separated_soul_knows_its_peers_differently_from_angels[where soul=soul and peer=peer and angel=angel and sameGrade=sameGrade and exceeds=exceeds and adequate=adequate and deficient=deficient, OF assms(1-4)] .
  show ?thesis using ranks assms(5) by blast
qed

lemma losing_completeness_as_a_part_can_remove_an_occupation_that_hinders_attention:
  fixes joined apart :: "'state"
    and occupied freeForAct :: "'state \<Rightarrow> bool"
    and completion :: "'state \<Rightarrow> nat"
  assumes "occupied joined"
    "\<forall> s. occupied s \<longrightarrow> \<not> freeForAct s"
    "freeForAct apart"
    "completion apart < completion joined"
  shows "(freeForAct apart \<and> \<not> freeForAct joined) \<and> completion apart < completion joined \<and> joined \<noteq> apart"
  using assms by blast

lemma a_divinely_impressed_representation_can_be_sufficient_for_recognition_while_its_receiver_lacks_essential_comprehension:
  fixes image :: "'form"
    and impressed recognizes exact :: "'form \<Rightarrow> bool"
  assumes "impressed image"
    "\<forall> f. impressed f \<longrightarrow> recognizes f"
    "\<not> exact image"
  shows "(recognizes image \<and> \<not> exact image) \<and> \<not> (\<forall> f. impressed f \<longrightarrow> exact f)"
  using assms by blast

lemma natural_recognition_of_an_angel_does_not_fulfil_either_perfect_angelic_knowledge_or_the_graced_vision_required_for_final_happiness:
  fixes soul :: "'soul"
    and recognizesAngel perfectlyKnowsAngel vision receivesGrace finalHappiness :: "'soul \<Rightarrow> bool"
  assumes "recognizesAngel soul \<and> \<not> perfectlyKnowsAngel soul"
    "\<not> receivesGrace soul"
    "\<forall> s. vision s \<longrightarrow> receivesGrace s"
    "\<forall> s. finalHappiness s \<longrightarrow> vision s"
  shows "(recognizesAngel soul \<and> \<not> perfectlyKnowsAngel soul) \<and> \<not> vision soul \<and> \<not> finalHappiness soul"
  using assms by blast

end
