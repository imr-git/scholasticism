theory Vainglory_And_Manifestation
  imports Ambition_And_Honor
begin

lemma seeking_recognition_of_a_nonexistent_good_fails_even_if_recognition_occurs:
  fixes recognized possessed soundObjectOfGlory :: "'g \<Rightarrow> bool"
    and excellence :: "'g"
  assumes "recognized excellence"
    "\<not> possessed excellence"
    "\<forall> g. soundObjectOfGlory g \<longrightarrow> possessed g"
  shows "\<exists> g. recognized g \<and> \<not> soundObjectOfGlory g"
  using assms by blast

lemma magnanimity_has_a_relation_to_glory_through_honor_and_praise:
  fixes honorOrPraise makesExcellenceKnown occasionsGlory :: "'a \<Rightarrow> bool"
    and acclaim :: "'a"
  assumes "honorOrPraise acclaim"
    "\<forall> a. honorOrPraise a \<longrightarrow> makesExcellenceKnown a"
    "\<forall> a. makesExcellenceKnown a \<longrightarrow> occasionsGlory a"
  shows "occasionsGlory acclaim"
  using assms by blast

lemma the_end_sought_in_glory_can_place_it_in_conflict_with_charity:
  fixes prefersGloryToGod opposedToCharity graveByEnd :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "prefersGloryToGod desire"
    "\<forall> a. prefersGloryToGod a \<longrightarrow> opposedToCharity a"
    "\<forall> a. opposedToCharity a \<longrightarrow> graveByEnd a"
  shows "graveByEnd desire"
  using assms by blast

lemma manifested_excellence_can_become_an_end_organizing_many_other_faults:
  fixes aimsAtRecognition servesVainglory :: "'a \<Rightarrow> bool"
    and boasting disobedience :: "'a"
  assumes "aimsAtRecognition boasting"
    "aimsAtRecognition disobedience"
    "\<forall> a. aimsAtRecognition a \<longrightarrow> servesVainglory a"
  shows "servesVainglory boasting \<and> servesVainglory disobedience"
  using assms by blast

lemma the_display_of_excellence_can_be_sought_directly_or_by_refusing_to_yield:
  fixes directDisplay resistsAnother servesDisplay :: "'a \<Rightarrow> bool"
    and boast obstinacy :: "'a"
  assumes "directDisplay boast"
    "resistsAnother obstinacy"
    "\<forall> a. directDisplay a \<longrightarrow> servesDisplay a"
    "\<forall> a. resistsAnother a \<longrightarrow> servesDisplay a"
  shows "servesDisplay boast \<and> servesDisplay obstinacy"
  using assms by blast

end
