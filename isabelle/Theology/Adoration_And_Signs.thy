theory Adoration_And_Signs
  imports Petition_And_Prayer
begin

lemma adoration_is_specified_by_the_recipient_of_reverence:
  fixes reveres :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and belongsToReligion :: "'a \<Rightarrow> bool"
    and worship :: "'a"
    and god :: "'p"
  assumes "reveres worship god"
    "\<forall> a. reveres a god \<longrightarrow> belongsToReligion a"
  shows "\<exists> a. reveres a god \<and> belongsToReligion a"
  using assms by blast

lemma the_sensible_gesture_can_recall_the_worshipper_to_inner_reverence:
  fixes perceived evokesAttention :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and inwardReverence :: "'p \<Rightarrow> bool"
    and worshipper :: "'p"
    and gesture :: "'s"
  assumes "perceived worshipper gesture"
    "\<forall> p s. perceived p s \<longrightarrow> evokesAttention p s"
    "\<forall> p s. evokesAttention p s \<longrightarrow> inwardReverence p"
  shows "inwardReverence worshipper"
  using assms by (rule an_outward_sign_can_dispose_the_person_to_inward_reverence)

lemma location_of_a_bodily_sign_does_not_locate_its_divine_object:
  fixes locatedAt :: "'a \<Rightarrow> 'l \<Rightarrow> bool"
    and objectConfinedTo :: "'a \<Rightarrow> 'l \<Rightarrow> bool"
    and gesture :: "'a"
    and place :: "'l"
  assumes "locatedAt gesture place"
    "\<forall> l. \<not> objectConfinedTo gesture l"
  shows "\<not> (\<forall> a l. locatedAt a l \<longrightarrow> objectConfinedTo a l)"
  using assms by blast

end
