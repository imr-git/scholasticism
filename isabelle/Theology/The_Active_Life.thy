theory The_Active_Life
  imports Contemplation_And_Its_Acts
begin

lemma virtues_ordering_outward_deeds_belong_to_active_life_in_their_own_work:
  fixes orderedByMoralVirtue outwardWork belongsToActiveLife :: "'a \<Rightarrow> bool"
    and duty :: "'a"
  assumes "orderedByMoralVirtue duty"
    "\<forall> a. orderedByMoralVirtue a \<longrightarrow> outwardWork a"
    "\<forall> a. outwardWork a \<longrightarrow> belongsToActiveLife a"
  shows "belongsToActiveLife duty"
  using assms by blast

lemma right_practical_counsel_takes_its_classification_from_the_action_it_directs:
  fixes directs :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and outward :: "'a \<Rightarrow> bool"
    and practical :: "'c \<Rightarrow> bool"
    and counsel :: "'c"
    and deed :: "'a"
  assumes "directs counsel deed"
    "outward deed"
    "\<forall> c a. directs c a \<longrightarrow> outward a \<longrightarrow> practical c"
  shows "practical counsel"
  using assms by blast

lemma teaching_can_have_a_contemplative_subject_and_an_active_addressee:
  fixes expresses :: "'s \<Rightarrow> 't \<Rightarrow> bool"
    and addresses :: "'s \<Rightarrow> 'h \<Rightarrow> bool"
    and contemplativeTruth :: "'t \<Rightarrow> bool"
    and teaching :: "'s"
    and truth :: "'t"
    and learner :: "'h"
  assumes "expresses teaching truth"
    "contemplativeTruth truth"
    "addresses teaching learner"
  shows "(\<exists> t. expresses teaching t \<and> contemplativeTruth t) \<and> (\<exists> h. addresses teaching h)"
  using assms by blast

lemma ministry_to_a_remediable_need_ceases_where_that_need_has_ceased:
  fixes unrelievedNeed relievesNeed :: "'t \<Rightarrow> bool"
    and fulfilled :: "'t"
  assumes "\<not> unrelievedNeed fulfilled"
    "\<forall> t. relievesNeed t \<longrightarrow> unrelievedNeed t"
  shows "\<not> relievesNeed fulfilled"
  using assms by blast

end
