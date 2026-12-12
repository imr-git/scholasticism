theory Hope_And_Its_Object
  imports Faith_Precepts
begin


record 'g hope_prospect =
  prospect_good :: "'g \<Rightarrow> bool"
  prospect_future :: "'g \<Rightarrow> bool"
  prospect_arduous :: "'g \<Rightarrow> bool"
  prospect_possible :: "'g \<Rightarrow> bool"

definition hope_object :: "'g hope_prospect \<Rightarrow> 'g \<Rightarrow> bool" where
  "hope_object p g \<longleftrightarrow> prospect_good p g \<and> prospect_future p g \<and>
                      prospect_arduous p g \<and> prospect_possible p g"

lemma divine_help_makes_an_arduous_future_good_eligible_for_hope:
  assumes "prospect_good p g" "prospect_future p g" "prospect_arduous p g"
    "byDivineAid g" "\<And>x. byDivineAid x \<Longrightarrow> prospect_possible p x"
  shows "hope_object p g"
  using assms unfolding hope_object_def by blast

lemma infinite_goodness_selects_the_principal_end_of_hope:
  fixes proportionate :: "'g \<Rightarrow> bool"
    and principal beatitude :: "'g"
  assumes "proportionate principal"
    "\<forall> g. proportionate g \<longrightarrow> g = beatitude"
  shows "principal = beatitude"
  using assms by blast

lemma union_in_love_extends_hope_to_anothers_beatitude:
  fixes united :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and ownGood :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and hopesFor :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and person friend :: "'a"
    and beatitudeOfFriend :: "'g"
  assumes "united person friend"
    "ownGood friend beatitudeOfFriend"
    "\<forall> a b g. united a b \<longrightarrow> ownGood b g \<longrightarrow> ownGood a g"
    "\<forall> g. ownGood person g \<longrightarrow> hopesFor person g"
  shows "hopesFor person beatitudeOfFriend"
  using assms by blast

lemma a_secondary_helper_can_serve_the_same_ultimate_good:
  fixes assistsIn :: "'h \<Rightarrow> 'g \<Rightarrow> bool"
    and orderedTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and helper :: "'h"
    and means endGood :: "'g"
  assumes "assistsIn helper means"
    "orderedTo means endGood"
  shows "\<exists> g. assistsIn helper g \<and> orderedTo g endGood"
  using assms by blast

lemma the_object_in_virtue_of_which_hope_is_good_is_divine:
  fixes formalObject :: "'v \<Rightarrow> 'g"
    and reachesGod theological :: "'v \<Rightarrow> bool"
    and hope :: "'v"
    and god :: "'g"
  assumes "reachesGod hope"
    "\<forall> v. reachesGod v \<longrightarrow> formalObject v = god"
    "\<forall> v. formalObject v = god \<longrightarrow> theological v"
  shows "theological hope"
  using assms by blast

lemma a_common_divine_object_allows_distinct_modes_of_adherence:
  fixes objectOf :: "'v \<Rightarrow> 'o"
    and mode :: "'v \<Rightarrow> 'm"
    and faith hope :: "'v"
  assumes "objectOf faith = objectOf hope"
    "mode faith \<noteq> mode hope"
  shows "objectOf faith = objectOf hope \<and> faith \<noteq> hope"
  using assms by metis

lemma hope_for_an_unseen_end_presupposes_belief_in_its_possibility:
  fixes hopes apprehendsPromisedPossibility believesPromise :: "'a \<Rightarrow> bool"
    and pilgrim :: "'a"
  assumes "hopes pilgrim"
    "\<forall> x. hopes x \<longrightarrow> apprehendsPromisedPossibility x"
    "\<forall> x. apprehendsPromisedPossibility x \<longrightarrow> believesPromise x"
  shows "believesPromise pilgrim"
  using assms by blast

lemma order_of_origin_and_order_of_perfection_can_run_in_reverse:
  fixes disposesTo perfects :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and hope charity :: "'v"
  assumes "disposesTo hope charity"
    "perfects charity hope"
    "\<forall> v. \<not> disposesTo v v"
  shows "hope \<noteq> charity \<and> perfects charity hope"
  using assms by metis

end
