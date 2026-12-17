theory Aquinas_OneDirectionForDifferentMovementsAndOpposedMeans
  imports Aquinas_HealthPossessionAndTheOrderOfAnArmy
begin

lemma one_plan_can_assign_a_defeasible_cause_to_one_effect_and_a_necessary_cause_to_another:
  fixes first second :: "'event"
    and plannedNec plannedCont occursNec occursCont :: "'event \<Rightarrow> bool"
    and assigned :: "'cause \<Rightarrow> 'event \<Rightarrow> bool"
    and necessary contingent :: "'cause \<Rightarrow> bool"
  assumes "\<forall> x. plannedNec x \<longrightarrow> (\<exists> c. assigned c x \<and> necessary c)"
    "\<forall> x. plannedCont x \<longrightarrow> (\<exists> c. assigned c x \<and> contingent c)"
    "\<forall> c x. assigned c x \<longrightarrow> (necessary c \<longrightarrow> occursNec x) \<and> (contingent c \<longrightarrow> occursCont x)"
    "plannedNec first \<and> plannedCont second"
    "\<forall> x. occursNec x \<longrightarrow> \<not> occursCont x"
  shows "(occursNec first \<and> occursCont second) \<and> first \<noteq> second"
  using providence_orders_different_modes_of_event[where plannedNec=plannedNec and plannedCont=plannedCont and occursNec=occursNec and occursCont=occursCont and assigned=assigned and necessary=necessary and contingent=contingent] assms by blast

lemma opposition_between_immediate_tendencies_can_occur_even_where_neither_lack_of_skill_nor_lack_of_power_is_granted_to_the_governor:
  fixes hot cold :: "'thing"
    and near far :: "'thing \<Rightarrow> 'end"
    and unskilled weak :: "bool"
  assumes "\<not> unskilled \<and> \<not> weak"
    "near hot \<noteq> near cold"
    "far hot = far cold"
  shows "(near hot \<noteq> near cold \<and> far hot = far cold) \<and> \<not> ((near hot \<noteq> near cold) \<longrightarrow> (unskilled \<or> weak))"
  using assms by blast

lemma a_companion_who_can_lift_one_who_falls_exemplifies_the_advantage_of_two_in_a_need_that_a_single_person_cannot_meet:
  fixes lifting :: "'need"
    and alone pair fullyAble :: "'need \<Rightarrow> bool"
  assumes "\<not> alone lifting"
    "pair lifting"
    "\<forall> n. fullyAble n"
  shows "(\<exists> n. pair n \<and> \<not> alone n) \<and> \<not> (\<exists> n. pair n \<and> \<not> fullyAble n)"
  using assms by blast

lemma the_unique_divine_lord_excludes_two_independent_divine_governors_without_excluding_the_personal_distinctions_in_pauls_confession:
  fixes lord :: "'being"
    and divine independentRuler :: "'being \<Rightarrow> bool"
  assumes "divine lord \<and> (\<forall> b. divine b \<longrightarrow> b = lord)"
    "\<forall> b. independentRuler b \<longrightarrow> divine b"
    "independentRuler lord"
  shows "(\<exists> b. independentRuler b) \<and> \<not> (\<exists> a b. independentRuler a \<and> independentRuler b \<and> a \<noteq> b)"
  using the_shema_confesses_one_lord_and_excludes_two_distinct_strictly_divine_subjects_on_that_reading[where lord=lord and divine=divine, OF assms(1)] assms(2,3) by blast

lemma a_coordination_required_between_distinct_supreme_governors_would_deprive_each_of_the_claim_to_be_an_underived_unifier:
  fixes god :: "'being"
    and orders ultimate :: "'being \<Rightarrow> bool"
    and concord :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "\<forall> x y. orders x \<longrightarrow> orders y \<longrightarrow> x \<noteq> y \<longrightarrow> concord x y"
    "\<forall> x y. concord x y \<longrightarrow> \<not> ultimate x"
    "orders god \<and> ultimate god"
  shows "(\<forall> p. orders p \<longrightarrow> p = god) \<and> \<not> (\<exists> x y. orders x \<and> orders y \<and> x \<noteq> y)"
  using one_common_order_demands_a_primary_uniting_cause_on_the_articles_causal_principle[where orders=orders and ultimate=ultimate and coordinated=concord, OF assms(1,2)] assms(3) by metis

lemma the_unity_sought_by_a_composite_depends_on_the_continuance_of_the_parts_as_one_whole:
  fixes intact dissolved :: "'stage"
    and partsPresent united lives :: "'stage \<Rightarrow> bool"
  assumes "partsPresent intact \<and> partsPresent dissolved"
    "united intact \<and> \<not> united dissolved"
    "lives intact"
    "\<forall> t. lives t \<longrightarrow> united t"
  shows "(lives intact \<and> \<not> lives dissolved) \<and> \<not> (\<forall> t. partsPresent t \<longrightarrow> lives t)"
  using assms by blast

lemma different_receivers_can_have_different_motions_under_one_mover_without_a_difference_in_the_identity_of_the_mover:
  fixes a b :: "'effect"
    and origin :: "'effect \<Rightarrow> 'source"
    and received :: "'effect \<Rightarrow> 'mode"
  assumes "origin a = origin b"
    "received a \<noteq> received b"
  shows "a \<noteq> b \<and> \<not> (\<forall> x y. origin x = origin y \<longrightarrow> received x = received y)"
  using assms by blast

lemma the_two_things_which_disagree_in_their_immediate_ends_can_still_agree_as_to_one_last_end:
  fixes a b :: "'thing"
    and immediate ultimate :: "'thing \<Rightarrow> 'goal"
  assumes "immediate a \<noteq> immediate b"
    "ultimate a = ultimate b"
  shows "(immediate a \<noteq> immediate b \<and> ultimate a = ultimate b) \<and> \<not> (\<forall> x y. ultimate x = ultimate y \<longrightarrow> immediate x = immediate y)"
  using assms by blast

lemma the_addition_of_a_particular_good_can_meet_an_outstanding_need_while_nothing_needed_can_be_added_to_an_all_sufficient_good:
  fixes burden :: "'need"
    and alone pair complete :: "'need \<Rightarrow> bool"
  assumes "\<not> alone burden"
    "pair burden"
    "\<forall> n. complete n"
  shows "(\<exists> n. pair n \<and> \<not> alone n) \<and> (\<forall> n. pair n \<longrightarrow> complete n) \<and> \<not> (\<exists> n. pair n \<and> \<not> complete n)"
  using a_companion_who_can_lift_one_who_falls_exemplifies_the_advantage_of_two_in_a_need_that_a_single_person_cannot_meet[where lifting=burden and alone=alone and pair=pair and fullyAble=complete, OF assms] assms(3) by blast

end
