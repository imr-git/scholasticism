theory Aquinas_FiveExecutingOrdersAndTheTwoReadingsOfDanielsThousands
  imports Aquinas_SeeingTheKingAndBeingEntrustedWithHisCounsel
begin

lemma the_division_of_the_court_into_attendants_and_ministers_does_not_make_every_minister_an_outward_executor:
  fixes dominion :: "'agent"
    and attends serves executes :: "'agent \<Rightarrow> bool"
  assumes "\<forall> x. attends x \<or> serves x"
    "\<not> attends dominion"
    "\<not> executes dominion"
  shows "(serves dominion \<and> \<not> executes dominion) \<and> \<not> (\<forall> x. serves x \<longrightarrow> executes x)"
  using assms by blast

lemma a_comparison_of_the_number_of_individuals_does_not_settle_which_entire_orders_are_sent:
  fixes executingMembers remainingMembers :: "nat"
  assumes "executingMembers = 5 * 2 \<and> remainingMembers = 4 * 1"
  shows "remainingMembers < executingMembers \<and> (4::nat) < 5 \<and> executingMembers \<noteq> 5"
  using assms by auto

lemma being_free_of_servile_subjection_excludes_execution_by_a_dominion_on_the_stated_meaning_of_that_office:
  fixes dominion god :: "'agent"
    and outward servile :: "'agent \<Rightarrow> bool"
    and underAuthority :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "\<not> servile dominion"
    "\<forall> x. outward x \<longrightarrow> servile x"
    "underAuthority dominion god"
  shows "(underAuthority dominion god \<and> \<not> outward dominion) \<and> \<not> (\<forall> x. underAuthority x god \<longrightarrow> outward x)"
  using assms by blast

fun executes_mission_112 :: "angelic_choir \<Rightarrow> bool" where
  "executes_mission_112 Lombard_Virtues = True"
| "executes_mission_112 Lombard_Powers = True"
| "executes_mission_112 Lombard_Principalities = True"
| "executes_mission_112 Lombard_Archangels = True"
| "executes_mission_112 Lombard_Angels = True"
| "executes_mission_112 x = False"

fun ministers_in_either_way_112 :: "angelic_choir \<Rightarrow> bool" where
  "ministers_in_either_way_112 Lombard_Dominations = True"
| "ministers_in_either_way_112 x = executes_mission_112 x"

lemma the_five_orders_whose_names_express_execution_and_the_six_that_minister_are_counted_from_the_same_nine_names:
  shows "(\<forall>x. x \<in> set dionysian_ranking) \<and> length (filter executes_mission_112 dionysian_ranking) = 5 \<and> length (filter ministers_in_either_way_112 dionysian_ranking) = 6 \<and> filter (\<lambda>x. \<not> ministers_in_either_way_112 x) dionysian_ranking = [Lombard_Seraphim,Lombard_Cherubim,Lombard_Thrones]"
  using the_nine_named_orders_agree_in_membership_but_principalities_and_virtues_exchange_places_in_the_two_lists by (simp add: dionysian_ranking_def)

lemma the_architect_can_direct_a_piece_of_work_without_being_sent_to_perform_its_manual_execution:
  fixes architect worker :: "'agent"
    and gives executes sent serves :: "'agent \<Rightarrow> bool"
  assumes "gives architect"
    "\<not> executes architect"
    "executes worker"
    "\<forall> x. sent x \<longleftrightarrow> executes x"
    "\<forall> x. gives x \<or> executes x \<longrightarrow> serves x"
  shows "(serves architect \<and> \<not> sent architect) \<and> (serves worker \<and> sent worker) \<and> architect \<noteq> worker"
  using directing_execution_and_being_sent_to_execute_differ[where dominion=architect and messenger=worker and givesOrders=gives and executes=executes and sentOut=sent, OF assms(1-4)] assms(3,5) by metis

lemma partitively_counting_thousands_leaves_the_number_of_groups_open_while_giving_a_definite_number_to_the_attendants:
  fixes bound :: "nat"
  shows "\<exists> (groups::nat) total. 0 < groups \<and> total = 1000 * groups \<and> bound < total"
  by (rule exI[where x="bound + 1"]; rule exI[where x="1000 * (bound + 1)"]; simp)

lemma including_the_thousand_multiplier_in_daniels_second_expression_changes_equality_to_a_thousandfold_excess:
  shows "((1000 :: nat) * 1000 = 10 * 100 * 1000) \<and> ((10 :: nat) * 1000 * 100 * 1000 = 1000 * (1000 * 1000)) \<and> ((1000 :: nat) * 1000 < 10 * 1000 * 100 * 1000)"
  by simp

lemma more_individuals_in_each_higher_order_can_reverse_the_inequality_between_the_counts_of_orders:
  fixes lower higher :: "nat"
  assumes "2 * lower < higher"
  shows "(3 :: nat) < 6 \<and> 6 * lower < 3 * higher"
  using assms by (auto; linarith)

end
