theory Aquinas_TheReachOfAGuardiansOfficeAndTheRankOfItsHolder
  imports Aquinas_TheIndividualChargeAndTheGoodOfAWholeCommunity
begin

lemma superiority_to_another_guardian_does_not_place_an_angel_above_every_member_of_the_lowest_order:
  fixes greater lesser :: "'agent"
    and rank :: "'agent \<Rightarrow> 'rank"
    and lowest :: "'rank"
    and honor :: "'agent \<Rightarrow> nat"
  assumes "rank greater = lowest \<and> rank lesser = lowest"
    "honor lesser < honor greater"
  shows "(honor lesser < honor greater \<and> rank greater = rank lesser) \<and> \<not> (\<forall> x y. honor x < honor y \<longrightarrow> rank x \<noteq> rank y)"
  using assms by metis

lemma being_sent_for_the_good_of_the_heirs_of_salvation_does_not_assign_every_envoy_an_individual_ward:
  fixes prince :: "'agent"
    and sent forHeirs watchesPeople hasPersonalCharge :: "'agent \<Rightarrow> bool"
  assumes "sent prince \<and> watchesPeople prince"
    "\<forall> x. sent x \<longrightarrow> forHeirs x"
    "\<not> hasPersonalCharge prince"
  shows "(forHeirs prince \<and> watchesPeople prince) \<and> \<not> (\<forall> x. sent x \<longrightarrow> hasPersonalCharge x)"
  using assms by blast

lemma two_offices_can_supply_assistance_to_the_guardian_without_either_becoming_the_guardians_personal_assignment:
  fixes power virtue guard :: "'agent"
    and restrains worksWonder guardsPerson :: "'agent \<Rightarrow> bool"
    and aids :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "restrains power \<and> aids power guard"
    "worksWonder virtue \<and> aids virtue guard"
    "guardsPerson guard \<and> \<not> guardsPerson power"
    "power \<noteq> virtue"
  shows "(aids power guard \<and> aids virtue guard \<and> power \<noteq> virtue) \<and> \<not> (\<forall> x. aids x guard \<longrightarrow> guardsPerson x)"
  using assms by blast

lemma applying_the_name_angel_to_the_lowest_order_does_not_make_every_bearer_of_the_general_name_a_member_of_that_order:
  fixes lowest higher :: "'agent"
    and messenger inLast :: "'agent \<Rightarrow> bool"
  assumes "inLast lowest"
    "\<forall> a. inLast a \<longrightarrow> messenger a"
    "messenger higher \<and> \<not> inLast higher"
  shows "(messenger lowest \<and> messenger higher \<and> lowest \<noteq> higher) \<and> \<not> (\<forall> a. messenger a \<longrightarrow> inLast a)"
  using assms by metis

lemma an_office_over_a_people_and_an_office_over_one_person_differ_even_when_the_people_include_that_person:
  fixes guardian prince :: "'agent"
    and individual people :: "'charge"
    and charge :: "'agent \<Rightarrow> 'charge"
    and covers :: "'charge \<Rightarrow> 'charge \<Rightarrow> bool"
  assumes "charge guardian = individual"
    "charge prince = people"
    "individual \<noteq> people"
    "covers people individual"
  shows "(guardian \<noteq> prince \<and> covers (charge prince) (charge guardian)) \<and> \<not> (\<forall> x y. covers (charge x) (charge y) \<longrightarrow> x = y)"
  using guardianship_of_one_person_and_of_a_people_have_different_scope[where guardian=guardian and prince=prince and individual=individual and community=people and charge=charge, OF assms(1-3)] assms(1,2,4) by metis

lemma distinct_personal_offices_and_unequal_honor_can_belong_to_two_guardians_classified_in_one_order:
  fixes high low :: "'agent"
    and rank office :: "'agent \<Rightarrow> 'kind"
    and last :: "'kind"
    and honor :: "'agent \<Rightarrow> nat"
  assumes "rank high = last"
    "rank low = last"
    "office high \<noteq> office low"
    "honor low < honor high"
  shows "(rank high = rank low \<and> high \<noteq> low \<and> honor low < honor high) \<and> \<not> (\<forall> a b. rank a = rank b \<longrightarrow> office a = office b)"
  using a_broad_classification_of_two_angels_can_be_correct_even_if_it_does_not_recover_each_members_proper_office[where first=high and second=low and rank=rank and office=office and group=last, OF assms(1-3)] assms(4) by blast

lemma an_outward_minister_with_a_common_charge_is_a_counterexample_to_identifying_every_external_mission_with_personal_guardianship:
  fixes envoy :: "'agent"
    and first second :: "'person"
    and sent :: "'agent \<Rightarrow> bool"
    and benefits individual :: "'agent \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "sent envoy"
    "benefits envoy first \<and> benefits envoy second"
    "\<not> individual envoy first"
    "first \<noteq> second"
  shows "(\<exists> a p q. sent a \<and> p \<noteq> q \<and> benefits a p \<and> benefits a q) \<and> \<not> (\<forall> a p. sent a \<longrightarrow> benefits a p \<longrightarrow> individual a p)"
  using assms by blast

lemma exercising_the_gift_associated_with_powers_can_leave_the_personal_guardian_in_a_different_order:
  fixes powers last :: "'order"
    and restraint :: "'gift"
    and has namedFor executes :: "'order \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes "namedFor powers restraint"
    "has last restraint"
    "last \<noteq> powers"
    "\<forall> r g. has r g \<longrightarrow> executes r g"
  shows "(namedFor powers restraint \<and> executes last restraint \<and> last \<noteq> powers) \<and> \<not> (\<forall> x. has x restraint \<longrightarrow> x = powers) \<and> \<not> (\<forall> x. executes x restraint \<longrightarrow> x = powers)"
  using a_gift_that_names_one_order_can_belong_to_another_order[where cherub=powers and seraph=last and knowledge=restraint and has=has and namedFor=namedFor, OF assms(1-3)] assms(2-4) by blast

end
