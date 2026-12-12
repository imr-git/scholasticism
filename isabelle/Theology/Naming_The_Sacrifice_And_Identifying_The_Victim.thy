theory Naming_The_Sacrifice_And_Identifying_The_Victim
  imports Public_Judgment_And_The_Duty_Of_An_Office
begin

lemma one_unrepeatable_oblation_in_hebrews_rules_out_another_immolation_in_the_sense_of_a_second_historical_offering:
  fixes cross altar :: "'e"
    and historicalOffering immolation :: "'e \<Rightarrow> bool"
  assumes "historicalOffering cross"
    "altar \<noteq> cross"
    "\<forall> a b. historicalOffering a \<longrightarrow> historicalOffering b \<longrightarrow> a = b"
    "\<forall> a. immolation a \<longrightarrow> historicalOffering a"
  shows "\<not> immolation altar"
  using assms by blast

lemma many_altars_do_not_multiply_sacrificial_victims_when_the_offered_body_is_the_same:
  fixes here there :: "'l"
    and bodyAt :: "'l \<Rightarrow> 'b"
    and body :: "'b"
    and victimOf :: "'b \<Rightarrow> 'v"
  assumes "here \<noteq> there"
    "bodyAt here = body"
    "bodyAt there = body"
  shows "\<exists> a b. a \<noteq> b \<and> victimOf (bodyAt a) = victimOf (bodyAt b)"
  by (rule distinct_altars_can_offer_one_victim_because_the_victim_is_identified_by_the_body_offered[where first=here and second=there and bodyAt=bodyAt and oneBody=body and victimOf=victimOf, OF assms(1-3)])

lemma absence_of_a_second_crucifixion_rules_out_immolation_only_when_crucifixion_is_required_of_every_use_of_the_name:
  fixes cross celebration :: "'e"
    and crucifixion immolation :: "'e \<Rightarrow> bool"
  assumes "crucifixion cross \<and> immolation cross"
    "\<not> crucifixion celebration"
    "\<forall> e. immolation e \<longrightarrow> crucifixion e"
  shows "immolation cross \<and> \<not> immolation celebration"
  using assms by blast

lemma the_altars_relation_to_the_cross_and_the_celebrations_relation_to_the_passion_ground_a_representative_use_of_both_names:
  fixes altar cross rite passion :: "'s"
    and represents :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and properName :: "'s \<Rightarrow> 's"
    and bearsName :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "represents altar cross"
    "represents rite passion"
    "\<forall> x y. represents x y \<longrightarrow> bearsName x (properName y)"
  shows "bearsName altar (properName cross) \<and> bearsName rite (properName passion)"
  using assms by blast

lemma augustines_identity_of_priest_and_victim_would_exclude_the_celebration_if_identity_were_required_of_the_visible_minister:
  fixes rite :: "'c"
    and visiblePriest victim :: "'c \<Rightarrow> 'p"
    and immolation :: "'c \<Rightarrow> bool"
  assumes "visiblePriest rite \<noteq> victim rite"
    "\<forall> c. immolation c \<longrightarrow> visiblePriest c = victim c"
  shows "\<not> immolation rite"
  using assms by blast

lemma identity_of_priest_and_victim_can_hold_of_the_represented_principal_while_the_visible_celebrant_remains_distinct:
  fixes celebrant christ victim :: "'p"
    and represents :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "represents celebrant christ"
    "victim = christ"
    "celebrant \<noteq> christ"
  shows "(represents celebrant victim \<and> celebrant \<noteq> victim) \<and> \<not> (\<forall> p q. represents p q \<longrightarrow> p = q)"
  using assms by metis

lemma two_sacramental_commemorations_of_one_immolation_do_not_entail_two_historical_immolations:
  fixes first second :: "'a"
    and cross :: "'e"
    and remembered :: "'a \<Rightarrow> 'e"
  assumes "first \<noteq> second"
    "remembered first = cross"
    "remembered second = cross"
  shows "remembered first = remembered second \<and> \<not> (\<forall> a b. remembered a = remembered b \<longrightarrow> a = b)"
proof -
  have h: "\<not> (\<forall>a b. remembered a = remembered b \<longrightarrow> a = b)" by (rule repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations[where first=first and second=second and cross=cross and represents=remembered, OF assms(1-3)])
  from h assms(2,3) show ?thesis by simp
qed

lemma the_ancient_figure_and_the_eucharistic_celebration_can_both_bear_the_name_of_the_passion_while_differing_in_communicating_its_fruit:
  fixes eucharist figure :: "'r"
    and represents communicates calledSacrifice :: "'r \<Rightarrow> bool"
  assumes "represents eucharist"
    "communicates eucharist"
    "represents figure"
    "\<not> communicates figure"
    "\<forall> r. represents r \<longrightarrow> calledSacrifice r"
  shows "(calledSacrifice eucharist \<and> communicates eucharist) \<and> (calledSacrifice figure \<and> \<not> communicates figure) \<and> \<not> (\<forall> r. represents r \<longrightarrow> communicates r)"
proof -
  have cases: "(\<exists>x. represents x \<and> communicates x) \<and> (\<exists>y. represents y \<and> \<not> communicates y)" by (rule representation_and_application_supply_distinct_grounds_for_sacrificial_predication[where eucharist=eucharist and ancientSign=figure and representsPassion=represents and appliesItsFruit=communicates, OF assms(1-4)])
  have no: "\<not> (\<forall>r. represents r \<longrightarrow> communicates r)" using cases by blast
  have first: "calledSacrifice eucharist \<and> communicates eucharist" using assms(1,2,5) by blast
  have second: "calledSacrifice figure \<and> \<not> communicates figure" using assms(3,4,5) by blast
  show ?thesis by (rule conjI[OF first conjI[OF second no]])
qed

end
