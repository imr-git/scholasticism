theory Aquinas_FrequencyIndividualsAndOrdersInTheAngelicFall
  imports Aquinas_PersuasionAtOneInstantAndResponsibilityForConsent
begin

lemma more_ways_of_missing_a_target_do_not_alone_imply_more_actual_misses_than_hits:
  fixes mistakeKinds rightKinds actualFaults actualGood :: "nat"
  assumes "mistakeKinds = 2 \<and> rightKinds = 1"
    "actualFaults = 1 \<and> actualGood = 3"
  shows "rightKinds < mistakeKinds \<and> actualFaults < actualGood \<and> \<not> (rightKinds < mistakeKinds \<longrightarrow> actualGood < actualFaults)"
  using assms by auto

lemma neither_an_arbitrarily_large_number_of_fools_nor_a_shared_definition_of_fault_decides_the_comparative_number_of_fallen_angels:
  fixes bound :: "nat"
  shows "\<exists> (fools::nat) (wise::nat) (angelFallen::nat) (angelFaithful::nat). bound < fools \<and> fools < wise \<and> angelFallen < angelFaithful"
  proof -
    show ?thesis by (rule exI[of _ "bound + 1"], rule exI[of _ "bound + 2"], rule exI[of _ "1::nat"], rule exI[of _ "2::nat"], simp)
  qed

lemma a_majority_of_faithful_individuals_can_coexist_with_a_fallen_member_in_every_order:
  fixes faithfulPerOrder fallenPerOrder orders :: "nat"
  assumes "faithfulPerOrder = 2 \<and> fallenPerOrder = 1"
    "orders = 9"
  shows "(0 < fallenPerOrder \<and> orders * fallenPerOrder < orders * faithfulPerOrder) \<and> orders * fallenPerOrder = 9"
  using assms by auto

lemma elishas_assurance_gives_a_numerical_comparison_of_angelic_parties_only_under_the_interpretation_that_identifies_both_sides:
  fixes withProphet withEnemy faithful fallen :: "nat"
  assumes "withEnemy < withProphet"
    "faithful = withProphet \<and> fallen = withEnemy"
  shows "fallen < faithful \<and> \<not> faithful \<le> fallen"
  using assms by auto

lemma the_majority_conclusion_requires_a_frequency_premise_for_the_ordinary_angelic_inclination_as_well_as_the_classification_of_sin_as_contrary_to_it:
  fixes ordinary exceptional :: "'kind"
    and frequency :: "'kind \<Rightarrow> nat"
    and faithful fallen :: "nat"
  assumes "frequency ordinary = faithful \<and> frequency exceptional = fallen"
    "frequency exceptional < frequency ordinary"
  shows "fallen < faithful \<and> \<not> (faithful \<le> fallen)"
  proof -
    have a: "frequency ordinary = faithful" and b: "frequency exceptional = fallen" using assms(1) by blast+
    have lt: "fallen < faithful" using rarity_of_what_is_contrary_to_inclination[where regular=ordinary and exceptional=exceptional and frequency=frequency and steadfast=faithful and fallen=fallen, OF a b assms(2)] .
    show ?thesis using lt by simp
  qed

lemma the_sensory_route_by_which_many_humans_abandon_rational_good_supplies_no_corresponding_frequency_rule_for_purely_intellectual_angels:
  fixes human angel :: "'person"
    and senses followsSensory :: "'person \<Rightarrow> bool"
  assumes "followsSensory human"
    "\<forall> p. followsSensory p \<longrightarrow> senses p"
    "\<not> senses angel"
  shows "(senses human \<and> \<not> followsSensory angel) \<and> human \<noteq> angel"
  using assms by metis

lemma fall_from_every_order_and_fall_from_the_lowest_order_alone_are_distinct_hypotheses_even_with_the_same_number_of_fallen_persons:
  fixes lowerOnly higherFromLowest higherFromOthers total :: "nat"
  assumes "lowerOnly = total"
    "higherFromLowest + higherFromOthers = total"
    "0 < higherFromOthers"
  shows "higherFromLowest < lowerOnly \<and> higherFromLowest + higherFromOthers = lowerOnly"
  using assms by auto

lemma scriptures_use_of_titles_from_knowledge_and_power_does_not_establish_that_no_fallen_angel_ever_belonged_to_an_order_named_for_charity_or_indwelling:
  fixes rebel :: "'person"
    and knowledge sin charity cherubic seraphic indwelling throne :: "'person \<Rightarrow> bool"
  assumes "knowledge rebel \<and> sin rebel"
    "\<forall> p. knowledge p \<longrightarrow> cherubic p"
    "\<forall> p. seraphic p \<longrightarrow> charity p"
    "\<forall> p. charity p \<longrightarrow> \<not> sin p"
    "\<forall> p. throne p \<longrightarrow> indwelling p"
    "\<forall> p. indwelling p \<longrightarrow> \<not> sin p"
  shows "(cherubic rebel \<and> \<not> seraphic rebel) \<and> \<not> throne rebel"
  using knowledge_can_remain_in_the_rebel_while_the_charity_signified_by_seraph_cannot_coexist_with_mortal_sin[where rebel=rebel and knowledge=knowledge and sin=sin and charity=charity and cherubicDescription=cherubic and seraphicDescription=seraphic, OF assms(1,2,3,4)] assms(1,5,6) by blast

end
