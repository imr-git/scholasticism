theory Aquinas_TheEndOfEachPartAndTheGoodOfTheCreatedWhole
  imports Aquinas_SharedBeingAndTheGoodnessOfCorporealCreatures
begin

lemma creating_things_that_they_may_be_excludes_a_further_end_only_if_each_things_good_is_its_exclusive_end:
  fixes body being goodness :: "'kind"
    and aimedAt :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "aimedAt body being"
    "being \<noteq> goodness"
    "\<forall> w x y. aimedAt w x \<longrightarrow> aimedAt w y \<longrightarrow> x = y"
  shows "aimedAt body being \<and> \<not> aimedAt body goodness"
  using assms by blast

lemma ordering_a_bodily_creature_to_a_higher_created_nature_excludes_its_divine_end_only_if_every_end_must_be_immediate:
  fixes body spirit god :: "'kind"
    and nextEnd :: "'kind \<Rightarrow> 'kind"
    and aimedAt :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "nextEnd body = spirit"
    "spirit \<noteq> god"
    "\<forall> a e. aimedAt a e \<longrightarrow> nextEnd a = e"
  shows "\<not> aimedAt body god"
  using assms by auto

lemma an_inequality_in_first_gifts_requires_preceding_unequal_merits_only_after_a_rule_of_repayment_is_extended_to_original_institution:
  fixes lower higher :: "'person"
    and allotment choice :: "'person \<Rightarrow> 'kind"
    and merit :: "'person \<Rightarrow> nat"
  assumes "allotment lower \<noteq> allotment higher"
    "\<forall> p q. merit p = merit q \<longrightarrow> allotment p = allotment q"
    "\<forall> p q. choice p = choice q \<longrightarrow> merit p = merit q"
  shows "merit lower \<noteq> merit higher \<and> choice lower \<noteq> choice higher"
  using assms by blast

lemma the_universal_scope_of_the_lords_work_for_himself_includes_a_corporeal_work_when_divine_goodness_is_its_ultimate_end:
  fixes body :: "'kind"
    and made forHim aimsGoodness conscious :: "'kind \<Rightarrow> bool"
  assumes "made body"
    "\<forall> x. made x \<longrightarrow> forHim x"
    "\<forall> x. forHim x \<longrightarrow> aimsGoodness x"
    "\<not> conscious body"
  shows "(aimsGoodness body \<and> \<not> conscious body) \<and> \<not> (\<forall> x. aimsGoodness x \<longrightarrow> conscious x)"
  using assms by blast

lemma genesis_conflicts_with_an_exclusively_penal_first_intention_once_its_judgment_of_goodness_is_read_as_a_reason_for_creation:
  fixes creature itsGood anothersPenalty :: "'kind"
    and approved :: "'kind \<Rightarrow> bool"
    and reason :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "approved creature"
    "\<forall> c. approved c \<longrightarrow> reason c itsGood"
    "itsGood \<noteq> anothersPenalty"
  shows "reason creature itsGood \<and> \<not> (\<forall> r. reason creature r \<longrightarrow> r = anothersPenalty)"
  using assms by blast

lemma the_number_of_suns_would_follow_the_number_of_offenders_if_each_required_one_solar_body_and_no_further_sun_were_intended:
  fixes countSuns :: "nat \<Rightarrow> nat"
  assumes "countSuns 0 = 0"
    "\<forall> n. countSuns (n + 1) = countSuns n + 1"
  shows "(countSuns 1 = 1 \<and> countSuns 100 = 100) \<and> countSuns 1 \<noteq> countSuns 100"
  proof -
  note h = augustines_hundred_suns_follow_only_if_similar_prior_offenses_each_require_their_own_sun[where countSuns=countSuns, OF assms]
  have first: "countSuns 1 = 1" using assms(2)[rule_format, of 0] assms(1) by simp
  show ?thesis using h first by auto
qed

lemma an_assignment_of_different_bodies_to_prior_conditions_and_an_intended_good_of_the_material_universe_can_hold_together:
  fixes allocation totality :: "'kind"
    and penal goodOfAll :: "'kind \<Rightarrow> bool"
  assumes "penal allocation"
    "goodOfAll totality"
    "\<not> penal totality"
  shows "(allocation \<noteq> totality \<and> goodOfAll totality) \<and> \<not> (\<forall> x. penal allocation \<longrightarrow> goodOfAll x \<longrightarrow> penal x)"
  using an_explanation_of_bodily_diversity_by_desert_need_not_make_punishment_the_only_end_of_the_entire_bodily_creation[where distribution=allocation and whole=totality and penal=penal and goodOfAll=goodOfAll] assms by blast

lemma the_good_of_each_operation_and_the_contribution_of_the_part_to_the_whole_can_have_one_further_end:
  fixes body :: "'person"
    and act higher perfection god :: "'kind"
    and contribution :: "'person \<Rightarrow> 'kind"
    and bodily :: "'person \<Rightarrow> bool"
    and orderedTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and perfectsWhole :: "'kind \<Rightarrow> bool"
  assumes "bodily body"
    "contribution body = act"
    "orderedTo act higher"
    "orderedTo higher perfection"
    "\<forall> x. bodily x \<longrightarrow> perfectsWhole (contribution x)"
    "\<forall> c. perfectsWhole c \<longrightarrow> orderedTo c god"
  shows "(orderedTo act higher \<and> orderedTo higher perfection) \<and> orderedTo act god"
  using corporeal_creation_has_an_intended_final_good[where god=god and bodily=bodily and contribution=contribution and perfectsWhole=perfectsWhole and orderedTo=orderedTo, OF assms(5,6)] assms(1,2,3,4) by auto

lemma representation_of_divine_goodness_by_a_body_and_rational_attainment_in_knowledge_and_love_are_distinct_ways_of_being_ordered_to_god:
  fixes body mind :: "'person"
    and represents rational knowsAndLoves ordered :: "'person \<Rightarrow> bool"
  assumes "represents body \<and> represents mind"
    "\<forall> x. represents x \<longrightarrow> ordered x"
    "knowsAndLoves mind"
    "\<forall> x. knowsAndLoves x \<longrightarrow> rational x"
    "\<not> rational body"
  shows "(ordered body \<and> ordered mind) \<and> knowsAndLoves mind \<and> \<not> knowsAndLoves body \<and> \<not> (\<forall> x. ordered x \<longrightarrow> knowsAndLoves x)"
  using assms by blast

lemma a_creatures_being_can_be_willed_for_itself_and_as_a_representation_of_divine_goodness:
  fixes creature :: "'kind"
    and intendedExists represents intentionForGoodness :: "'kind \<Rightarrow> bool"
  assumes "intendedExists creature"
    "intendedExists creature \<longrightarrow> represents creature"
    "\<forall> c. intendedExists c \<longrightarrow> represents c \<longrightarrow> intentionForGoodness c"
  shows "(intendedExists creature \<and> intentionForGoodness creature) \<and> \<not> (\<forall> c. intendedExists c \<longrightarrow> \<not> intentionForGoodness c)"
  using assms by blast

lemma an_immediate_end_in_the_service_of_a_spiritual_creature_can_convey_order_to_its_ultimate_good:
  fixes body spirit god :: "'kind"
    and serves :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and ultimate :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "serves body spirit"
    "ultimate spirit god"
    "\<forall> a b c. serves a b \<longrightarrow> ultimate b c \<longrightarrow> ultimate a c"
    "spirit \<noteq> god"
  shows "(serves body spirit \<and> ultimate body god) \<and> spirit \<noteq> god"
  using assms by blast

lemma equal_stones_can_receive_different_positions_when_the_good_of_the_building_requires_distinct_places_before_any_merit:
  fixes a b :: "'kind"
    and stoneKind position :: "'kind \<Rightarrow> 'kind"
    and desert :: "'kind \<Rightarrow> nat"
    and achievesPlan :: "bool"
  assumes "stoneKind a = stoneKind b"
    "desert a = desert b"
    "achievesPlan"
    "achievesPlan \<longrightarrow> position a \<noteq> position b"
  shows "(stoneKind a = stoneKind b \<and> position a \<noteq> position b) \<and> \<not> (\<forall> x y. position x \<noteq> position y \<longrightarrow> desert x \<noteq> desert y)"
  using assms by blast

end
