theory Aquinas_HealthPossessionAndTheOrderOfAnArmy
  imports Aquinas_TheOrderOfTheHouseAndTheScopeOfProvidence
begin

lemma the_health_attained_in_a_patient_supplies_one_mode_of_attainment_but_cannot_exhaust_what_is_attainable:
  fixes health field :: "'good"
    and attained inheres :: "'good \<Rightarrow> bool"
  assumes "attained health \<and> inheres health"
    "attained field \<and> \<not> inheres field"
  shows "health \<noteq> field \<and> \<not> (\<forall> g. attained g \<longrightarrow> inheres g) \<and> \<not> (\<forall> g. attained g \<longrightarrow> \<not> inheres g)"
  using assms by blast

lemma aristotles_distinction_of_activities_and_products_in_the_arts_does_not_classify_every_object_represented_by_an_artifact_as_its_product:
  fixes image hero :: "'thing"
    and produces represents :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "represents image hero"
    "\<not> produces image hero"
  shows "(represents image hero \<and> \<not> produces image hero) \<and> \<not> (\<forall> x y. represents x y \<longrightarrow> produces x y)"
  using assms by blast

lemma peace_as_the_tranquillity_of_an_internal_order_need_not_be_the_last_end_of_every_good_in_that_order:
  fixes peace finalGood :: "'good"
    and internal :: "'good \<Rightarrow> bool"
    and orderedTo :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes "internal peace"
    "orderedTo peace finalGood"
    "\<not> internal finalGood"
  shows "peace \<noteq> finalGood \<and> \<not> (\<forall> x y. internal x \<longrightarrow> orderedTo x y \<longrightarrow> internal y)"
  using assms by blast

lemma the_reflexive_reading_of_proverbs_makes_the_maker_the_end_when_joined_to_his_distinction_from_every_created_thing:
  fixes god creature :: "'being"
    and created right :: "'being \<Rightarrow> bool"
    and forWhom :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "created creature"
    "\<forall> x. created x \<longrightarrow> forWhom x god"
    "\<not> created god"
    "right creature"
  shows "(\<exists> y. \<not> created y \<and> forWhom creature y) \<and> (right creature \<and> creature \<noteq> god)"
  using assms by blast

lemma the_universal_end_cannot_be_any_particular_created_good_if_the_former_is_good_by_essence_and_the_latter_by_participation:
  fixes endGood :: "'thing"
    and created participates essentialGood :: "'thing \<Rightarrow> bool"
  assumes "essentialGood endGood"
    "\<forall> x. created x \<longrightarrow> participates x"
    "\<forall> x. participates x \<longrightarrow> \<not> essentialGood x"
  shows "\<not> created endGood \<and> (\<forall> x. created x \<longrightarrow> x \<noteq> endGood)"
  using the_universal_final_good_transcends_created_goods[where finalGood=endGood and created=created and participates=participates and goodByEssence=essentialGood, OF assms] by blast

lemma a_buyer_attaining_an_existing_field_and_a_builder_producing_a_house_distinguish_possession_from_production_as_well_as_inherence:
  fixes health house field :: "'good"
    and attained inheres produced owned :: "'good \<Rightarrow> bool"
  assumes "attained health \<and> inheres health"
    "attained house \<and> produced house"
    "attained field \<and> owned field \<and> \<not> produced field \<and> \<not> inheres field"
  shows "(inheres health \<and> produced house \<and> owned field) \<and> \<not> (\<forall> g. attained g \<longrightarrow> (inheres g \<or> produced g))"
  using assms by blast

lemma the_activity_of_the_player_and_the_builders_product_leave_room_for_the_distinct_original_represented_in_an_image:
  fixes performance house portrait hero :: "'thing"
    and immediate produced :: "'thing \<Rightarrow> bool"
    and depicts :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "immediate performance \<and> produced house"
    "depicts portrait hero"
    "\<not> produced hero \<and> \<not> immediate hero"
  shows "(immediate performance \<and> produced house \<and> depicts portrait hero) \<and> \<not> (\<forall> a b. depicts a b \<longrightarrow> (immediate b \<or> produced b))"
  using assms by blast

lemma the_armys_internal_order_can_be_a_good_while_its_ordering_to_the_commander_prevents_it_from_being_the_last_end:
  fixes formation commander :: "'good"
    and inArmy :: "'good \<Rightarrow> bool"
    and forSake :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes "inArmy formation"
    "forSake formation commander"
    "\<not> forSake commander formation"
  shows "formation \<noteq> commander \<and> (\<exists> g. inArmy g \<and> forSake g commander) \<and> \<not> (\<forall> x y. forSake x y \<longrightarrow> forSake y x)"
  using assms by blast

end
