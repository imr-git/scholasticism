theory Aquinas_TheGoodOfExistenceAndTheFaultOfTheSinner
  imports Aquinas_LoveAsAnActOfIntellectualAppetite
begin

lemma taking_dionysian_ecstasy_as_a_literal_change_of_place_would_exclude_love_of_a_creature:
  fixes god beloved :: "'kind"
    and loves transferredInto :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "beloved \<noteq> god"
    "\<forall> a b. b \<noteq> a \<longrightarrow> loves a b \<longrightarrow> transferredInto a b"
    "\<forall> b. b \<noteq> god \<longrightarrow> \<not> transferredInto god b"
  shows "\<not> loves god beloved"
  using assms by auto

lemma eternal_intention_could_reach_only_eternally_existing_natures_if_loving_required_coexistence:
  fixes creature :: "'kind"
    and eternallyLoved eternallyExistsInNature :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. eternallyLoved x \<longrightarrow> eternallyExistsInNature x"
    "\<not> eternallyExistsInNature creature"
  shows "\<not> eternallyLoved creature"
  using assms by auto

lemma denying_friendship_and_acquisitive_need_excludes_love_of_an_irrational_creature_only_if_those_modes_exhaust_it:
  fixes animal :: "'kind"
    and loved reciprocal needed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. loved x \<longrightarrow> reciprocal x \<or> needed x"
    "\<not> reciprocal animal"
    "\<not> needed animal"
  shows "\<not> loved animal"
  using assms by auto

lemma an_unqualified_reading_of_hatred_for_workers_of_iniquity_would_supply_a_counterexample_to_universal_love:
  fixes offender :: "'kind"
    and doesWrong hated loved :: "'kind \<Rightarrow> bool"
  assumes "doesWrong offender"
    "\<forall> p. doesWrong p \<longrightarrow> hated p"
    "\<forall> p. hated p \<longrightarrow> \<not> loved p"
  shows "\<not> (\<forall> p. loved p)"
  using assms by auto

lemma wisdoms_description_of_the_maker_excludes_hatred_for_any_work_as_his_work:
  fixes made existsAsCreature lovedAsWork hatedAsWork :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. existsAsCreature x \<longrightarrow> made x"
    "\<forall> x. made x \<longrightarrow> lovedAsWork x \<and> \<not> hatedAsWork x"
  shows "\<forall> x. existsAsCreature x \<longrightarrow> lovedAsWork x \<and> \<not> hatedAsWork x"
  using assms by auto

lemma the_good_of_existing_itself_supplies_every_actual_creature_with_a_good_willed_for_it:
  fixes existence :: "'person \<Rightarrow> 'kind"
    and occurs loved :: "'person \<Rightarrow> bool"
    and goodFor willedFor :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. occurs x \<longrightarrow> goodFor (existence x) x"
    "\<forall> x. occurs x \<longrightarrow> willedFor (existence x) x"
    "\<forall> p. (\<exists> g. goodFor g p \<and> willedFor g p) \<longrightarrow> loved p"
  shows "\<forall> x. occurs x \<longrightarrow> loved x"
  using creative_love_of_existing_things[where existence=existence and occurs=occurs and goodFor=goodFor and willedFor=willedFor, OF assms(1,2)] assms(3) by blast

lemma human_affection_can_follow_an_appraisal_while_divine_love_explains_the_created_goodness_it_bestows:
  fixes humanAppraisal humanAffection divineGiving createdGood :: "'kind"
    and explains :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "explains humanAppraisal humanAffection"
    "explains divineGiving createdGood"
    "\<forall> a b. explains a b \<longrightarrow> \<not> explains b a"
  shows "explains humanAppraisal humanAffection \<and> explains divineGiving createdGood \<and> \<not> explains createdGood divineGiving"
  using assms by auto

lemma providential_action_for_the_beloved_is_the_relevant_sense_of_going_outside_oneself:
  fixes god other :: "'kind"
    and willsGoodFor givesCareTo changesPlaceFor reachesAnother :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "willsGoodFor god other"
    "\<forall> a b. willsGoodFor a b \<longrightarrow> givesCareTo a b"
    "\<forall> a b. givesCareTo a b \<longrightarrow> reachesAnother a b"
    "\<not> changesPlaceFor god other"
  shows "reachesAnother god other \<and> \<not> changesPlaceFor god other"
  using assms by auto

lemma an_eternal_exemplar_can_ground_an_intention_for_a_creature_in_its_own_nature_before_it_exists:
  fixes work :: "'kind"
    and planned known natural presentToWisdom lovedAsCreature :: "'kind \<Rightarrow> bool"
  assumes "planned work"
    "\<forall> w. planned w \<longrightarrow> known w"
    "\<forall> w. planned w \<longrightarrow> \<not> natural w"
    "\<forall> w. known w \<longleftrightarrow> presentToWisdom w"
    "\<forall> w. planned w \<longrightarrow> presentToWisdom w \<longrightarrow> lovedAsCreature w"
  shows "lovedAsCreature work \<and> \<not> natural work"
  using lombards_distinction_of_precreation_knowledge_from_natural_existence_applies_to_the_box_in_the_artisans_plan[where work=work and planned=planned and known=known and natural=natural and presentToWisdom=presentToWisdom, OF assms(1-4)] assms(1,5) by blast

lemma a_nonrational_being_can_be_willed_for_a_rational_recipient_without_supplanting_friendship_or_supplying_a_divine_need:
  fixes animal rationalBeneficiary :: "'kind"
    and reciprocal isFriend neededByGod lovedForAnother :: "'kind \<Rightarrow> bool"
    and willedFor :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. isFriend x \<longrightarrow> reciprocal x"
    "\<not> reciprocal animal"
    "willedFor animal rationalBeneficiary"
    "\<forall> x y. willedFor x y \<longrightarrow> lovedForAnother x"
    "\<not> neededByGod animal"
  shows "\<not> isFriend animal \<and> lovedForAnother animal \<and> \<not> neededByGod animal"
  using assms by auto

lemma lombards_creation_goodness_argument_distinguishes_the_sinners_created_nature_from_the_fault_condemned:
  fixes person fault :: "'kind"
    and created good loved hated :: "'kind \<Rightarrow> bool"
  assumes "created person"
    "\<forall> x. created x \<longrightarrow> good x"
    "\<forall> x. good x \<longrightarrow> loved x"
    "hated fault"
    "\<forall> x. hated x \<longrightarrow> \<not> loved x"
  shows "(loved person \<and> hated fault) \<and> person \<noteq> fault"
  using love_of_every_created_good_can_coexist_with_hatred_of_the_fault_committed[where person=person and fault=fault and created=created and good=good and loved=loved and hated=hated, OF assms] by blast

end
