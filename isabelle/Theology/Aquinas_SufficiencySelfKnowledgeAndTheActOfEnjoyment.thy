theory Aquinas_SufficiencySelfKnowledgeAndTheActOfEnjoyment
  imports Aquinas_AThingItsPerfectionAndTheOrderOfTheWhole
begin

lemma a_simple_being_lacks_beatitude_if_every_collection_of_goods_is_a_composition_of_parts:
  fixes god :: "'kind"
    and happy complete composed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. happy x \<longrightarrow> complete x"
    "\<forall> x. complete x \<longrightarrow> composed x"
    "\<not> composed god"
  shows "\<not> happy god"
  using assms by auto

lemma a_being_without_merit_could_not_be_happy_if_all_happiness_had_to_be_earned:
  fixes god :: "'kind"
    and happy rewarded merits :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. happy p \<longrightarrow> rewarded p"
    "\<forall> p. rewarded p \<longrightarrow> merits p"
    "\<not> merits god"
  shows "\<not> happy god"
  using assms by auto

lemma the_blessed_sovereign_in_first_timothy_instantiates_blessedness_without_another_sovereign_above_him:
  fixes god sovereign :: "'kind"
    and blessed :: "'kind \<Rightarrow> bool"
    and above :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sovereign = god"
    "blessed sovereign"
    "\<forall> p. \<not> above p sovereign"
  shows "blessed god \<and> \<not> (\<forall> x. blessed x \<longrightarrow> (\<exists> p. above p x))"
  using assms by blast

lemma self_knowledge_and_the_absence_of_a_missing_due_good_establish_the_complete_good_of_an_intellectual_subject:
  fixes god :: "'person"
    and highestGood :: "'kind"
    and understands :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and ownGood :: "'person \<Rightarrow> 'kind"
    and lacks blessed :: "'person \<Rightarrow> bool"
  assumes "ownGood god = highestGood"
    "understands god highestGood"
    "\<not> lacks god"
    "\<forall> p. understands p (ownGood p) \<longrightarrow> \<not> lacks p \<longrightarrow> blessed p"
  shows "blessed god \<and> understands god (ownGood god)"
  using perfect_good_of_an_intellectual_nature[where god=god and understands=understands and ownGood=ownGood and lacksDueGood=lacks and blessed=blessed] assms by metis

lemma the_many_perfections_of_created_subjects_can_be_present_in_one_simple_first_cause:
  fixes god :: "'person"
    and creature simple :: "'person \<Rightarrow> bool"
    and causes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and hasGood eminent :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and perfection :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. creature p \<longrightarrow> causes god p"
    "\<forall> c p f. causes c p \<longrightarrow> hasGood p f \<longrightarrow> hasGood c f \<or> eminent c f"
    "\<forall> f. perfection f \<longrightarrow> (\<exists> p. creature p \<and> hasGood p f)"
    "simple god"
  shows "simple god \<and> (\<forall> f. perfection f \<longrightarrow> hasGood god f \<or> eminent god f)"
  using perfections_present_in_first_cause[where god=god and creature=creature and causes=causes and has=hasGood and eminent=eminent, OF assms(1,2)] assms(3,4) by blast

lemma being_the_term_of_generation_and_being_a_reward_are_relative_to_acquisition:
  fixes god :: "'kind"
    and existsAsBeing generated happy rewarded merits :: "'kind \<Rightarrow> bool"
  assumes "existsAsBeing god \<and> \<not> generated god"
    "happy god"
    "\<not> merits god"
    "\<forall> p. rewarded p \<longrightarrow> merits p"
  shows "\<not> (\<forall> p. existsAsBeing p \<longrightarrow> generated p) \<and> \<not> (\<forall> p. happy p \<longrightarrow> rewarded p)"
  using assms by auto

lemma referring_goodness_to_being_excludes_an_intellectual_account_only_if_the_two_explanations_are_exclusive:
  fixes happiness :: "'kind"
    and highestGood throughEssence throughIntellect :: "'kind \<Rightarrow> bool"
  assumes "highestGood happiness"
    "\<forall> g. highestGood g \<longrightarrow> throughEssence g"
    "\<forall> g. throughEssence g \<longrightarrow> \<not> throughIntellect g"
  shows "throughEssence happiness \<and> \<not> throughIntellect happiness"
  using assms by auto

lemma the_end_as_object_of_desire_determines_the_faculty_of_beatitude_only_under_an_identity_of_object_and_act:
  fixes happiness :: "'kind"
    and ultimate desired actOfWill :: "'kind \<Rightarrow> bool"
  assumes "ultimate happiness"
    "\<forall> g. ultimate g \<longrightarrow> desired g"
    "\<forall> g. desired g \<longrightarrow> actOfWill g"
  shows "desired happiness \<and> actOfWill happiness"
  using assms by auto

lemma gregorys_self_enjoyment_and_augustines_vision_yield_the_intellectual_reading_through_a_further_bridge:
  fixes god blessedPerson :: "'person"
    and divineGood :: "'kind"
    and enjoys sees :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and needsPraise :: "'person \<Rightarrow> bool"
  assumes "enjoys god divineGood \<and> \<not> needsPraise god"
    "sees blessedPerson divineGood"
    "\<forall> p. enjoys p divineGood \<longrightarrow> sees blessedPerson divineGood \<longrightarrow> sees p divineGood"
  shows "sees god divineGood \<and> \<not> needsPraise god \<and> sees blessedPerson divineGood"
  using assms by auto

lemma intellectual_operation_explains_beatitude_even_when_divine_understanding_is_identical_in_reality_with_divine_being:
  fixes god :: "'person"
    and blessedness highest understanding being :: "'person \<Rightarrow> 'kind"
  assumes "blessedness god = highest god"
    "\<forall> p. highest p = understanding p"
    "understanding god = being god"
  shows "blessedness god = understanding god \<and> blessedness god = being god"
  using beatitude_considered_as_intellectual_act[where god=god and finalAct=highest and understanding=understanding and being=being, OF assms(2,3)] assms(1) by metis

lemma sharing_a_referent_does_not_settle_under_which_sense_happiness_is_explained:
  fixes god :: "'person"
    and essence intellect :: "'kind"
    and reference :: "'kind \<Rightarrow> 'person"
    and sense :: "'kind \<Rightarrow> 'kind"
    and synonymous :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "reference essence = god"
    "reference intellect = god"
    "sense essence \<noteq> sense intellect"
    "\<forall> a c. synonymous a c \<longrightarrow> sense a = sense c"
  shows "reference essence = reference intellect \<and> \<not> synonymous essence intellect \<and> essence \<noteq> intellect"
  using one_referent_diverse_conceptions[where god=god and a=essence and b=intellect and referent=reference and sense=sense and synonymous=synonymous, OF assms] assms(3) by metis

lemma the_act_of_will_resting_in_happiness_presupposes_its_object_in_explanation:
  fixes happiness rest vision :: "'kind"
    and priorInAccount :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "priorInAccount happiness rest"
    "\<forall> x. \<not> priorInAccount x x"
    "happiness = rest \<or> happiness = vision"
  shows "happiness \<noteq> rest \<and> happiness = vision"
  using assms by metis

end
