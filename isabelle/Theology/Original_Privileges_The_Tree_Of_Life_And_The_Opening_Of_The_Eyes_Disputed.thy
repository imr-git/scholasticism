theory Original_Privileges_The_Tree_Of_Life_And_The_Opening_Of_The_Eyes_Disputed
  imports Aquinas_TertiaNativity The_Material_Condition_The_Gift_Of_Integrity_And_The_Loss_Of_Life_Disputed
begin

lemma the_presence_of_thorns_in_an_uncultivated_world_does_not_already_imply_a_penalty_for_the_cultivator:
  fixes thorns feedsAnimals impedesGardener :: "'s \<Rightarrow> bool"
    and original :: "'s"
  assumes "thorns original"
    "feedsAnimals original"
    "\<not> impedesGardener original"
  shows "(\<exists> s. thorns s \<and> feedsAnimals s) \<and> \<not> (\<forall> s. thorns s \<longrightarrow> impedesGardener s)"
  using assms by blast

lemma the_good_of_generation_can_coexist_with_hardship_in_the_process:
  fixes fruitful burdensome :: "'a \<Rightarrow> bool"
    and experience :: "'a"
  assumes "fruitful experience"
    "burdensome experience"
  shows "\<not> (\<forall> a. fruitful a \<longrightarrow> \<not> burdensome a)"
  using assms by blast

lemma a_distribution_conditional_on_sowing_or_giving_birth_does_not_make_everyone_a_farmer_or_a_parent:
  fixes cultivates labors :: "'p \<Rightarrow> bool"
    and other :: "'p"
  assumes "\<forall> p. cultivates p \<longrightarrow> labors p"
    "\<not> cultivates other"
  shows "(\<forall> p. cultivates p \<longrightarrow> labors p) \<and> \<not> (\<forall> p. cultivates p)"
  using assms by blast

lemma ending_the_gardens_use_as_a_dwelling_does_not_exclude_every_other_purpose:
  fixes habitable teaches useful :: "'l \<Rightarrow> bool"
    and garden :: "'l"
  assumes "\<not> habitable garden"
    "teaches garden"
    "\<forall> l. teaches l \<longrightarrow> useful l"
  shows "\<exists> l. useful l \<and> \<not> habitable l"
  using assms by blast

lemma reporting_an_obstacle_and_its_ordering_cause_does_not_require_two_independent_barriers:
  fixes orders :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and isBarrier :: "'a \<Rightarrow> bool"
    and minister obstacle :: "'a"
  assumes "orders minister obstacle"
    "isBarrier obstacle"
    "\<not> isBarrier minister"
  shows "\<exists> a b. orders a b \<and> isBarrier b \<and> \<not> isBarrier a"
  using assms by blast

lemma a_tree_without_the_power_to_restore_immortality_can_still_sustain_life_for_a_time:
  fixes fallen :: "'s"
    and nourished maintained canDie confirmed :: "'s \<Rightarrow> bool"
  assumes "nourished fallen"
    "\<forall> s. nourished s \<longrightarrow> maintained s"
    "canDie fallen"
    "\<forall> s. confirmed s \<longrightarrow> \<not> canDie s"
  shows "maintained fallen \<and> \<not> confirmed fallen"
  by (rule preserving_health_for_a_time_is_distinct_from_perfecting_it_irrevocably[where first=fallen and nourished=nourished and maintained=maintained and canDie=canDie and confirmed=confirmed, OF assms])

lemma the_incompatibility_of_mockery_and_mercy_does_not_identify_a_rebuke_with_mockery:
  fixes merciful mocks warns :: "'u \<Rightarrow> bool"
    and utterance :: "'u"
  assumes "merciful utterance"
    "\<forall> u. merciful u \<longrightarrow> \<not> mocks u"
    "warns utterance"
  shows "warns utterance \<and> \<not> mocks utterance"
  using assms by blast

lemma first_timothys_pairing_of_food_and_clothing_in_present_need_does_not_imply_they_were_needed_in_every_state:
  fixes needsFood needsCover :: "'s \<Rightarrow> bool"
    and now original :: "'s"
  assumes "needsFood now \<and> needsCover now"
    "needsFood original \<and> \<not> needsCover original"
  shows "(\<exists> s. needsFood s \<and> needsCover s) \<and> \<not> (\<forall> s. needsFood s \<longrightarrow> needsCover s)"
  using assms by blast

lemma the_opening_of_the_eyes_would_outweigh_the_penalty_only_if_it_conferred_the_good_assumed_by_the_objector:
  fixes sees beforeEating :: "'t \<Rightarrow> bool"
    and sightOfTree :: "'t"
  assumes "sees sightOfTree"
    "beforeEating sightOfTree"
  shows "\<not> (\<forall> t. beforeEating t \<longrightarrow> \<not> sees t)"
  using assms by blast

lemma wisdoms_rule_of_number_weight_and_measure_applies_to_penalties_only_with_the_premise_of_divine_determination:
  fixes setByGod measured :: "'a \<Rightarrow> bool"
    and assessment :: "'a"
  assumes "setByGod assessment"
    "\<forall> a. setByGod a \<longrightarrow> measured a"
  shows "measured assessment"
  using assms by blast

lemma the_two_interpreters_of_thorns_disagree_about_their_presence_while_agreeing_about_the_absence_of_a_human_burden:
  fixes saysThorns saysBurden :: "'r \<Rightarrow> bool"
    and augustine alcuin :: "'r"
  assumes "saysThorns augustine \<and> \<not> saysBurden augustine"
    "\<not> saysThorns alcuin \<and> \<not> saysBurden alcuin"
  shows "(\<not> saysBurden augustine \<and> \<not> saysBurden alcuin) \<and> augustine \<noteq> alcuin"
  using assms by metis

lemma generation_is_assigned_to_the_original_state_before_the_burdens_attached_in_genesis:
  fixes original :: "'s"
    and multiplication generation intendedPersons :: "'s \<Rightarrow> bool"
  assumes "intendedPersons original"
    "\<forall> s. intendedPersons s \<longrightarrow> multiplication s"
    "\<forall> s. multiplication s \<longrightarrow> generation s"
  shows "generation original"
  by (rule the_end_of_human_multiplication_supports_generation_before_sin[where original=original and multiplicationIntended=multiplication and ordinaryGeneration=generation and intendedIndividuals=intendedPersons, OF assms])

lemma the_qualification_about_marys_childbirth_depends_on_the_specific_theological_account_of_that_birth:
  fixes birthOfChrist :: "'e"
    and bodilyOpening ordinaryPain :: "'e \<Rightarrow> bool"
  assumes "\<not> bodilyOpening birthOfChrist"
    "\<forall> x. ordinaryPain x \<longrightarrow> bodilyOpening x"
  shows "\<not> ordinaryPain birthOfChrist"
  by (rule the_sources_explanation_of_labor_pain_is_conditional_on_a_bodily_change[where birth=birthOfChrist and bodilyOpening=bodilyOpening and suffersOrdinaryBirthPain=ordinaryPain, OF assms])

lemma the_garden_can_remain_an_object_of_instruction_when_access_to_it_as_a_dwelling_has_ended:
  fixes dwells teachesLoss teachesHope :: "'l \<Rightarrow> bool"
    and garden :: "'l"
  assumes "\<not> dwells garden"
    "teachesLoss garden"
    "teachesHope garden"
  shows "\<exists> l. \<not> dwells l \<and> teachesLoss l \<and> teachesHope l"
  using assms by blast

lemma an_angelic_ministry_and_a_material_impediment_are_complementary_descriptions_under_a_governance_premise:
  fixes obstacle governs :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and heat path minister :: "'a"
  assumes "obstacle heat path"
    "governs minister heat"
  shows "\<exists> c b p. governs c b \<and> obstacle b p"
  using assms by blast

lemma extending_a_finite_lifespan_can_verify_a_long_duration_without_verifying_endless_survival: fixes span :: nat shows "\<exists>longer limit::nat. span < longer \<and> longer < limit"
  apply (rule exI[where x="Suc span"])
  apply (rule exI[where x="Suc (Suc span)"])
  by simp

lemma genesis_can_address_a_later_reader_by_describing_the_loss_following_the_first_parents_attempt:
  fixes sought acquired formerlyHeld stillHolds :: "'g \<Rightarrow> bool"
    and divinity originalGood :: "'g"
  assumes "sought divinity \<and> \<not> acquired divinity"
    "formerlyHeld originalGood \<and> \<not> stillHolds originalGood"
  shows "(\<exists> g. sought g \<and> \<not> acquired g) \<and> (\<exists> h. formerlyHeld h \<and> \<not> stillHolds h)"
  using assms by blast

lemma bodily_nutrition_belongs_to_the_first_state_even_though_the_two_reasons_for_protective_clothing_are_absent:
  fixes original risen :: "'s"
    and animalLife spiritualLife needsFood :: "'s \<Rightarrow> bool"
  assumes "animalLife original"
    "spiritualLife risen"
    "\<forall> s. animalLife s \<longrightarrow> needsFood s"
    "\<forall> s. spiritualLife s \<longrightarrow> \<not> needsFood s"
  shows "needsFood original \<and> \<not> needsFood risen"
  by (rule animal_life_requires_nutrition_even_under_a_gift_of_preservation[where original=original and risen=risen and animalLife=animalLife and spiritualLife=spiritualLife and requiresFood=needsFood, OF assms])

lemma seeing_the_tree_before_eating_and_noticing_nakedness_afterwards_distinguish_sight_from_new_attention:
  fixes sees noticesNakedness :: "'t \<Rightarrow> bool"
    and beforeEating afterwards :: "'t"
  assumes "sees beforeEating"
    "\<not> noticesNakedness beforeEating"
    "noticesNakedness afterwards"
  shows "(\<exists> t. sees t \<and> \<not> noticesNakedness t) \<and> beforeEating \<noteq> afterwards"
  using assms by metis

end
