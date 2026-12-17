theory Aquinas_SupplementRewards
  imports Aquinas_SupplementJudgment
begin

lemma a_known_contrast_can_supply_an_occasion_for_gratitude:
  fixes witness :: "'e"
    and knowsContrast appreciatesDeliverance givesThanks :: "'e \<Rightarrow> bool"
  assumes "knowsContrast witness"
      "(\<forall> x. knowsContrast x \<longrightarrow> appreciatesDeliverance x)"
      "(\<forall> x. appreciatesDeliverance x \<longrightarrow> givesThanks x)"
  shows "givesThanks witness"
  using assms by blast

lemma the_sources_elective_compassion_presupposes_an_end_open_to_choice:
  fixes caseOfLoss :: "'e"
    and reliefMayBeWilled electiveCompassion fixedByJustice :: "'e \<Rightarrow> bool"
  assumes "fixedByJustice caseOfLoss"
      "(\<forall> x. fixedByJustice x \<longrightarrow> \<not> reliefMayBeWilled x)"
      "(\<forall> x. electiveCompassion x \<longrightarrow> reliefMayBeWilled x)"
  shows "\<not> electiveCompassion caseOfLoss"
  using assms by blast

lemma joy_in_deliverance_is_distinct_from_joy_in_suffering_as_such:
  fixes blessed :: "'e"
    and rejoicesInJustice rejoicesInDeliverance rejoicesInPainAsSuch :: "'e \<Rightarrow> bool"
  assumes "rejoicesInJustice blessed"
      "rejoicesInDeliverance blessed"
      "\<not> rejoicesInPainAsSuch blessed"
  shows "(rejoicesInJustice blessed \<or> rejoicesInDeliverance blessed) \<and> \<not> rejoicesInPainAsSuch blessed \<and> rejoicesInDeliverance blessed"
  using assms by blast

lemma a_gift_preparing_a_soul_for_union_bears_the_dowry_analogy:
  fixes gift :: "'e"
    and bestowedForUnion adornsSoul dotalByAnalogy :: "'e \<Rightarrow> bool"
  assumes "bestowedForUnion gift"
      "adornsSoul gift"
      "(\<forall> x. bestowedForUnion x \<longrightarrow> adornsSoul x \<longrightarrow> dotalByAnalogy x)"
  shows "dotalByAnalogy gift"
  using assms by blast

lemma a_disposition_for_an_operation_can_be_distinguished_from_its_exercise:
  fixes gift operation :: "'e"
    and disposesTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and disposition exercise :: "'e \<Rightarrow> bool"
  assumes "disposesTo gift operation"
      "(\<forall> x y. disposesTo x y \<longrightarrow> disposition x \<and> exercise y)"
  shows "disposition gift \<and> exercise operation"
  using assms by blast

lemma a_perfection_can_be_present_preeminently_without_the_bridal_title:
  fixes christ :: "'e"
    and hasPerfection bearsBridalTitle :: "'e \<Rightarrow> bool"
  assumes "hasPerfection christ"
      "\<not> bearsBridalTitle christ"
  shows "\<not> ((\<forall> x. hasPerfection x \<longrightarrow> bearsBridalTitle x))"
  using assms by blast

lemma an_analogy_may_extend_a_gift_while_remaining_less_proper:
  fixes angel :: "'e"
    and hasDotalPerfection sharesHumanNature :: "'e \<Rightarrow> bool"
  assumes "hasDotalPerfection angel"
      "\<not> sharesHumanNature angel"
  shows "\<not> ((\<forall> x. hasDotalPerfection x \<longrightarrow> sharesHumanNature x))"
  using assms by blast

lemma vision_attainment_and_fruition_address_distinct_requirements:
  fixes good :: "'e"
    and seen possessed enjoyed :: "'e \<Rightarrow> bool"
  assumes "seen good"
      "possessed good"
      "enjoyed good"
  shows "(\<exists> x. seen x \<and> possessed x \<and> enjoyed x)"
  using assms by blast

lemma a_reward_for_a_special_mode_of_action_can_exceed_the_common_award:
  fixes saint :: "'e"
    and unionWithGod distinctiveVictory specialJoy :: "'e \<Rightarrow> bool"
  assumes "unionWithGod saint"
      "distinctiveVictory saint"
      "(\<forall> x. distinctiveVictory x \<longrightarrow> specialJoy x)"
  shows "unionWithGod saint \<and> specialJoy saint"
  using assms by blast

lemma fruit_and_aureole_have_different_extensions_in_the_source:
  fixes person :: "'e"
    and hasFruit hasAureole :: "'e \<Rightarrow> bool"
  assumes "hasFruit person"
      "\<not> hasAureole person"
  shows "\<not> ((\<forall> x. hasFruit x \<longleftrightarrow> hasAureole x))"
  using assms by blast

lemma a_premium_on_spiritual_life_strengthens_the_case_for_continence:
  fixes abstinence :: "'e"
    and restrainsDominantPleasure favorsSpiritualLife fitsFruit :: "'e \<Rightarrow> bool"
  assumes "restrainsDominantPleasure abstinence"
      "(\<forall> x. restrainsDominantPleasure x \<longrightarrow> favorsSpiritualLife x)"
      "(\<forall> x. favorsSpiritualLife x \<longrightarrow> fitsFruit x)"
  shows "fitsFruit abstinence"
  using assms by blast

lemma the_numbers_attached_to_the_three_states_are_strictly_ordered:
  fixes first second third :: "nat"
  assumes "first = 30"
      "second = 60"
      "third = 100"
  shows "first < second \<and> second < third"
  using assms by simp

lemma a_material_condition_alone_does_not_supply_the_merit_of_a_chosen_victory:
  fixes person :: "'e"
    and bodilyIntegrity chosenVictory aureoleStrictly :: "'e \<Rightarrow> bool"
  assumes "bodilyIntegrity person"
      "\<not> chosenVictory person"
      "(\<forall> x. aureoleStrictly x \<longrightarrow> chosenVictory x)"
  shows "bodilyIntegrity person \<and> \<not> aureoleStrictly person"
  using assms by blast

lemma suffering_death_without_the_relevant_cause_does_not_suffice_for_martyrdom:
  fixes death :: "'e"
    and suffered forChrist martyrdom :: "'e \<Rightarrow> bool"
  assumes "suffered death"
      "\<not> forChrist death"
      "(\<forall> x. martyrdom x \<longrightarrow> forChrist x)"
  shows "suffered death \<and> \<not> martyrdom death"
  using assms by blast

lemma an_office_of_preaching_does_not_alone_supply_an_actual_victory_of_teaching:
  fixes officeholder :: "'e"
    and hasOffice preaches receivesTeachersCrown :: "'e \<Rightarrow> bool"
  assumes "hasOffice officeholder"
      "\<not> preaches officeholder"
      "(\<forall> x. receivesTeachersCrown x \<longrightarrow> preaches x)"
  shows "hasOffice officeholder \<and> \<not> receivesTeachersCrown officeholder"
  using assms by blast

lemma a_primary_victory_can_exceed_the_rewards_of_participating_victors:
  fixes christ :: "'e"
    and sourceOfVictory derivativeAureole hasSupremeVictory :: "'e \<Rightarrow> bool"
  assumes "sourceOfVictory christ"
      "(\<forall> x. sourceOfVictory x \<longrightarrow> hasSupremeVictory x)"
      "(\<forall> x. sourceOfVictory x \<longrightarrow> \<not> derivativeAureole x)"
  shows "hasSupremeVictory christ \<and> \<not> derivativeAureole christ"
  using assms by blast

lemma a_perfection_common_to_angelic_nature_fails_the_special_victory_test:
  fixes perfection :: "'e"
    and commonToAngels exceptionalForAngels groundsAngelicAureole :: "'e \<Rightarrow> bool"
  assumes "commonToAngels perfection"
      "(\<forall> x. commonToAngels x \<longrightarrow> \<not> exceptionalForAngels x)"
      "(\<forall> x. groundsAngelicAureole x \<longrightarrow> exceptionalForAngels x)"
  shows "\<not> groundsAngelicAureole perfection"
  using assms by blast

lemma a_bodily_effect_can_follow_from_joy_whose_primary_subject_is_the_mind:
  fixes saint :: "'e"
    and mentalJoy bodilyAdornment :: "'e \<Rightarrow> bool"
  assumes "mentalJoy saint"
      "(\<forall> x. mentalJoy x \<longrightarrow> bodilyAdornment x)"
  shows "mentalJoy saint \<and> bodilyAdornment saint"
  using assms by blast

lemma three_distinct_forms_of_victory_meet_one_rule_of_special_reward:
  fixes teacher martyr virgin :: "'e"
    and victorious crown :: "'e \<Rightarrow> bool"
  assumes "victorious teacher"
      "victorious martyr"
      "victorious virgin"
      "(\<forall> x. victorious x \<longrightarrow> crown x)"
  shows "crown teacher \<and> crown martyr \<and> crown virgin"
  using assms by blast

lemma one_precedence_overall_does_not_exclude_a_different_precedence_in_a_respect:
  fixes martyr teacher :: "'e"
    and superiorInTrial superiorInInstruction :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "superiorInTrial martyr teacher"
      "superiorInInstruction teacher martyr"
      "(\<forall> x y. superiorInInstruction x y \<longrightarrow> \<not> superiorInInstruction y x)"
  shows "superiorInTrial martyr teacher \<and> \<not> superiorInInstruction martyr teacher"
  using assms by blast

lemma greater_special_reward_does_not_entail_greater_essential_reward:
  fixes first second :: "'e"
    and specialDegree essentialDegree :: "'e \<Rightarrow> nat"
  assumes "specialDegree first < specialDegree second"
      "essentialDegree second < essentialDegree first"
  shows "\<not> ((\<forall> x y. specialDegree x < specialDegree y \<longrightarrow> essentialDegree x < essentialDegree y))"
  using assms by fastforce

end
