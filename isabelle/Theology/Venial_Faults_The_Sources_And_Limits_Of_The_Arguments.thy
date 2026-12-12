theory Venial_Faults_The_Sources_And_Limits_Of_The_Arguments
  imports Aquinas_LoveOfTheEndAndChoiceOfGoodsForItsSake The_Gift_That_Rewards_And_The_Turning_That_Prepares Sensory_Movements_Deliberation_And_The_Last_End Aquinas_AngelicKnowledge Original_Fault_And_The_First_Exercise_Of_Deliberation
begin

lemma adding_the_wrinkle_to_the_bridal_quotation_does_not_restrict_every_criminal_stain_to_concealed_fraud:
  fixes openFault hiddenFraud :: "'f"
    and criminal concealed spot wrinkle :: "'f \<Rightarrow> bool"
  assumes "criminal openFault \<and> \<not> concealed openFault"
    "criminal hiddenFraud \<and> concealed hiddenFraud"
    "\<forall> f. criminal f \<longrightarrow> spot f"
    "\<forall> f. criminal f \<longrightarrow> concealed f \<longrightarrow> wrinkle f"
  shows "(spot openFault \<and> \<not> concealed openFault) \<and> (spot hiddenFraud \<and> wrinkle hiddenFraud) \<and> \<not> (\<forall> f. spot f \<longrightarrow> concealed f)"
  using assms by blast

lemma care_for_a_household_and_excess_attachment_in_performing_it_fall_under_different_materials_in_the_pauline_figure:
  fixes care excess :: "'a"
    and ordered goodWork precious combustible :: "'a \<Rightarrow> bool"
  assumes "ordered care"
    "\<forall> a. ordered a \<longrightarrow> goodWork a"
    "\<forall> a. goodWork a \<longrightarrow> precious a"
    "\<forall> a. precious a \<longrightarrow> \<not> combustible a"
    "combustible excess"
  shows "(precious care \<and> \<not> combustible care) \<and> (combustible excess \<and> \<not> precious excess) \<and> care \<noteq> excess"
  using assms by metis

lemma the_two_locations_of_the_purifying_fire_allow_the_loss_of_an_attachment_with_the_foundation_and_final_salvation_preserved:
  fixes suffering departed :: "'p"
    and earthlyFire laterFire losesAttachment foundation saved :: "'p \<Rightarrow> bool"
  assumes "earthlyFire suffering"
    "laterFire departed"
    "foundation suffering \<and> foundation departed"
    "\<forall> p. earthlyFire p \<or> laterFire p \<longrightarrow> losesAttachment p"
    "\<forall> p. foundation p \<longrightarrow> losesAttachment p \<longrightarrow> saved p"
  shows "(foundation suffering \<and> losesAttachment suffering \<and> saved suffering) \<and> (foundation departed \<and> losesAttachment departed \<and> saved departed)"
  using assms by blast

lemma repeating_a_warning_about_death_can_express_its_preventive_purpose_without_establishing_the_speakers_doubt:
  fixes certain uncertain :: "'p"
    and repeatsWarning seeksToAvoidDeath doubts :: "'p \<Rightarrow> bool"
  assumes "repeatsWarning certain \<and> repeatsWarning uncertain"
    "\<forall> p. repeatsWarning p \<longrightarrow> seeksToAvoidDeath p"
    "\<not> doubts certain \<and> doubts uncertain"
  shows "(seeksToAvoidDeath certain \<and> \<not> doubts certain) \<and> (seeksToAvoidDeath uncertain \<and> doubts uncertain) \<and> \<not> (\<forall> p. repeatsWarning p \<longrightarrow> doubts p)"
  using assms by blast

lemma the_analogy_of_conclusions_to_chosen_means_excludes_a_separate_disorder_about_means_only_with_a_practical_bridge:
  fixes choice :: "'e"
    and follows seenInPrinciple absentEnd discordMeans discordEnd :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. follows x \<longrightarrow> seenInPrinciple x"
    "\<forall> x. seenInPrinciple x \<longrightarrow> \<not> absentEnd x"
    "follows choice"
    "\<forall> x. discordMeans x \<longrightarrow> \<not> discordEnd x \<longrightarrow> absentEnd x"
  shows "\<not> absentEnd choice \<and> \<not> (discordMeans choice \<and> \<not> discordEnd choice)"
proof -
  have n: "\<not> absentEnd choice"
    using principles_contain_conclusions_without_acquisition_by_discourse[where follows=follows and seenInPrinciple=seenInPrinciple and unknownUntilInference=absentEnd, OF assms(1,2)] assms(3) by blast
  from n assms(4) show ?thesis by blast
qed

lemma the_shared_nature_of_the_sensitive_faculty_excludes_mortal_fault_in_its_unconsented_movement_in_either_person:
  fixes believer nonbeliever :: "'p"
    and faculty :: "'p \<Rightarrow> 's"
    and sensitive capableOfEnd capableMortal :: "'s \<Rightarrow> bool"
    and mortalMovement :: "'p \<Rightarrow> bool"
  assumes "sensitive (faculty believer)"
    "\<not> capableOfEnd (faculty believer)"
    "\<forall> s. capableMortal s \<longrightarrow> capableOfEnd s"
    "faculty nonbeliever = faculty believer"
    "\<forall> p. mortalMovement p \<longrightarrow> capableMortal (faculty p)"
  shows "(\<not> mortalMovement believer \<and> \<not> mortalMovement nonbeliever) \<and> sensitive (faculty nonbeliever)"
proof -
  note k = the_faculty_incapable_of_ordering_to_the_ultimate_end_is_incapable_of_mortal_fault_by_itself_even_when_it_can_produce_a_sensitive_movement[where sense="faculty believer" and sensitive=sensitive and capableOfEnd=capableOfEnd and capableMortal=capableMortal, OF assms(1,2,3)]
  from k assms(4,5) show ?thesis by metis
qed

lemma ignorance_in_pauls_account_and_contempt_of_a_received_gift_in_hebrews_give_different_grounds_for_judging_an_act:
  fixes persecutor apostate :: "'p"
    and ignorant received despises groundsForMercy aggravated :: "'p \<Rightarrow> bool"
  assumes "ignorant persecutor"
    "\<forall> p. ignorant p \<longrightarrow> groundsForMercy p"
    "received apostate"
    "despises apostate"
    "\<forall> p. received p \<longrightarrow> despises p \<longrightarrow> aggravated p"
  shows "groundsForMercy persecutor \<and> (received apostate \<and> aggravated apostate)"
  using assms by blast

lemma the_graced_turn_at_first_discretion_can_remove_inherited_fault_without_requiring_a_prior_habit_in_the_person_who_turns:
  fixes child :: "'p"
    and prepares turns moved priorHabit inheritedAfter :: "'p \<Rightarrow> bool"
  assumes "prepares child"
    "\<forall> p. prepares p \<longrightarrow> turns p"
    "\<forall> p. turns p \<longrightarrow> moved p"
    "\<not> priorHabit child"
    "\<forall> p. moved p \<longrightarrow> turns p \<longrightarrow> \<not> inheritedAfter p"
  shows "(turns child \<and> moved child \<and> \<not> inheritedAfter child) \<and> \<not> (\<forall> p. prepares p \<longrightarrow> priorHabit p)"
proof -
  note n = the_turning_toward_the_first_end_requires_an_inward_motion_even_when_no_anterior_habit_is_presupposed[where candidate=child and prepares=prepares and turns=turns and moved=moved and possessesPriorHabit=priorHabit, OF assms(1-4)]
  from n assms(1,2,5) show ?thesis by blast
qed

lemma priority_in_intention_leaves_the_first_due_time_of_the_affirmative_command_as_a_distinct_premise:
  fixes lastEnd means :: "'k"
    and inReason inAction :: "'k \<Rightarrow> nat"
    and firstTime :: "'t"
    and discretion dueToTurn turns omits :: "'t \<Rightarrow> bool"
  assumes "inReason lastEnd < inReason means"
    "inAction means < inAction lastEnd"
    "discretion firstTime"
    "\<forall> t. discretion t \<longrightarrow> dueToTurn t"
    "\<not> turns firstTime"
    "\<forall> t. dueToTurn t \<longrightarrow> \<not> turns t \<longrightarrow> omits t"
  shows "(lastEnd \<noteq> means \<and> \<not> (\<forall> x y. inReason x < inReason y \<longrightarrow> inAction x < inAction y)) \<and> (dueToTurn firstTime \<and> omits firstTime)"
proof -
  note o = the_end_can_be_first_in_practical_reasoning_and_later_in_the_performance_that_obtains_it[where endGood=lastEnd and means=means and orderInReason=inReason and orderInAction=inAction, OF assms(1,2)]
  from o assms(3-6) show ?thesis by blast
qed

lemma the_light_supplied_by_a_passing_act_can_cease_while_the_habit_that_enables_further_acts_remains:
  fixes hindered later :: "'t"
    and hasHabit exercises shines :: "'t \<Rightarrow> bool"
  assumes "hasHabit hindered \<and> hasHabit later"
    "\<not> exercises hindered"
    "exercises later"
    "\<forall> t. shines t \<longleftrightarrow> exercises t"
  shows "(hasHabit hindered \<and> \<not> shines hindered) \<and> (hasHabit later \<and> shines later) \<and> hindered \<noteq> later"
  using assms by metis

lemma the_three_subordinations_in_original_justice_exclude_sudden_sensory_impulse_undeliberated_reason_and_disorder_of_means_with_the_end_intact:
  fixes person :: "'p"
    and underGod senseRuled reasonRuled meansRuled impulse rashReason disorderedMeans :: "'p \<Rightarrow> bool"
  assumes "underGod person"
    "\<forall> p. underGod p \<longrightarrow> senseRuled p \<and> reasonRuled p \<and> meansRuled p"
    "\<forall> p. impulse p \<longrightarrow> \<not> senseRuled p"
    "\<forall> p. rashReason p \<longrightarrow> \<not> reasonRuled p"
    "\<forall> p. disorderedMeans p \<longrightarrow> \<not> meansRuled p"
  shows "(\<not> impulse person \<and> \<not> rashReason person \<and> \<not> disorderedMeans person) \<and> \<not> (\<exists> p. underGod p \<and> (impulse p \<or> rashReason p \<or> disorderedMeans p))"
  using assms by blast

lemma a_person_may_expect_the_offense_to_be_easily_pardoned_while_its_object_opposes_the_end:
  fixes adam :: "'p"
    and eating :: "'a"
    and expectsPardon :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and opposesEnd lightByObject :: "'a \<Rightarrow> bool"
  assumes "expectsPardon adam eating"
    "opposesEnd eating"
    "\<forall> a. lightByObject a \<longrightarrow> \<not> opposesEnd a"
  shows "(expectsPardon adam eating \<and> \<not> lightByObject eating) \<and> \<not> (\<forall> p a. expectsPardon p a \<longrightarrow> lightByObject a)"
  using assms by blast

lemma an_agents_dignity_can_aggravate_a_lesser_act_without_the_new_opposition_that_changes_its_kind:
  fixes act :: "'a"
    and elevated lightObject aggravated newDisorder reclassified :: "'a \<Rightarrow> bool"
  assumes "elevated act"
    "lightObject act"
    "\<forall> a. elevated a \<longrightarrow> aggravated a"
    "\<forall> a. lightObject a \<longrightarrow> reclassified a \<longrightarrow> newDisorder a"
    "\<not> newDisorder act"
  shows "(aggravated act \<and> \<not> reclassified act) \<and> \<not> (\<forall> a. elevated a \<longrightarrow> reclassified a)"
  using assms by blast

end
