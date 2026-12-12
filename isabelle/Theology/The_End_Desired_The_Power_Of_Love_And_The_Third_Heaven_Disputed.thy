theory The_End_Desired_The_Power_Of_Love_And_The_Third_Heaven_Disputed
  imports Rapture_And_Knowledge Aquinas_PropheticSightAndKnowledgeFromEffects Moses_David_Samuel_And_The_Stages_Of_Revelation_Disputed
begin

lemma an_inclination_toward_the_divine_end_does_not_supply_the_ordinary_sensory_mode_in_every_approach_to_it:
  fixes endOf :: "'e \<Rightarrow> 'g"
    and ordinary sensesActive :: "'e \<Rightarrow> bool"
    and ascent customary :: "'e"
  assumes "endOf ascent = endOf customary"
    "ordinary customary"
    "\<forall> e. ordinary e \<longrightarrow> sensesActive e"
    "\<not> sensesActive ascent"
  shows "endOf ascent = endOf customary \<and> ordinary customary \<and> \<not> ordinary ascent"
  using assms by blast

lemma a_good_proportioned_to_the_dignity_of_an_image_bearer_can_exceed_the_bearers_power_to_attain_it:
  fixes fitting exceeds unaided :: "'g \<Rightarrow> bool"
    and divineGood :: "'g"
  assumes "fitting divineGood"
    "exceeds divineGood"
    "\<forall> g. unaided g \<longrightarrow> \<not> exceeds g"
  shows "fitting divineGood \<and> \<not> (\<forall> g. fitting g \<longrightarrow> unaided g)"
  using assms by blast

lemma an_exterior_elevation_can_exceed_our_power_without_a_will_opposed_to_the_end_reached:
  fixes raised beyond selfMoved endDesired :: "'e \<Rightarrow> bool"
    and ascent :: "'e"
  assumes "raised ascent"
    "beyond ascent"
    "\<forall> e. selfMoved e \<longrightarrow> \<not> beyond e"
    "endDesired ascent"
  shows "(\<exists> e. raised e \<and> \<not> selfMoved e) \<and> endDesired ascent"
proof
 show "\<exists>e. raised e \<and> \<not> selfMoved e" by (rule an_external_elevation_can_exceed_the_subjects_natural_mode[where extrinsicallyRaised=raised and exceedsNaturalMode=beyond and ordinarySelfMotion=selfMoved and ascent=ascent, OF assms(1-3)])
 show "endDesired ascent" by (rule assms(4))
qed

lemma the_pauline_gloss_uses_elevation_beyond_nature_for_the_mode_of_an_act_whose_end_can_be_desired:
  fixes raised beyond selfMoved endDesired :: "'e \<Rightarrow> bool"
    and ascent :: "'e"
  assumes "raised ascent"
    "beyond ascent"
    "\<forall> e. selfMoved e \<longrightarrow> \<not> beyond e"
    "endDesired ascent"
  shows "(\<exists> e. raised e \<and> \<not> selfMoved e) \<and> endDesired ascent"
  by (rule an_exterior_elevation_can_exceed_our_power_without_a_will_opposed_to_the_end_reached[where raised=raised and beyond=beyond and selfMoved=selfMoved and endDesired=endDesired and ascent=ascent, OF assms])

lemma romans_one_and_the_rapture_model_two_different_modes_of_tending_to_god:
  fixes endOf :: "'e \<Rightarrow> 'g"
    and ordinary sensesActive :: "'e \<Rightarrow> bool"
    and ascent customary :: "'e"
  assumes "endOf ascent = endOf customary"
    "ordinary customary"
    "\<forall> e. ordinary e \<longrightarrow> sensesActive e"
    "\<not> sensesActive ascent"
  shows "endOf ascent = endOf customary \<and> ordinary customary \<and> \<not> ordinary ascent"
  by (rule an_inclination_toward_the_divine_end_does_not_supply_the_ordinary_sensory_mode_in_every_approach_to_it[where endOf=endOf and ordinary=ordinary and sensesActive=sensesActive and ascent=ascent and customary=customary, OF assms])

lemma supernatural_help_can_answer_a_limit_of_power_where_the_end_remains_fitting_to_human_dignity:
  fixes fitting exceeds unaided :: "'g \<Rightarrow> bool"
    and divineGood :: "'g"
  assumes "fitting divineGood"
    "exceeds divineGood"
    "\<forall> g. unaided g \<longrightarrow> \<not> exceeds g"
  shows "fitting divineGood \<and> \<not> (\<forall> g. fitting g \<longrightarrow> unaided g)"
  by (rule a_good_proportioned_to_the_dignity_of_an_image_bearer_can_exceed_the_bearers_power_to_attain_it[where fitting=fitting and exceeds=exceeds and unaided=unaided and divineGood=divineGood, OF assms])

lemma a_preferred_end_can_be_attained_by_a_mode_above_free_choices_power:
  fixes raised beyond selfMoved endDesired :: "'e \<Rightarrow> bool"
    and ascent :: "'e"
  assumes "raised ascent"
    "beyond ascent"
    "\<forall> e. selfMoved e \<longrightarrow> \<not> beyond e"
    "endDesired ascent"
  shows "(\<exists> e. raised e \<and> \<not> selfMoved e) \<and> endDesired ascent"
  by (rule an_exterior_elevation_can_exceed_our_power_without_a_will_opposed_to_the_end_reached[where raised=raised and beyond=beyond and selfMoved=selfMoved and endDesired=endDesired and ascent=ascent, OF assms])

lemma love_as_the_cause_of_an_ecstasy_does_not_fix_the_faculty_by_which_its_object_is_known:
  fixes movedByLove knows truthDisclosed enjoys :: "'e \<Rightarrow> bool"
    and ascent :: "'e"
  assumes "movedByLove ascent"
    "knows ascent"
    "\<forall> e. knows e \<longrightarrow> truthDisclosed e"
    "\<forall> e. truthDisclosed e \<longrightarrow> enjoys e"
  shows "movedByLove ascent \<and> knows ascent \<and> enjoys ascent"
proof
 show "movedByLove ascent" by (rule assms(1))
 show "knows ascent \<and> enjoys ascent" by (rule delight_in_what_is_seen_need_not_be_the_power_in_which_rapture_terminates[where intellectualVision=knows and delighted=enjoys and followsVision=truthDisclosed and ascent=ascent, OF assms(2-4)])
qed

lemma gregorys_prodigal_and_peter_show_that_going_beyond_ones_ordinary_attention_has_more_than_one_direction:
  fixes excess followsHigher followsLower :: "'e \<Rightarrow> bool"
    and prodigal peter :: "'e"
  assumes "excess prodigal \<and> followsLower prodigal"
    "excess peter \<and> followsHigher peter"
    "\<forall> e. followsLower e \<longrightarrow> \<not> followsHigher e"
  shows "prodigal \<noteq> peter \<and> \<not> (\<forall> e. excess e \<longrightarrow> followsHigher e)"
  using assms by metis

lemma two_distinct_affective_causes_can_explain_a_withdrawal_without_identifying_its_object:
  fixes causes :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and fear love :: "'c"
    and frightened delighted :: "'e"
    and withdraws :: "'e \<Rightarrow> bool"
  assumes "fear \<noteq> love"
    "causes fear frightened"
    "causes love delighted"
    "\<forall> c e. causes c e \<longrightarrow> withdraws e"
  shows "(\<exists> c d. c \<noteq> d \<and> causes c frightened \<and> causes d delighted) \<and> withdraws frightened \<and> withdraws delighted"
  using assms by blast

lemma augustines_psalm_distinguishes_an_ecstasy_of_revelation_from_alienation_by_fear:
  fixes undergoes receives fears :: "'e \<Rightarrow> bool"
    and episode :: "'e"
  assumes "receives episode"
    "\<forall> e. receives e \<longrightarrow> undergoes e"
    "\<not> fears episode"
  shows "undergoes episode \<and> \<not> (\<forall> e. undergoes e \<longrightarrow> fears e)"
  using assms by blast

lemma dionysiuss_love_can_move_attention_beyond_itself_while_the_intellect_knows_and_delight_follows:
  fixes movedByLove knows truthDisclosed enjoys :: "'e \<Rightarrow> bool"
    and ascent :: "'e"
  assumes "movedByLove ascent"
    "knows ascent"
    "\<forall> e. knows e \<longrightarrow> truthDisclosed e"
    "\<forall> e. truthDisclosed e \<longrightarrow> enjoys e"
  shows "movedByLove ascent \<and> knows ascent \<and> enjoys ascent"
  by (rule love_as_the_cause_of_an_ecstasy_does_not_fix_the_faculty_by_which_its_object_is_known[where movedByLove=movedByLove and knows=knows and truthDisclosed=truthDisclosed and enjoys=enjoys and ascent=ascent, OF assms])

lemma the_prodigals_lower_appetite_does_not_exemplify_the_same_direction_as_attention_to_divine_things:
  fixes excess followsHigher followsLower :: "'e \<Rightarrow> bool"
    and prodigal peter :: "'e"
  assumes "excess prodigal \<and> followsLower prodigal"
    "excess peter \<and> followsHigher peter"
    "\<forall> e. followsLower e \<longrightarrow> \<not> followsHigher e"
  shows "prodigal \<noteq> peter \<and> \<not> (\<forall> e. excess e \<longrightarrow> followsHigher e)"
  by (rule gregorys_prodigal_and_peter_show_that_going_beyond_ones_ordinary_attention_has_more_than_one_direction[where excess=excess and followsHigher=followsHigher and followsLower=followsLower and prodigal=prodigal and peter=peter, OF assms])

lemma fear_of_an_evil_and_love_of_a_good_can_each_move_the_mind_out_of_its_usual_attention:
  fixes causes :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and fear love :: "'c"
    and frightened delighted :: "'e"
    and withdraws :: "'e \<Rightarrow> bool"
  assumes "fear \<noteq> love"
    "causes fear frightened"
    "causes love delighted"
    "\<forall> c e. causes c e \<longrightarrow> withdraws e"
  shows "(\<exists> c d. c \<noteq> d \<and> causes c frightened \<and> causes d delighted) \<and> withdraws frightened \<and> withdraws delighted"
  by (rule two_distinct_affective_causes_can_explain_a_withdrawal_without_identifying_its_object[where causes=causes and fear=fear and love=love and frightened=frightened and delighted=delighted and withdraws=withdraws, OF assms])

lemma peters_and_pauls_raptures_can_differ_in_object_even_if_both_withdraw_from_the_senses:
  fixes rapt seesEssence seesFigure :: "'p \<Rightarrow> bool"
    and peter paul :: "'p"
  assumes "rapt peter \<and> seesFigure peter \<and> \<not> seesEssence peter"
    "rapt paul \<and> seesEssence paul"
  shows "peter \<noteq> paul \<and> \<not> (\<forall> p q. rapt p \<longrightarrow> rapt q \<longrightarrow> (seesEssence p \<longleftrightarrow> seesEssence q))"
  using assms by metis

lemma withdrawal_of_a_granted_vision_excludes_its_permanent_possession_even_if_the_act_has_the_same_object:
  fixes sees :: "'t \<Rightarrow> bool"
    and permanent :: "bool"
    and ascent returnToLife :: "'t"
  assumes "sees ascent"
    "\<not> sees returnToLife"
    "permanent \<longrightarrow> (\<forall> t. sees t)"
  shows "(\<exists> t. sees t) \<and> \<not> permanent"
  by (rule an_episode_of_vision_in_moses_does_not_establish_his_permanent_enjoyment_of_it[where sees=sees and permanent=permanent and mountain=ascent and later=returnToLife, OF assms])

lemma a_retained_disposition_of_faith_does_not_require_its_actual_exercise_during_a_vision_of_the_same_truth:
  fixes sees compels beliefAct hasHabit :: "'e \<Rightarrow> bool"
    and rapture :: "'e"
  assumes "sees rapture"
    "\<forall> e. sees e \<longrightarrow> compels e"
    "\<forall> e. beliefAct e \<longrightarrow> \<not> compels e"
    "hasHabit rapture"
  shows "hasHabit rapture \<and> \<not> beliefAct rapture \<and> \<not> (\<forall> e. hasHabit e \<longrightarrow> beliefAct e)"
  using assms by blast

lemma a_preacher_can_name_a_spiritual_state_by_its_place_without_claiming_to_have_seen_a_corporeal_likeness:
  fixes namesPlace contemplates :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and seesBodilyImage :: "'e \<Rightarrow> bool"
    and ascent :: "'e"
    and heaven :: "'p"
  assumes "namesPlace ascent heaven"
    "contemplates ascent heaven"
    "\<not> seesBodilyImage ascent"
  shows "(\<exists> p. namesPlace ascent p \<and> contemplates ascent p) \<and> \<not> (\<forall> e p. namesPlace e p \<longrightarrow> seesBodilyImage e)"
  using assms by blast

lemma the_identification_of_the_pauline_vision_with_vision_of_the_essence_depends_on_augustines_reading_of_the_ineffable_words:
  fixes heard shares sees :: "'e \<Rightarrow> bool"
    and paul :: "'e"
  assumes "heard paul"
    "\<forall> e. heard e \<longrightarrow> shares e"
    "\<forall> e. shares e \<longrightarrow> sees e"
  shows "sees paul"
  by (rule pauls_ineffable_hearing_supports_an_exceptional_vision_given_the_augustinian_reading[where hearsIneffable=heard and sharesBlessedVision=shares and seesDivineEssence=sees and paul=paul, OF assms])

lemma acts_ten_and_second_corinthians_twelve_support_different_readings_of_the_common_term_rapture:
  fixes rapt seesEssence seesFigure :: "'p \<Rightarrow> bool"
    and peter paul :: "'p"
  assumes "rapt peter \<and> seesFigure peter \<and> \<not> seesEssence peter"
    "rapt paul \<and> seesEssence paul"
  shows "peter \<noteq> paul \<and> \<not> (\<forall> p q. rapt p \<longrightarrow> rapt q \<longrightarrow> (seesEssence p \<longleftrightarrow> seesEssence q))"
  by (rule peters_and_pauls_raptures_can_differ_in_object_even_if_both_withdraw_from_the_senses[where rapt=rapt and seesEssence=seesEssence and seesFigure=seesFigure and peter=peter and paul=paul, OF assms])

lemma the_light_of_glory_can_be_understood_as_a_passing_participation_while_the_beatific_state_is_permanent:
  fixes sees :: "'t \<Rightarrow> bool"
    and permanent :: "bool"
    and ascent returnToLife :: "'t"
  assumes "sees ascent"
    "\<not> sees returnToLife"
    "permanent \<longrightarrow> (\<forall> t. sees t)"
  shows "(\<exists> t. sees t) \<and> \<not> permanent"
  by (rule withdrawal_of_a_granted_vision_excludes_its_permanent_possession_even_if_the_act_has_the_same_object[where sees=sees and permanent=permanent and ascent=ascent and returnToLife=returnToLife, OF assms])

lemma the_distinction_of_habit_and_act_reconciles_pauls_retained_faith_with_the_act_of_vision:
  fixes sees compels beliefAct hasHabit :: "'e \<Rightarrow> bool"
    and rapture :: "'e"
  assumes "sees rapture"
    "\<forall> e. sees e \<longrightarrow> compels e"
    "\<forall> e. beliefAct e \<longrightarrow> \<not> compels e"
    "hasHabit rapture"
  shows "hasHabit rapture \<and> \<not> beliefAct rapture \<and> \<not> (\<forall> e. hasHabit e \<longrightarrow> beliefAct e)"
  by (rule a_retained_disposition_of_faith_does_not_require_its_actual_exercise_during_a_vision_of_the_same_truth[where sees=sees and compels=compels and beliefAct=beliefAct and hasHabit=hasHabit and rapture=rapture, OF assms])

lemma the_pauline_gloss_interprets_the_third_heaven_as_the_life_in_which_god_is_contemplated:
  fixes namesPlace contemplates :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and seesBodilyImage :: "'e \<Rightarrow> bool"
    and ascent :: "'e"
    and heaven :: "'p"
  assumes "namesPlace ascent heaven"
    "contemplates ascent heaven"
    "\<not> seesBodilyImage ascent"
  shows "(\<exists> p. namesPlace ascent p \<and> contemplates ascent p) \<and> \<not> (\<forall> e p. namesPlace e p \<longrightarrow> seesBodilyImage e)"
  by (rule a_preacher_can_name_a_spiritual_state_by_its_place_without_claiming_to_have_seen_a_corporeal_likeness[where namesPlace=namesPlace and contemplates=contemplates and seesBodilyImage=seesBodilyImage and ascent=ascent and heaven=heaven, OF assms])

end
