theory Aquinas_HowAnOutwardActCanSignifyLife
  imports Aquinas_SharedSightAndTheBodyThroughWhichAMessengerAppears Enacted_Figures_And_The_Signs_Of_Rising
begin

lemma a_truthful_messengers_visible_performance_proves_life_if_the_performance_asserts_literally_that_its_body_lives:
  fixes sign :: "'kind"
    and appearsAlive assertsLife lives :: "'kind \<Rightarrow> bool"
  assumes "appearsAlive sign"
    "\<forall> x. appearsAlive x \<longrightarrow> assertsLife x"
    "\<forall> x. assertsLife x \<longrightarrow> lives x"
  shows "assertsLife sign \<and> lives sign"
  using assms by blast

lemma the_nonredundancy_of_eyes_and_nostrils_implies_sensation_only_if_sensing_is_the_only_available_purpose:
  fixes eyes nostrils :: "'kind"
    and formed purposeful senses :: "'kind \<Rightarrow> bool"
  assumes "formed eyes \<and> formed nostrils"
    "\<forall> organ. formed organ \<longrightarrow> purposeful organ"
    "\<forall> organ. purposeful organ \<longrightarrow> senses organ"
  shows "senses eyes \<and> senses nostrils"
  using assms by blast

lemma the_travels_reported_in_genesis_and_tobit_support_vital_walking_if_both_scenes_involve_a_mover_informing_the_body:
  fixes mamre media :: "'kind"
    and travels internal livingMotion :: "'kind \<Rightarrow> bool"
  assumes "travels mamre \<and> travels media"
    "\<forall> x. travels x \<longrightarrow> internal x"
    "\<forall> x. travels x \<longrightarrow> internal x \<longrightarrow> livingMotion x"
  shows "livingMotion mamre \<and> livingMotion media"
  using assms by blast

lemma attributing_aristotles_animal_voice_to_every_scriptural_report_of_angelic_speech_would_imply_an_animate_bodily_organ:
  fixes announcement :: "'kind"
    and narratedSpeaking biologicalVoice animateOrgan :: "'kind \<Rightarrow> bool"
  assumes "narratedSpeaking announcement"
    "\<forall> s. narratedSpeaking s \<longrightarrow> biologicalVoice s"
    "\<forall> s. biologicalVoice s \<longrightarrow> animateOrgan s"
  shows "biologicalVoice announcement \<and> (\<exists> s. animateOrgan s)"
  using assms by blast

lemma transferring_the_sign_from_christs_meal_to_the_visitors_at_mamre_requires_the_same_sense_of_eating_in_both:
  fixes risen visitors :: "'kind"
    and reportedMeal nutritive alive :: "'kind \<Rightarrow> bool"
  assumes "reportedMeal risen"
    "reportedMeal visitors"
    "\<forall> x. reportedMeal x \<longrightarrow> nutritive x"
    "\<forall> x. nutritive x \<longrightarrow> alive x"
  shows "alive risen \<and> alive visitors"
  using assms by blast

lemma a_birth_in_genesis_would_establish_an_angelic_vital_act_if_the_sons_of_god_were_angels_and_were_the_generative_subjects:
  fixes father :: "'kind"
    and sonOfGod angel generates exercisesLife :: "'kind \<Rightarrow> bool"
  assumes "sonOfGod father \<and> generates father"
    "\<forall> x. sonOfGod x \<longrightarrow> angel x"
    "\<forall> x. generates x \<longrightarrow> exercisesLife x"
  shows "\<exists> x. angel x \<and> exercisesLife x"
  using assms by blast

lemma the_denial_of_life_to_the_assumed_body_excludes_proper_vital_operations_of_that_body:
  fixes body messenger :: "'kind"
    and alive actsVitally :: "'kind \<Rightarrow> bool"
  assumes "\<not> alive body"
    "alive messenger"
    "\<forall> x. actsVitally x \<longrightarrow> alive x"
  shows "body \<noteq> messenger \<and> \<not> actsVitally body"
  using assms by metis

lemma aristotles_rule_about_act_and_potency_applied_to_an_assumed_body_excludes_its_exercise_of_sense:
  fixes body :: "'kind"
    and sensed senses sensoryPower :: "'kind \<Rightarrow> bool"
  assumes "sensed body"
    "\<not> sensoryPower body"
    "\<forall> x. senses x \<longrightarrow> sensoryPower x"
  shows "(sensed body \<and> \<not> senses body) \<and> \<not> (\<forall> x. sensed x \<longrightarrow> senses x)"
  using assms by blast

lemma real_displacement_and_real_sound_can_occur_in_the_absence_of_organic_walking_and_speech:
  fixes body :: "'kind"
    and sound moves alive voices walks :: "'kind \<Rightarrow> bool"
  assumes "sound body"
    "moves body"
    "\<not> alive body"
    "\<forall> x. voices x \<longrightarrow> alive x"
    "\<forall> x. walks x \<longrightarrow> alive x"
  shows "(sound body \<and> moves body) \<and> (\<not> voices body \<and> \<not> walks body)"
  using bodily_motion_without_a_vital_operation[where assumedBody=body and outwardSound=sound and alive=alive and vitalSpeech=voices] assms by blast

lemma a_bodily_figure_can_truthfully_designate_an_intellectual_operation_without_asserting_that_the_figure_is_a_living_human:
  fixes likeness human :: "'kind"
    and pointsToMessenger pointsToHuman assertsHuman fulfilled :: "'kind \<Rightarrow> bool"
  assumes "pointsToMessenger likeness \<and> \<not> assertsHuman likeness"
    "\<forall> x. pointsToMessenger x \<longrightarrow> fulfilled x"
    "pointsToHuman human \<and> \<not> pointsToMessenger human"
  shows "(fulfilled likeness \<and> \<not> assertsHuman likeness) \<and> (likeness \<noteq> human \<and> \<not> (\<forall> x. fulfilled x \<longrightarrow> assertsHuman x))"
  using assms by metis

lemma the_eye_and_nostrils_of_an_angelic_figure_can_have_different_significations_without_either_being_an_organ_of_sensation:
  fixes eyes nostrils :: "'person"
    and knowledge discernment :: "'kind"
    and signifies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and senses hasPurpose :: "'person \<Rightarrow> bool"
  assumes "signifies eyes knowledge \<and> signifies nostrils discernment"
    "\<forall> x k. signifies x k \<longrightarrow> hasPurpose x"
    "\<not> senses eyes \<and> \<not> senses nostrils"
  shows "((hasPurpose eyes \<and> \<not> senses eyes) \<and> (hasPurpose nostrils \<and> \<not> senses nostrils)) \<and> \<not> (\<forall> x. hasPurpose x \<longrightarrow> senses x)"
  using assms by blast

lemma a_messenger_whose_presence_follows_one_moving_body_changes_place_by_accident_while_an_omnipresent_agent_need_not:
  fixes angel god :: "'person"
    and start finish :: "'kind"
    and here there :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "here angel start \<and> \<not> there angel start"
    "there angel finish \<and> \<not> here angel finish"
    "\<forall> t. here god t \<and> there god t"
  shows "(start \<noteq> finish \<and> angel \<noteq> god) \<and> ((here angel start \<and> \<not> here angel finish) \<and> (here god start \<and> here god finish))"
  using assms by metis

lemma rotation_of_a_marked_part_does_not_carry_a_power_indexed_to_the_same_site_at_each_stage:
  fixes initial later :: "'person"
    and east west :: "'kind"
    and movingPart operativeSite :: "'person \<Rightarrow> 'kind"
  assumes "movingPart initial = east \<and> movingPart later = west"
    "\<forall> t. operativeSite t = east"
    "east \<noteq> west"
  shows "(movingPart initial = operativeSite initial \<and> movingPart later \<noteq> operativeSite later) \<and> initial \<noteq> later"
  using assms by metis

lemma a_sound_like_a_human_voice_can_communicate_a_message_without_being_animal_voice_in_aristotles_sense:
  fixes sign :: "'kind"
    and audible intelligible animated voice :: "'kind \<Rightarrow> bool"
  assumes "audible sign \<and> intelligible sign"
    "\<not> animated sign"
    "\<forall> x. voice x \<longrightarrow> animated x"
  shows "(audible sign \<and> intelligible sign \<and> \<not> voice sign) \<and> \<not> (\<forall> x. audible x \<longrightarrow> intelligible x \<longrightarrow> voice x)"
  using assms by blast

lemma actual_assimilation_of_the_food_and_capacity_for_nourishment_make_different_contributions_to_aquinass_two_meals:
  fixes christ angel :: "'kind"
    and received capable assimilated ate needsFood :: "'kind \<Rightarrow> bool"
  assumes "received christ \<and> received angel"
    "capable christ \<and> \<not> capable angel"
    "\<not> assimilated christ \<and> \<not> assimilated angel"
    "\<forall> x. ate x \<longleftrightarrow> received x \<and> capable x"
    "\<not> needsFood christ"
  shows "((ate christ \<and> \<not> assimilated christ) \<and> (\<not> ate angel \<and> \<not> assimilated angel)) \<and> ((capable christ \<and> \<not> needsFood christ) \<and> angel \<noteq> christ)"
  using christs_ability_to_eat_and_his_freedom_from_need_are_consistent_with_the_difference_between_his_meal_and_the_angels[where christ=christ and angel=angel and ate=ate and neededFood=needsFood and couldEat=capable] assms by blast

lemma a_real_outward_meal_without_nutritional_need_leaves_open_whether_the_assumed_body_has_its_own_nutritive_power:
  fixes nutritive figurative :: "'kind"
    and outward needs hasPower :: "'kind \<Rightarrow> bool"
  assumes "outward nutritive \<and> \<not> needs nutritive \<and> hasPower nutritive"
    "outward figurative \<and> \<not> needs figurative \<and> \<not> hasPower figurative"
  shows "(nutritive \<noteq> figurative \<and> (\<exists> x. outward x \<and> \<not> needs x \<and> hasPower x)) \<and> \<not> (\<forall> x. outward x \<longrightarrow> \<not> needs x \<longrightarrow> hasPower x)"
  using assms by metis

lemma the_latin_tobit_ascribes_invisible_food_while_the_greek_calls_the_spectacle_a_vision_and_both_qualify_the_ordinary_meal:
  fixes latin greek :: "'kind"
    and qualifiesMeal mentionsInvisibleFood callsVision :: "'kind \<Rightarrow> bool"
  assumes "qualifiesMeal latin \<and> mentionsInvisibleFood latin"
    "qualifiesMeal greek \<and> callsVision greek \<and> \<not> mentionsInvisibleFood greek"
  shows "(qualifiesMeal latin \<and> qualifiesMeal greek) \<and> (latin \<noteq> greek \<and> \<not> (\<forall> x. qualifiesMeal x \<longrightarrow> mentionsInvisibleFood x))"
  using assms by metis

lemma reports_about_incubi_do_not_identify_the_sons_of_god_in_genesis_with_holy_angels:
  fixes sethite reported :: "'kind"
    and calledSon holyAngel subjectOfReport :: "'kind \<Rightarrow> bool"
  assumes "calledSon sethite"
    "\<not> holyAngel sethite"
    "subjectOfReport reported"
    "\<not> subjectOfReport sethite"
  shows "(sethite \<noteq> reported \<and> \<not> (\<forall> x. calledSon x \<longrightarrow> holyAngel x)) \<and> \<not> (\<forall> x. calledSon x \<longrightarrow> subjectOfReport x)"
  using assms by metis

lemma augustines_roman_family_supplies_a_counterexample_to_inferring_nonhuman_parentage_from_great_stature:
  fixes woman mother father :: "'kind"
    and tall human :: "'kind \<Rightarrow> bool"
    and parent :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "tall woman"
    "parent mother woman \<and> parent father woman"
    "\<not> tall mother \<and> \<not> tall father"
    "human mother \<and> human father"
  shows "(\<exists> x. tall x \<and> (\<exists> y. parent y x \<and> human y \<and> \<not> tall y)) \<and> \<not> (\<forall> x. tall x \<longrightarrow> (\<forall> y. parent y x \<longrightarrow> tall y))"
  using assms by blast

lemma the_agent_transferring_a_material_principle_is_distinct_from_its_originator_in_the_supposed_case:
  fixes human intermediary child :: "'person"
    and seed :: "'kind"
    and originates carries :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and fromSeed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and fatherOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "originates human seed"
    "carries intermediary seed \<and> \<not> originates intermediary seed"
    "fromSeed child seed"
    "\<forall> p c s. fromSeed c s \<longrightarrow> (fatherOf p c \<longleftrightarrow> originates p s)"
  shows "(fatherOf human child \<and> \<not> fatherOf intermediary child) \<and> \<not> (\<forall> p. carries p seed \<longrightarrow> fatherOf p child)"
  using assms by blast

end
