theory Aquinas_ThePlaceOfAnActAndTheReachOfItsMeaning
  imports Aquinas_ConsultationPraiseAndTheKnowledgeOfTheAddressee Lombard_Degrees_Of_Beatitude_And_Final_Will_Arguments
begin

lemma the_damascenes_assignment_of_an_angel_to_one_station_does_not_locate_every_recipient_of_its_message_at_that_station:
  fixes station far :: "'place"
    and occurs perceived :: "'place \<Rightarrow> bool"
  assumes "station \<noteq> far"
    "\<forall> p. occurs p \<longleftrightarrow> p = station"
    "perceived far"
  shows "occurs station \<and> \<not> occurs far \<and> \<not> (\<forall> p. perceived p \<longrightarrow> occurs p)"
  using assms by metis

lemma isaiahs_description_of_two_seraphim_calling_does_not_measure_the_distance_between_them:
  fixes farCall praise :: "'event"
    and remote cry :: "'event \<Rightarrow> bool"
  assumes "remote farCall \<and> cry farCall"
    "\<not> remote praise \<and> cry praise"
  shows "(\<exists> e. remote e \<and> cry e) \<and> \<not> (\<forall> e. cry e \<longrightarrow> remote e)"
  using assms by blast

lemma the_chasm_which_prevents_crossing_in_luke_does_not_prevent_the_rich_man_and_abraham_from_addressing_each_other:
  fixes richMan abraham :: "'person"
    and crosses addresses :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<not> crosses richMan abraham \<and> \<not> crosses abraham richMan"
    "addresses richMan abraham \<and> addresses abraham richMan"
  shows "(addresses richMan abraham \<and> \<not> crosses richMan abraham) \<and> (addresses abraham richMan \<and> \<not> crosses abraham richMan) \<and> \<not> (\<forall> p q. addresses p q \<longrightarrow> crosses p q)"
  using assms by blast

lemma the_conversation_in_luke_and_the_distinct_fates_of_lazarus_and_the_rich_man_need_no_inference_to_a_bodily_vocal_organ:
  fixes dreamer :: "'subject"
    and richMan lazarus abraham :: "'person"
    and walking likeness isBody :: "'subject \<Rightarrow> bool"
    and inPain rests :: "'person \<Rightarrow> bool"
    and talks :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "walking dreamer"
    "\<forall> s. walking s \<longrightarrow> likeness s"
    "\<not> isBody dreamer"
    "inPain richMan"
    "rests lazarus"
    "talks richMan abraham"
  shows "(talks richMan abraham \<and> inPain richMan \<and> rests lazarus) \<and> \<not> (\<forall> s. likeness s \<longrightarrow> isBody s)"
  using the_certain_contrast_of_the_rich_man_and_lazarus_does_not_settle_the_corporeal_interpretation_of_the_images[where dreamingSoul=dreamer and richMan=richMan and lazarus=lazarus and appearsToWalk=walking and bodyLikeness=likeness and isBody=isBody and inPain=inPain and atRest=rests, OF assms(1-5)] assms(6) by blast

lemma the_absence_of_a_spatial_medium_leaves_no_distance_that_can_block_angelic_speech_by_interruption_of_that_medium:
  fixes speech :: "'act"
    and purelyIntellectual needsMedium limited :: "'act \<Rightarrow> bool"
    and blocked :: "'act \<Rightarrow> 'distance \<Rightarrow> bool"
  assumes "purelyIntellectual speech"
    "\<forall> a. purelyIntellectual a \<longrightarrow> \<not> needsMedium a"
    "\<forall> a. limited a \<longrightarrow> needsMedium a"
    "\<forall> a d. blocked a d \<longrightarrow> limited a"
  shows "\<not> limited speech \<and> (\<forall> d. \<not> blocked speech d)"
  using intellectual_speech_has_no_spatial_medium_to_be_blocked[where speech=speech and requiresMedium=needsMedium and limitedByDistance=limited and purelyIntellectual=purelyIntellectual, OF assms(1-3)] assms(4) by blast

lemma a_thought_present_in_its_speaker_can_be_perceived_by_one_to_whom_it_is_directed_at_another_place:
  fixes speaker hearer :: "'angel"
    and location :: "'angel \<Rightarrow> 'place"
    and beholds directed understands :: "'angel \<Rightarrow> 'angel \<Rightarrow> bool"
  assumes "location speaker \<noteq> location hearer"
    "beholds hearer speaker"
    "directed speaker hearer"
    "\<forall> a b. beholds b a \<longrightarrow> directed a b \<longrightarrow> understands b a"
  shows "understands hearer speaker \<and> speaker \<noteq> hearer \<and> \<not> (\<forall> a b. understands b a \<longrightarrow> location a = location b)"
  using assms by metis

lemma gregorys_measure_of_a_cry_by_desire_can_distinguish_two_cries_at_one_distance:
  fixes quieter stronger :: "'event"
    and distance longing cry :: "'event \<Rightarrow> nat"
  assumes "distance quieter = distance stronger"
    "longing quieter < longing stronger"
    "\<forall> a b. longing a < longing b \<longrightarrow> cry a < cry b"
  shows "cry quieter < cry stronger \<and> \<not> (\<forall> a b. distance a = distance b \<longrightarrow> cry a = cry b)"
  using assms by (metis less_irrefl)

end
