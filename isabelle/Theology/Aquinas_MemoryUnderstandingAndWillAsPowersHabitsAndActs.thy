theory Aquinas_MemoryUnderstandingAndWillAsPowersHabitsAndActs
  imports Aquinas_WhatRemainsInAnIntellectBetweenTwoActsOfUnderstanding
begin

lemma distinction_from_will_cannot_of_itself_determine_whether_the_two_intellectual_names_stand_for_one_power:
  fixes memory understanding will :: "'kind"
  assumes "memory = understanding"
    "memory \<noteq> will"
  shows "(memory \<noteq> will \<and> understanding \<noteq> will) \<and> \<not> (memory \<noteq> will \<longrightarrow> memory \<noteq> understanding)"
  using assms by metis

lemma transferring_the_distinction_of_sensory_powers_requires_the_relevant_temporal_aspect_to_remain_a_formal_difference:
  fixes sense thought :: "'kind"
    and datedAspect splits :: "'kind \<Rightarrow> bool"
  assumes "datedAspect sense \<and> splits sense"
    "\<not> datedAspect thought"
    "\<forall> x. splits x \<longrightarrow> datedAspect x"
  shows "(splits sense \<and> \<not> splits thought) \<and> \<not> (\<forall> x y. splits x \<longrightarrow> splits y)"
  using assms by blast

lemma an_act_and_its_habitual_source_can_share_a_power_and_scope_while_the_derivation_between_them_is_asymmetric:
  fixes habit exercise :: "'person"
    and faculty scope :: "'person \<Rightarrow> 'kind"
    and fromState :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromState exercise habit"
    "\<forall> x. \<not> fromState x x"
    "faculty habit = faculty exercise"
    "scope exercise = scope habit"
  shows "(exercise \<noteq> habit \<and> scope exercise = scope habit \<and> faculty exercise = faculty habit) \<and> \<not> (\<forall> x y. fromState x y \<longrightarrow> faculty x \<noteq> faculty y)"
  using assms by metis

lemma a_receptive_intellect_that_is_already_the_store_of_forms_can_exercise_the_office_assigned_to_intellectual_memory:
  fixes intellect :: "'person"
    and form :: "'kind"
    and keeps :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and attended :: "'kind \<Rightarrow> bool"
    and store :: "'person \<Rightarrow> bool"
  assumes "keeps intellect form \<and> \<not> attended form"
    "\<forall> p. (\<exists> x. keeps p x \<and> \<not> attended x) \<longrightarrow> store p"
  shows "store intellect \<and> (\<exists> p. p = intellect \<and> store p)"
  using assms by blast

lemma a_difference_between_black_and_white_does_not_multiply_sight_when_color_is_its_proper_object:
  fixes white black :: "'person"
    and color :: "'kind"
    and aspect faculty :: "'person \<Rightarrow> 'kind"
  assumes "aspect white = color \<and> aspect black = color"
    "white \<noteq> black"
    "\<forall> x y. aspect x = aspect y \<longrightarrow> faculty x = faculty y"
  shows "(white \<noteq> black \<and> faculty white = faculty black) \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> faculty x \<noteq> faculty y)"
  by (rule white_and_black_have_one_formal_sensory_object_even_though_their_opposed_determinations_differ[where white=white and black=black and color=color and aspect=aspect and faculty=faculty, OF assms])

lemma receiving_and_retaining_share_the_passive_mode_while_actualizing_the_object_marks_the_agent_intellect:
  fixes memory reception agent :: "'person"
    and commonBeing receptiveAspect productiveAspect :: "'kind"
    and formalObject mode :: "'person \<Rightarrow> 'kind"
  assumes "formalObject memory = commonBeing \<and> formalObject reception = commonBeing"
    "mode memory = receptiveAspect \<and> mode reception = receptiveAspect"
    "mode agent = productiveAspect"
    "productiveAspect \<noteq> receptiveAspect"
    "\<forall> x y. formalObject x = formalObject y \<longrightarrow> mode x = mode y \<longrightarrow> x = y"
  shows "(memory = reception \<and> agent \<noteq> reception) \<and> agent \<noteq> memory"
  proof -
  have e: "memory = reception" using retention_and_reception_belong_to_one_possible_intellect[where memory=memory and reception=reception and intelligible=commonBeing and formalObject=formalObject and mode=mode and receptiveMode=receptiveAspect] assms by blast
  show ?thesis using e assms by metis
qed

lemma the_masters_three_relative_powers_can_share_one_mind_while_remaining_distinct_in_the_respects_he_names:
  fixes memory intellect will :: "'person"
    and mind :: "'kind"
    and bearer role :: "'person \<Rightarrow> 'kind"
  assumes "bearer memory = mind"
    "bearer intellect = mind"
    "bearer will = mind"
    "role memory \<noteq> role intellect"
    "role memory \<noteq> role will"
    "role intellect \<noteq> role will"
  shows "(bearer memory = bearer intellect \<and> bearer intellect = bearer will) \<and> (memory \<noteq> intellect \<and> memory \<noteq> will \<and> intellect \<noteq> will)"
  proof -
  note h = three_relative_descriptions_of_one_mind_do_not_identify_the_powers_by_which_it_remembers_understands_and_wills[where memory=memory and intellect=intellect and will=will and mind=mind and bearer=bearer and role=role, OF assms]
  show ?thesis using h by blast
qed

lemma habitual_knowledge_can_remain_when_attention_moves_from_music_to_geometry:
  fixes music geometry :: "'kind"
    and knows loves attends :: "'kind \<Rightarrow> bool"
  assumes "knows music \<and> loves music"
    "attends geometry \<and> \<not> attends music"
  shows "(music \<noteq> geometry \<and> knows music \<and> loves music \<and> attends geometry) \<and> \<not> (\<forall> x. knows x \<longrightarrow> attends x)"
  using assms by metis

lemma forming_the_current_mental_word_and_loving_it_require_more_than_the_habitual_availability_of_its_source:
  fixes resting considering :: "'person"
    and content :: "'kind"
    and retained thinks word :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and joins :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "retained resting content \<and> retained considering content"
    "\<not> thinks resting content"
    "thinks considering content"
    "\<forall> p k. word p k \<longleftrightarrow> retained p k \<and> thinks p k"
    "\<forall> p k. word p k \<longrightarrow> joins p k"
  shows "(retained resting content \<and> \<not> word resting content) \<and> (word considering content \<and> joins considering content)"
  using assms by blast

lemma two_intellectual_acts_at_different_times_can_reach_the_same_undated_nature_without_demanding_two_receptive_powers:
  fixes yesterday today :: "'person"
    and nature :: "'kind"
    and timeOf :: "'person \<Rightarrow> nat"
    and objectOf faculty :: "'person \<Rightarrow> 'kind"
    and reflectsOn :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and essentiallyAt :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "timeOf yesterday < timeOf today"
    "objectOf yesterday = nature \<and> objectOf today = nature"
    "reflectsOn today yesterday"
    "\<forall> k n. essentiallyAt k n \<longrightarrow> (\<forall> p. objectOf p = k \<longrightarrow> timeOf p = n)"
    "\<forall> a b. objectOf a = objectOf b \<longrightarrow> faculty a = faculty b"
  shows "(yesterday \<noteq> today \<and> faculty yesterday = faculty today) \<and> \<not> essentiallyAt nature (timeOf yesterday)"
  proof -
  have h: "(reflectsOn today yesterday \<and> objectOf yesterday = objectOf today \<and> yesterday \<noteq> today) \<and> \<not> essentiallyAt nature (timeOf yesterday)" using remembering_ones_earlier_act_of_understanding_does_not_make_the_nature_understood_essentially_past[where yesterday=yesterday and today=today and oneNature=nature and timeOf=timeOf and objectOf=objectOf and reflectsOn=reflectsOn and essentiallyAt=essentiallyAt] assms by blast
  show ?thesis using h assms by blast
qed

lemma a_present_understanding_can_equal_in_content_what_is_retained_and_arise_from_it_in_the_same_intellectual_power:
  fixes habit act :: "'person"
    and power content :: "'person \<Rightarrow> 'kind"
    and exercises :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "exercises act habit"
    "\<forall> x. \<not> exercises x x"
    "\<forall> a h. exercises a h \<longrightarrow> content a = content h \<and> power a = power h"
  shows "(content act = content habit \<and> power act = power habit \<and> act \<noteq> habit) \<and> \<not> (\<forall> a h. exercises a h \<longrightarrow> power a \<noteq> power h)"
  using assms by metis

end
