theory Aquinas_BeingAwakeBeingAsleepAndFormingAnInteriorWord
  imports Aquinas_TheCoinTheFootprintAndTheTwoTriadsOfVision
begin

lemma the_certainty_of_being_can_be_presupposed_by_knowing_and_loving_it_without_being_the_present_act_of_either:
  fixes self :: "'person"
    and deceived existsNow knowsBeing lovesBeing :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. deceived x \<longrightarrow> existsNow x"
    "knowsBeing self"
    "\<forall> x. knowsBeing x \<longrightarrow> existsNow x"
    "lovesBeing self"
  shows "(existsNow self \<and> knowsBeing self \<and> lovesBeing self) \<and> \<not> (\<exists> x. deceived x \<and> \<not> existsNow x)"
  using assms by blast

lemma the_presence_of_a_mind_as_the_bearer_of_knowledge_and_love_does_not_turn_the_bearer_into_an_act:
  fixes mind knowledge love :: "'thing"
    and act :: "'thing \<Rightarrow> bool"
    and ofSubject :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes "\<not> act mind"
    "act knowledge \<and> act love"
    "ofSubject knowledge mind \<and> ofSubject love mind"
  shows "(knowledge \<noteq> mind \<and> love \<noteq> mind) \<and> \<not> (\<forall> x y. act x \<longrightarrow> ofSubject x y \<longrightarrow> act y)"
  using assms by metis

lemma the_masters_three_natural_powers_of_one_soul_provide_a_reading_of_the_names_distinct_from_three_actual_operations:
  fixes memory intellect will :: "'faculty"
    and mind :: "'mind"
    and bearer role :: "'faculty \<Rightarrow> 'mind"
    and active :: "'faculty \<Rightarrow> bool"
  assumes "bearer memory = mind"
    "bearer intellect = mind"
    "bearer will = mind"
    "role memory \<noteq> role intellect"
    "role memory \<noteq> role will"
    "role intellect \<noteq> role will"
    "\<not> active intellect"
  shows "(bearer memory = bearer intellect \<and> bearer intellect = bearer will) \<and> (memory \<noteq> intellect \<and> memory \<noteq> will \<and> intellect \<noteq> will) \<and> \<not> (\<forall> f. bearer f = mind \<longrightarrow> active f)"
  using the_masters_three_relative_powers_can_share_one_mind_while_remaining_distinct_in_the_respects_he_names[where memory=memory and intellect=intellect and will=will and mind=mind and bearer=bearer and role=role, OF assms(1,2,3,4,5,6)] assms(2,7) by blast

lemma an_abiding_image_cannot_be_identical_without_qualification_to_a_particular_act_intermitted_during_sleep:
  fixes sleep :: "'time"
    and image act :: "'time \<Rightarrow> bool"
  assumes "\<forall> t. image t"
    "\<not> act sleep"
  shows "(image sleep \<and> \<not> act sleep) \<and> \<not> (\<forall> t. image t \<longleftrightarrow> act t)"
  using assms by blast

lemma actual_vision_supplies_a_term_in_the_sensory_triad_that_is_absent_when_the_power_is_present_but_idle:
  fixes openEyes shut :: "'time"
    and power vision formedTriad :: "'time \<Rightarrow> bool"
  assumes "power openEyes \<and> power shut"
    "vision openEyes \<and> \<not> vision shut"
    "\<forall> t. formedTriad t \<longleftrightarrow> power t \<and> vision t"
  shows "(formedTriad openEyes \<and> \<not> formedTriad shut) \<and> \<not> (\<forall> t. power t \<longrightarrow> formedTriad t)"
  using assms by blast

lemma the_love_of_the_interior_word_depends_on_the_knowledge_from_which_the_word_is_formed_in_present_thought:
  fixes knowledge word love :: "'act"
    and fromAct depends :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes "fromAct word knowledge"
    "fromAct love word"
    "\<forall> x y. fromAct x y \<longrightarrow> depends x y"
    "\<forall> x y z. depends x y \<longrightarrow> depends y z \<longrightarrow> depends x z"
  shows "(depends word knowledge \<and> depends love word) \<and> depends love knowledge"
  using the_order_from_knowledge_to_word_and_love_is_manifest_in_act[where knowledge=knowledge and word=word and love=love and proceedsFrom=fromAct and dependentOn=depends, OF assms] assms(1,2,3) by blast

lemma a_mind_as_the_ground_of_the_human_mode_of_being_can_support_the_same_knowledge_and_love_in_both_augustinian_lists:
  fixes person animal :: "'being"
    and living mental knows loves :: "'being \<Rightarrow> bool"
  assumes "living person \<and> mental person"
    "knows person \<and> loves person"
    "living animal \<and> \<not> mental animal"
  shows "(\<exists> x. living x \<and> mental x \<and> knows x \<and> loves x) \<and> \<not> (\<forall> x. living x \<longrightarrow> mental x)"
  using assms by blast

lemma knowing_that_one_remembers_and_wills_is_compatible_with_still_seeking_to_distinguish_the_mind_from_every_thing_it_is_not:
  fixes acts essence :: "'description"
    and known sought :: "'description \<Rightarrow> bool"
  assumes "known acts"
    "sought essence \<and> \<not> known essence"
  shows "(known acts \<and> sought essence \<and> acts \<noteq> essence) \<and> \<not> (\<forall> x. known acts \<longrightarrow> sought x \<longrightarrow> known x)"
  using assms by blast

lemma keeping_knowledge_without_forming_a_word_and_actually_loving_the_word_are_different_uses_of_the_three_names:
  fixes resting considering :: "'state"
    and subject :: "'content"
    and retained thinks word joins :: "'state \<Rightarrow> 'content \<Rightarrow> bool"
  assumes "retained resting subject \<and> retained considering subject"
    "\<not> thinks resting subject"
    "thinks considering subject"
    "\<forall> p k. word p k \<longleftrightarrow> retained p k \<and> thinks p k"
    "\<forall> p k. word p k \<longrightarrow> joins p k"
  shows "(retained resting subject \<and> \<not> word resting subject) \<and> (word considering subject \<and> joins considering subject) \<and> \<not> (\<forall> p. retained p subject \<longrightarrow> word p subject)"
  using forming_the_current_mental_word_and_loving_it_require_more_than_the_habitual_availability_of_its_source[where resting=resting and considering=considering and content=subject and retained=retained and thinks=thinks and word=word and joins=joins, OF assms] by blast

lemma self_awareness_whenever_one_is_thinking_does_not_imply_continual_actual_self_awareness_in_a_sleeping_subject:
  fixes sleep wake :: "'time"
    and thinks selfAware retained :: "'time \<Rightarrow> bool"
  assumes "\<forall> t. retained t"
    "thinks wake"
    "\<forall> t. thinks t \<longrightarrow> selfAware t"
    "\<not> thinks sleep"
    "\<forall> t. selfAware t \<longrightarrow> thinks t"
  shows "(selfAware wake \<and> retained sleep \<and> \<not> selfAware sleep) \<and> \<not> (\<forall> t. retained t \<longrightarrow> selfAware t)"
  using assms by blast

end
