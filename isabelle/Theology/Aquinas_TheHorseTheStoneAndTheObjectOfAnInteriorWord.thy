theory Aquinas_TheHorseTheStoneAndTheObjectOfAnInteriorWord
  imports Aquinas_BeingAwakeBeingAsleepAndFormingAnInteriorWord
begin

lemma the_same_formal_order_of_thought_and_love_can_apply_to_thoughts_with_different_objects:
  fixes first second :: "'act"
    and stone god :: "'object"
    and intended :: "'act \<Rightarrow> 'object"
    and hasWordAndLove :: "'act \<Rightarrow> bool"
  assumes "hasWordAndLove first \<and> hasWordAndLove second"
    "intended first = stone \<and> intended second = god"
    "stone \<noteq> god"
  shows "(hasWordAndLove first \<and> hasWordAndLove second) \<and> intended first \<noteq> intended second \<and> \<not> (\<forall> x y. hasWordAndLove x \<longrightarrow> hasWordAndLove y \<longrightarrow> intended x = intended y)"
  using assms by metis

lemma an_inquiry_into_one_undivided_mind_does_not_distribute_the_proper_image_over_each_of_its_offices:
  fixes temporal eternal :: "'office"
    and mind :: "'mind"
    and bearer :: "'office \<Rightarrow> 'mind"
    and looksToEternal :: "'office \<Rightarrow> bool"
  assumes "bearer temporal = mind \<and> bearer eternal = mind"
    "\<not> looksToEternal temporal \<and> looksToEternal eternal"
  shows "(bearer temporal = bearer eternal \<and> temporal \<noteq> eternal) \<and> \<not> (\<forall> x y. bearer x = bearer y \<longrightarrow> (looksToEternal x \<longleftrightarrow> looksToEternal y))"
  using assms by metis

lemma the_need_of_grace_for_a_meritorious_act_does_not_remove_the_underlying_natural_capacity:
  fixes subject :: "'person"
    and capacity grace merits :: "'person \<Rightarrow> bool"
  assumes "capacity subject"
    "\<not> grace subject"
    "\<forall> x. merits x \<longrightarrow> grace x"
  shows "(capacity subject \<and> \<not> merits subject) \<and> \<not> (\<forall> x. capacity x \<longrightarrow> merits x)"
  using assms by blast

lemma a_temporal_thing_can_be_known_in_glory_without_itself_becoming_the_divine_object_in_which_it_is_seen:
  fixes event god :: "'object"
    and seenIn :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
    and temporal :: "'object \<Rightarrow> bool"
  assumes "seenIn event god"
    "temporal event"
    "\<not> temporal god"
  shows "(seenIn event god \<and> event \<noteq> god) \<and> \<not> (\<forall> x y. seenIn x y \<longrightarrow> (temporal x \<longleftrightarrow> temporal y))"
  using assms by blast

lemma remembering_understanding_and_loving_oneself_do_not_identify_the_object_toward_which_the_created_mind_can_further_turn:
  fixes person :: "'person"
    and selfObject god :: "'object"
    and attends capable :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "attends person selfObject"
    "\<not> attends person god"
    "capable person god"
  shows "(attends person selfObject \<and> capable person god \<and> \<not> attends person god) \<and> selfObject \<noteq> god \<and> \<not> (\<forall> p. attends p selfObject \<longrightarrow> attends p god)"
  using assms by blast

lemma a_word_conceived_of_a_stone_and_one_conceived_of_a_horse_have_different_specific_objects_despite_a_common_process_of_formation:
  fixes stoneWord horseWord :: "'word"
    and stone horse :: "'object"
    and about :: "'word \<Rightarrow> 'object"
    and formed :: "'word \<Rightarrow> bool"
  assumes "about stoneWord = stone \<and> about horseWord = horse"
    "stone \<noteq> horse"
    "formed stoneWord \<and> formed horseWord"
  shows "stoneWord \<noteq> horseWord \<and> (about stoneWord \<noteq> about horseWord) \<and> \<not> (\<forall> x y. formed x \<longrightarrow> formed y \<longrightarrow> about x = about y)"
  using assms by metis

lemma a_mind_attending_to_itself_as_an_image_can_reach_its_exemplar_indirectly_without_identifying_itself_with_god:
  fixes mind god :: "'being"
    and imageOf beholds indirect :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "beholds mind mind"
    "imageOf mind god"
    "\<forall> x y z. beholds x y \<longrightarrow> imageOf y z \<longrightarrow> indirect x z"
    "mind \<noteq> god"
  shows "(beholds mind mind \<and> indirect mind god) \<and> \<not> (\<forall> x y. indirect x y \<longrightarrow> x = y)"
  using self_knowledge_can_reach_the_exemplar_indirectly[where mind=mind and god=god and imageOf=imageOf and beholds=beholds and reachesIndirectly=indirect, OF assms(1,2,3)] assms(1,4) by blast

lemma what_proceeds_and_from_what_it_proceeds_are_both_required_to_compare_a_human_word_with_divine_self_knowledge:
  fixes thought :: "'word"
    and horse god :: "'object"
    and object :: "'word \<Rightarrow> 'object"
    and fromKnowledge suitable :: "'word \<Rightarrow> bool"
  assumes "fromKnowledge thought"
    "object thought = horse"
    "horse \<noteq> god"
    "\<forall> w. suitable w \<longrightarrow> object w = god"
  shows "(fromKnowledge thought \<and> \<not> suitable thought) \<and> \<not> (\<forall> w. fromKnowledge w \<longrightarrow> suitable w)"
  using assms by metis

lemma the_future_memory_of_having_believed_is_a_different_triad_from_contemplating_the_faith_one_presently_possesses:
  fixes journey glory :: "'time"
    and faith remembersPast :: "'time \<Rightarrow> bool"
  assumes "faith journey"
    "\<not> faith glory"
    "remembersPast glory"
  shows "(faith journey \<and> remembersPast glory \<and> \<not> faith glory) \<and> journey \<noteq> glory \<and> \<not> (\<forall> t. remembersPast t \<longrightarrow> faith t)"
  using assms by blast

lemma the_retained_capacity_for_god_can_be_present_in_a_mind_that_lacks_actual_use_or_meritorious_love:
  fixes unable unjust just :: "'person"
    and capable exercises meritorious :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. capable x"
    "\<not> exercises unable \<and> \<not> meritorious unjust \<and> meritorious just"
  shows "(capable unable \<and> \<not> exercises unable) \<and> (capable unjust \<and> \<not> meritorious unjust) \<and> (capable just \<and> meritorious just) \<and> unjust \<noteq> just"
  using assms by blast

lemma a_changeable_thing_can_be_seen_through_its_unchanging_reason_in_the_word_without_becoming_unchangeable_in_itself:
  fixes event reason :: "'object"
    and immutable :: "'object \<Rightarrow> bool"
    and seenThrough :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "\<not> immutable event"
    "immutable reason"
    "seenThrough event reason"
  shows "(seenThrough event reason \<and> immutable reason \<and> \<not> immutable event) \<and> event \<noteq> reason \<and> \<not> (\<forall> x y. seenThrough x y \<longrightarrow> immutable y \<longrightarrow> immutable x)"
  using assms by blast

end
