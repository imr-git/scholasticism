theory Modes_Of_Prophetic_Knowledge
  imports Sources_Of_Prophecy
begin

lemma a_representation_of_divine_knowledge_is_distinct_from_vision_of_the_divine_essence:
  fixes receivesLikeness knowsThroughImage seesEssence :: "'p \<Rightarrow> bool"
    and prophet :: "'p"
  assumes "receivesLikeness prophet"
    "\<forall> p. receivesLikeness p \<longrightarrow> knowsThroughImage p"
    "\<not> seesEssence prophet"
  shows "\<exists> p. knowsThroughImage p \<and> \<not> seesEssence p"
  using assms by blast

lemma prophetic_judgment_can_interpret_an_image_received_by_another_person:
  fixes saw interprets :: "'p \<Rightarrow> 'i \<Rightarrow> bool"
    and receivedFreshImage :: "'p \<Rightarrow> bool"
    and dreamer interpreter :: "'p"
    and dream :: "'i"
  assumes "saw dreamer dream"
    "interprets interpreter dream"
    "\<not> receivedFreshImage interpreter"
  shows "saw dreamer dream \<and> \<not> (\<forall> p. interprets p dream \<longrightarrow> receivedFreshImage p)"
  using assms by blast

lemma revelation_through_a_visible_sign_is_compatible_with_using_the_senses:
  fixes externalSign sensed revelation :: "'e \<Rightarrow> bool"
    and vision :: "'e"
  assumes "externalSign vision"
    "revelation vision"
    "\<forall> e. externalSign e \<longrightarrow> sensed e"
  shows "\<not> (\<forall> e. revelation e \<longrightarrow> \<not> sensed e)"
  using assms by blast

lemma uttering_a_significant_sentence_can_exceed_the_speakers_understanding:
  fixes utters grasps :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and intendedMeaning :: "'s \<Rightarrow> bool"
    and speaker :: "'p"
    and saying :: "'s"
  assumes "utters speaker saying"
    "intendedMeaning saying"
    "\<not> grasps speaker saying"
  shows "\<not> (\<forall> s. utters speaker s \<longrightarrow> intendedMeaning s \<longrightarrow> grasps speaker s)"
  using assms by blast

end
