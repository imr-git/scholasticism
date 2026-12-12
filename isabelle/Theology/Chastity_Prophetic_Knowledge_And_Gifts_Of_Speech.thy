theory Chastity_Prophetic_Knowledge_And_Gifts_Of_Speech
  imports Honor_Transmitted_Virtue_Names_And_The_Scope_Of_Temperance Continence_Obedience_The_Vow_And_The_Whole_Offering_Disputed Clemency_And_Meekness Nature_Of_Prophecy
begin

lemma the_inclusion_of_virginity_under_chastity_leaves_room_for_abrahams_conjugal_chastity:
  fixes conjugal ready abstains chaste virgin :: "'p \<Rightarrow> bool"
    and abraham :: "'p"
  assumes "conjugal abraham"
    "ready abraham"
    "\<not> abstains abraham"
    "\<forall> p. conjugal p \<longrightarrow> chaste p"
    "\<forall> p. virgin p \<longrightarrow> chaste p"
    "\<forall> p. virgin p \<longrightarrow> abstains p"
  shows "(\<forall> p. virgin p \<longrightarrow> chaste p) \<and> (chaste abraham \<and> ready abraham) \<and> \<not> (\<forall> p. chaste p \<longrightarrow> virgin p)"
  proof -
  have prior: "conjugal abraham \<and> ready abraham \<and> \<not> (\<forall>p. ready p \<longrightarrow> abstains p)"
    by (rule abrahams_conjugal_chastity_in_act_is_compatible_with_his_readiness_for_continence[where marriedChastity=conjugal and abraham=abraham and ready=ready and abstains=abstains, OF assms(1-3)])
  have ch: "chaste abraham" using prior assms(4) by blast
  have rd: "ready abraham" using prior by blast
  from ch rd assms(3,5,6) show ?thesis by blast
qed

lemma different_vices_correspond_to_meekness_and_clemency_even_when_the_virtues_contribute_to_one_outcome:
  fixes object :: "'v \<Rightarrow> 'o"
    and contributes :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and meek clement :: "'v"
    and result :: "'e"
    and opposedVirtue :: "'f \<Rightarrow> 'v"
    and angry cruel :: "'f"
  assumes "object meek \<noteq> object clement"
    "contributes meek result \<and> contributes clement result"
    "opposedVirtue angry = meek"
    "opposedVirtue cruel = clement"
  shows "(\<exists> e. contributes meek e \<and> contributes clement e) \<and> angry \<noteq> cruel"
  proof -
  obtain e where shared: "contributes meek e \<and> contributes clement e" and diff: "meek \<noteq> clement"
    using meekness_and_clemency_can_contribute_to_a_common_outcome_by_different_routes[where proximateObject=object and contributesTo=contributes and meekness=meek and clemency=clement and outcome=result, OF assms(1,2)] by blast
  from shared diff assms(3,4) show ?thesis by auto
qed

lemma the_prophetic_reach_of_discernment_and_guidance_exceeds_the_foretelling_of_future_events:
  fixes present accessible revealed future discernment guidance :: "'p \<Rightarrow> bool"
    and influence counsel :: "'p"
  assumes "present influence"
    "\<forall> p. present p \<longrightarrow> \<not> future p"
    "discernment influence"
    "guidance counsel"
    "\<forall> p. discernment p \<or> guidance p \<longrightarrow> accessible p"
    "\<forall> p. accessible p \<longrightarrow> revealed p"
  shows "(revealed influence \<and> revealed counsel) \<and> \<not> (\<forall> p. revealed p \<longrightarrow> future p)"
  proof -
  have seen: "accessible influence" using assms(3,5) by blast
  have guide: "accessible counsel" using assms(4,5) by blast
  have beyond: "\<not> (\<forall>p. revealed p \<longrightarrow> future p)"
    by (rule a_hidden_present_truth_can_fall_under_prophetic_disclosure[where present=present and accessibleToDivineLight=accessible and canBeRevealed=revealed and future=future and hidden=influence, OF assms(1,2) seen assms(6)])
  from beyond seen guide assms(6) show ?thesis by blast
qed

lemma a_gift_of_communicating_wisdom_can_belong_to_speech_without_amounting_to_the_gift_of_tongues:
  fixes tongues instruction speaking :: "'g \<Rightarrow> bool"
    and translation teaching :: "'g"
  assumes "tongues translation"
    "instruction teaching \<and> \<not> tongues teaching"
    "\<forall> g. speaking g \<longleftrightarrow> tongues g \<or> instruction g"
  shows "speaking translation \<and> speaking teaching \<and> \<not> (\<forall> g. speaking g \<longrightarrow> tongues g)"
  using assms by blast

lemma pauls_word_of_science_and_word_of_wisdom_belong_to_teaching_speech_with_no_universal_inference_to_tongues:
  fixes tongues instruction speaking :: "'g \<Rightarrow> bool"
    and language wisdom knowledge :: "'g"
  assumes "tongues language"
    "instruction wisdom \<and> \<not> tongues wisdom"
    "instruction knowledge"
    "\<forall> g. speaking g \<longleftrightarrow> tongues g \<or> instruction g"
  shows "(speaking wisdom \<and> speaking knowledge) \<and> \<not> (\<forall> g. speaking g \<longrightarrow> tongues g)"
  proof -
  have prior: "speaking language \<and> speaking wisdom \<and> \<not> (\<forall>g. speaking g \<longrightarrow> tongues g)"
    by (rule a_gift_of_communicating_wisdom_can_belong_to_speech_without_amounting_to_the_gift_of_tongues[where tongues=tongues and instruction=instruction and speaking=speaking and translation=language and teaching=wisdom, OF assms(1,2,4)])
  from prior assms(3,4) show ?thesis by blast
qed

end
