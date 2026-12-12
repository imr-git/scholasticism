theory Aquinas_SupplementTwoTimesAndModesOfAwareness
  imports Aquinas_SupplementFinalityAndIntellectualRetention
begin

lemma actual_hatred_requires_some_cognitive_presence_of_its_object:
  fixes person :: "'person"
    and god :: "'kind"
    and hates considers :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "hates person god"
    "\<forall> p k. hates p k \<longrightarrow> considers p k"
  shows "considers person god"
  using assms by auto

lemma remorse_about_an_act_as_contrary_to_a_command_gives_thought_a_reference_to_its_lawgiver:
  fixes remorse recognizesCommand thinksOfGiver :: "bool"
  assumes "remorse"
    "remorse \<longrightarrow> recognizesCommand"
    "recognizesCommand \<longrightarrow> thinksOfGiver"
  shows "thinksOfGiver"
  using assms by auto

lemma a_defective_cognitive_state_excludes_every_thought_of_god_only_if_all_such_thought_is_consummate:
  fixes person :: "'person"
    and thinksOfGod perfectAct :: "'person \<Rightarrow> bool"
  assumes "\<not> perfectAct person"
    "\<forall> p. thinksOfGod p \<longrightarrow> perfectAct p"
  shows "\<not> thinksOfGod person"
  using assms by auto

lemma thinking_about_a_divine_effect_can_be_present_where_the_delight_of_direct_contemplation_is_absent:
  fixes person :: "'person"
    and considersEffect thinksOfGod delights direct :: "'person \<Rightarrow> bool"
  assumes "considersEffect person \<and> \<not> delights person"
    "\<forall> p. considersEffect p \<longrightarrow> thinksOfGod p"
    "\<forall> p. direct p \<longrightarrow> delights p"
  shows "thinksOfGod person \<and> \<not> direct person"
  using assms by auto

lemma the_punitive_and_prohibitive_descriptions_satisfy_the_intentional_requirement_without_vision_of_essence:
  fixes person :: "'person"
    and attends thinks sees :: "'person \<Rightarrow> bool"
  assumes "attends person"
    "\<forall> p. attends p \<longrightarrow> thinks p"
    "\<not> sees person"
  shows "thinks person \<and> \<not> sees person"
  using thinking_about_divine_punishment_does_not_require_seeing_divine_essence[where subject=person and attendsToPunishment=attends and thinksOfGod=thinks and seesEssence=sees, OF assms] .

lemma the_second_reply_recovers_the_lawgivers_reference_from_the_norm_opposed_by_the_deed:
  fixes remorse thinksOfCommand directVision :: "bool"
  assumes "remorse \<and> \<not> directVision"
    "remorse \<longrightarrow> thinksOfCommand"
  shows "thinksOfCommand \<and> \<not> directVision"
  using assms by auto

lemma an_inference_from_ignorance_of_earthly_events_to_ignorance_of_glory_needs_epistemic_access_to_decrease_with_distance:
  fixes earthlyKnowledge gloryKnowledge :: "bool"
  assumes "\<not> earthlyKnowledge"
    "gloryKnowledge \<longrightarrow> earthlyKnowledge"
  shows "\<not> gloryKnowledge"
  using assms by auto

lemma pauls_exceptional_experience_excludes_equal_participation_only_if_every_sight_of_glory_is_a_gift_of_the_same_kind:
  fixes person :: "'person"
    and aware paulineGift :: "'person \<Rightarrow> bool"
  assumes "\<not> paulineGift person"
    "\<forall> p. aware p \<longrightarrow> paulineGift p"
  shows "\<not> aware person"
  using assms by auto

lemma the_rich_mans_sight_of_lazarus_supplies_one_instance_before_the_general_judgment:
  fixes intermediate :: "'kind"
    and seesBlessed :: "'kind \<Rightarrow> bool"
  assumes "seesBlessed intermediate"
  shows "\<not> (\<forall> t. \<not> seesBlessed t)"
  using assms by auto

lemma the_change_from_sight_to_memory_preserves_former_knowledge_and_allows_later_visibility_to_be_asymmetric:
  fixes blessed reproved :: "'person"
    and before after :: "'kind"
    and sees :: "'kind \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and remembers :: "'person \<Rightarrow> bool"
  assumes "sees before blessed reproved \<and> sees before reproved blessed"
    "sees after blessed reproved \<and> \<not> sees after reproved blessed"
    "remembers reproved"
  shows "(before \<noteq> after \<and> \<not> (\<forall> p q. sees after p q \<longrightarrow> sees after q p)) \<and> remembers reproved"
  using the_later_visibility_relation_can_be_asymmetric_although_it_was_reciprocal_before_judgment[where blessed=blessed and reproved=reproved and before=before and after=after and sees=sees, OF assms(1,2)] assms(3) by blast

lemma disclosure_selected_by_its_affective_relevance_need_not_track_distance_from_the_observer:
  fixes earthly familiar :: "'kind"
    and onEarth relevant shown :: "'kind \<Rightarrow> bool"
  assumes "onEarth earthly \<and> onEarth familiar"
    "relevant earthly \<and> \<not> relevant familiar"
    "\<forall> k. shown k \<longleftrightarrow> relevant k"
  shows "(\<exists> k. onEarth k \<and> shown k) \<and> (\<exists> k. onEarth k \<and> \<not> shown k)"
  using assms by auto

lemma recognizing_anothers_attainment_differs_from_experiencing_it_and_hoping_for_its_completion:
  fixes observer paul :: "'person"
    and recognizes experiences hopes :: "'person \<Rightarrow> bool"
  assumes "recognizes observer \<and> \<not> experiences observer"
    "experiences paul \<and> hopes paul"
  shows "\<not> (\<forall> p. recognizes p \<longrightarrow> experiences p) \<and> (experiences paul \<and> hopes paul)"
  using assms by auto

end
