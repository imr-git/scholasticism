theory The_Food_Desired_And_The_Reason_For_Desiring_It
  imports Moral_Desire Aquinas_RationalChoice
begin

lemma a_naturally_needed_food_can_be_desired_through_a_distinct_perceptual_act:
  assumes "required food" "target natural = food" "target sensory = food"
    "\<not> dependsOnPerception natural" "dependsOnPerception sensory"
  shows "natural \<noteq> sensory \<and> target natural = target sensory \<and> required (target sensory)"
  using assms by auto

lemma a_common_need_can_be_shared_while_a_deliberated_preference_is_personal:
  assumes common: "\<And>p. required p food" and appeal: "envisages one extra"
    and addition: "\<not> required one extra" and moved: "\<forall>p g. envisages p g \<longrightarrow> desires p g"
    and indifferent: "\<not> desires other extra"
  shows "(\<exists>g. desires one g \<and> \<not> required one g) \<and> food \<noteq> extra \<and> one \<noteq> other \<and> required other food"
proof (rule conjI)
  show "\<exists>g. desires one g \<and> \<not> required one g"
    by (rule appetite_can_exceed_natural_requirements[where envisages=envisages and desired=desires
      and required=required and p=one and g=extra, OF appeal addition moved])
  show "food \<noteq> extra \<and> one \<noteq> other \<and> required other food"
    using common appeal addition moved indifferent by auto
qed

lemma the_object_alone_does_not_determine_whether_an_appraisal_was_deliberative:
  assumes "target hunger = target preference" "\<not> deliberates hunger" "deliberates preference"
  shows "hunger \<noteq> preference \<and> \<not> (\<exists>rule. \<forall>a. deliberates a \<longleftrightarrow> rule (target a))"
proof (rule conjI)
  show "hunger \<noteq> preference" using assms by auto
  show "\<not> (\<exists>rule. \<forall>a. deliberates a \<longleftrightarrow> rule (target a))"
  proof
    assume "\<exists>rule. \<forall>a. deliberates a \<longleftrightarrow> rule (target a)"
    then obtain r where cls: "\<And>a. deliberates a \<longleftrightarrow> r (target a)" by blast
    have "r (target preference)" using cls[of preference] assms(3) by blast
    then have "r (target hunger)" using assms(1) by simp
    with cls[of hunger] assms(2) show False by blast
  qed
qed

lemma deliberation_can_move_a_sensitive_urge_without_transferring_the_urge_to_the_will:
  assumes principle: "accepted judgment" and caseOf: "applied judgment image"
    and particular: "\<And>u i. accepted u \<Longrightarrow> applied u i \<Longrightarrow> presented i"
    and moves: "stirs image urge" and affection: "\<And>i a. presented i \<Longrightarrow> stirs i a \<Longrightarrow> felt a"
    and refusal: "\<not> consented urge" and voluntary: "\<forall>a. enacted a \<longrightarrow> consented a"
  shows "presented image \<and> felt urge \<and> \<not> enacted urge"
proof
  show rep: "presented image" using principle caseOf particular by blast
  have impulse: "felt urge" using rep moves affection by blast
  show "felt urge \<and> \<not> enacted urge"
    by (rule sensitive_urge_alone_does_not_command_human_action[where urge=urge and felt=felt
      and enacted=enacted and consented=consented, OF impulse refusal voluntary])
qed

lemma comparing_two_particular_goods_can_direct_appetite_to_one_that_is_currently_absent:
  assumes actual: "compares p absent nearby" and favors: "\<And>x a b. compares x a b \<Longrightarrow> pursues x a"
    and distant: "\<not> present p absent" and guide: "\<forall>x g. pursues x g \<longrightarrow> represented x g"
    and absentImage: "\<forall>x g. represented x g \<longrightarrow> \<not> present x g \<longrightarrow> retains x g"
    and close: "present p nearby"
  shows "pursues p absent \<and> retains p absent \<and> absent \<noteq> nearby"
proof -
  have search: "pursues p absent" using actual favors by blast
  have memory: "retains p absent"
    by (rule pursuing_an_absent_object_requires_more_than_current_sensation[where animal=p and food=absent
      and pursues=pursues and present=present and represented=represented and retains=retains,
      OF search distant guide absentImage])
  from search memory distant close show ?thesis by blast
qed

end
