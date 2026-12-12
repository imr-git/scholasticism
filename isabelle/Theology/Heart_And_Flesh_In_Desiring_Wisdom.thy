theory Heart_And_Flesh_In_Desiring_Wisdom
  imports Moral_Delight Three_Ways_Of_Loving_A_Good
begin

lemma bodily_service_to_wisdom_can_follow_an_intellectual_appetite_without_sensing_wisdom:
  assumes cherished: "higher wisdom" and beyond: "\<not> sensed wisdom"
    and restriction: "\<forall>g. sensory g \<longrightarrow> sensed g" and strength: "intense wisdom"
    and overflows: "\<And>g. higher g \<Longrightarrow> intense g \<Longrightarrow> \<exists>a. embodied a \<and> serves a g"
  shows "higher wisdom \<and> \<not> sensory wisdom \<and> (\<exists>service. embodied service \<and> serves service wisdom)"
proof -
  have prior: "(higher wisdom \<and> \<not> sensory wisdom) \<and>
      (passion_object Love = SimpleGood \<and> faculty_of Love = Concupiscible) \<and>
      \<not> (\<forall>g. higher g \<longrightarrow> sensory g)"
    by (rule loving_wisdom_intellectually_leaves_sensory_loves_faculty_determinate[where wisdom=wisdom
      and intellectuallyLoved=higher and sensiblyLoved=sensory and sensed=sensed, OF cherished beyond restriction])
  from prior overflows strength show ?thesis by blast
qed

lemma the_classification_by_sensible_pleasure_leaves_an_intellectual_delight_outside_its_range:
  assumes h: "strict a" and scope: "\<forall>x. strict x \<longrightarrow> (\<exists>g. seeks x g \<and> sensible g)"
    and power: "\<forall>x g. seeks x g \<longrightarrow> sensible g \<longrightarrow> sensitive x"
    and joy: "pleasure b" and intellectual: "\<not> sensitive b"
  shows "sensitive a \<and> (pleasure b \<and> \<not> strict b) \<and> a \<noteq> b"
proof -
  have range: "\<And>x. strict x \<Longrightarrow> sensitive x"
    by (rule concupiscence_is_sensitive_appetite[where concupiscence=strict and sensitive=sensitive
      and seeks=seeks and sensible=sensible, OF scope power])
  from range h joy intellectual show ?thesis by blast
qed

lemma a_desire_for_the_commandments_does_not_put_every_desire_in_the_sensitive_appetite:
  shows "\<exists>(desires :: bool \<Rightarrow> bool) (strictlyCraves :: bool \<Rightarrow> bool).
    (\<forall>a. strictlyCraves a \<longrightarrow> desires a) \<and> (\<exists>a. strictlyCraves a) \<and> desires True \<and>
    \<not> strictlyCraves True \<and> \<not> (\<forall>a. desires a \<longrightarrow> strictlyCraves a)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>a. \<not> a"]) auto

lemma the_natural_inclination_of_each_power_to_its_good_does_not_make_each_one_concupiscible:
  assumes "\<And>f. inclines f (proper f)" "\<not> appetitive vegetative"
    "\<And>f g. seeksKnown f g \<Longrightarrow> appetitive f" "\<And>f. concupiscible f \<Longrightarrow> \<exists>g. seeksKnown f g"
  shows "inclines vegetative (proper vegetative) \<and> (\<not> (\<exists>g. seeksKnown vegetative g)) \<and>
    \<not> (\<forall>f. concupiscible f)"
  using assms by blast

lemma a_bodily_expression_of_intellectual_delight_is_distinct_from_the_delight_it_expresses:
  assumes intellectual: "known act \<and> repose act" and rationalJoy: "\<forall>x. known x \<longrightarrow> repose x \<longrightarrow> joy x"
    and withoutOrgan: "\<not> organ act" and sensory: "\<forall>x. bodily x \<longrightarrow> organ x"
    and expression: "expresses sign act" and embodied: "organ sign"
  shows "joy act \<and> \<not> bodily act \<and> expresses sign act \<and> sign \<noteq> act"
proof -
  have "joy act \<and> \<not> bodily act" by (rule joy_in_intellectual_appetite[where a=act
    and rationallyKnown=known and willAtRest=repose and joy=joy and bodilyPleasure=bodily and requiresOrgan=organ,
    OF intellectual rationalJoy withoutOrgan sensory])
  with withoutOrgan expression embodied show ?thesis by blast
qed

end
