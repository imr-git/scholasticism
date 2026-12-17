theory What_The_Sheep_Perceives
  imports Moral_Hatred
begin

lemma aversion_at_each_encounter_with_a_wolf_needs_no_sensory_apprehension_of_the_abstract_kind:
  fixes threat avoids :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes perception: "\<And>w. meets w \<Longrightarrow> senses (Inl w)"
    and estimation: "\<And>w. wolf w \<Longrightarrow> meets w \<Longrightarrow> threat sheep w"
    and response: "\<forall>x w. threat x w \<longrightarrow> avoids x w"
    and organic: "\<And>k. \<not> senses (Inr k)"
  shows "(\<forall>w. wolf w \<longrightarrow> meets w \<longrightarrow> senses (Inl w) \<and> avoids sheep w) \<and> \<not> senses (Inr wolfKind)"
proof -
  have encounters: "\<forall>w. (wolf w \<and> meets w) \<longrightarrow> threat sheep w" using estimation by blast
  have range: "\<forall>w. (wolf w \<and> meets w) \<longrightarrow> avoids sheep w"
    by (rule aversion_to_a_kind_without_concept_of_universality[where wolf="\<lambda>w. wolf w \<and> meets w"
        and perceivesThreat=threat and sheep=sheep and avoids=avoids, OF encounters response])
  from range perception organic show ?thesis by blast
qed

lemma a_trait_shared_by_two_wolves_can_mark_a_contrast_with_a_sheep:
  assumes "wolf one" "wolf two" "one \<noteq> two" "\<not> wolf sheep" "\<And>a. wolf a \<Longrightarrow> repugnant a"
  shows "(\<exists>a b. a \<noteq> b \<and> repugnant a \<and> repugnant b \<and> wolf a \<and> wolf b) \<and> \<not> (\<forall>a. wolf a)"
  using assms by blast

lemma anger_at_the_agent_of_a_deed_need_not_extend_to_another_member_of_the_same_kind:
  assumes "angryFor (doer deed) deed" "\<And>x e. angryFor x e \<Longrightarrow> doer e = x"
    "member (doer deed) \<and> member other" "doer deed \<noteq> other"
  shows "(\<exists>x. member x \<and> angryFor x deed) \<and> (\<exists>y. member y \<and> \<not> angryFor y deed)"
  using assms by blast

lemma the_two_possible_intellectual_objects_do_not_have_the_same_sensory_range:
  assumes "sensible (Inl individual)" "\<And>k. \<not> sensible (Inr k)"
    "\<And>x. sensible x \<Longrightarrow> intelligible x" "intelligible (Inr kind)"
  shows "intelligible (Inl individual) \<and> intelligible (Inr kind) \<and> \<not> (\<forall>x. intelligible x \<longrightarrow> sensible x)"
  using assms by blast

end
