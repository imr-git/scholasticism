theory The_Three_Commands_Of_Sirach_And_The_Measure_Of_Nature
  imports Moral_Theological_Virtues
begin

datatype sirach_act = BelieveSirach | HopeSirach | LoveSirach
definition in_latin_verses :: "sirach_act \<Rightarrow> bool" where "in_latin_verses a = True"
fun in_modern_verses :: "sirach_act \<Rightarrow> bool" where
  "in_modern_verses BelieveSirach = True" | "in_modern_verses HopeSirach = True"
| "in_modern_verses LoveSirach = False"

lemma the_latin_sequence_of_three_precepts_supports_a_virtue_for_each_of_the_three_acts:
  fixes expresses :: "sirach_act \<Rightarrow> 'h \<Rightarrow> bool" and towardGod :: "'h \<Rightarrow> bool"
  assumes precepts: "\<forall>a. in_latin_verses a \<longrightarrow> (\<exists>h. expresses a h \<and> towardGod h)"
  shows "(\<forall>a. \<exists>h. expresses a h \<and> towardGod h) \<and>
    (in_modern_verses BelieveSirach \<and> in_modern_verses HopeSirach \<and> \<not> in_modern_verses LoveSirach)"
  using precepts by (simp add: in_latin_verses_def)

lemma divine_aid_at_the_connatural_end_is_compatible_with_a_superadded_principle_for_the_higher_end:
  fixes natural assisted :: "'p \<Rightarrow> bool" and directs :: "'p \<Rightarrow> 'e \<Rightarrow> bool" and within :: "'e \<Rightarrow> bool"
  assumes fitting: "within lower" and beyond: "\<not> within higher"
    and ordinary: "natural p \<and> assisted p \<and> directs p lower"
    and measure: "\<forall>x e. natural x \<longrightarrow> directs x e \<longrightarrow> within e" and given: "\<exists>x. directs x higher"
  shows "lower \<noteq> higher \<and> (assisted p \<and> directs p lower) \<and> (\<exists>x. directs x higher \<and> \<not> natural x)"
proof -
  have gift: "\<exists>x. directs x higher \<and> \<not> natural x"
    by (rule supernatural_end_requires_a_superadded_principle[OF beyond measure given])
  show ?thesis using fitting beyond ordinary gift by blast
qed

lemma a_received_perfection_can_be_proportionate_by_participation_and_exceed_essential_nature:
  fixes essential participates fitted :: "'s \<Rightarrow> bool"
  assumes "participates recipient" "\<not> essential recipient" "\<forall>x. participates x \<longrightarrow> fitted x"
  shows "(participates recipient \<and> fitted recipient \<and> \<not> essential recipient) \<and> \<not> (\<forall>x. fitted x \<longrightarrow> essential x)"
  using assms by blast

lemma the_received_habit_can_resemble_its_exemplar_while_belonging_to_a_different_subject:
  fixes subject giver target :: "'h \<Rightarrow> 's" and imitates :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "human \<noteq> god" "subject h = human" "subject model = god" "giver h = god" "target h = god" "imitates h model"
  shows "(h \<noteq> model \<and> imitates h model) \<and> (giver h = target h \<and> subject h \<noteq> giver h)"
  using assms by auto

lemma direction_to_one_and_the_same_god_can_be_natural_under_one_aspect_and_insufficient_under_another:
  fixes suffices :: "'f \<Rightarrow> 'g \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "suffices reason god origin" "suffices will god origin"
    "\<not> suffices reason god beatitude" "\<not> suffices will god beatitude"
  shows "(origin \<noteq> beatitude \<and> suffices reason god origin \<and> suffices will god origin) \<and>
    \<not> (\<forall>f m. suffices f god origin \<longrightarrow> suffices f god m)"
  using assms by blast

lemma a_common_divine_object_alone_does_not_establish_infusion_and_revelation:
  fixes divineObject infused revealed :: "'h \<Rightarrow> bool"
  assumes "divineObject gift \<and> infused gift \<and> revealed gift" "divineObject study \<and> \<not> infused study"
  shows "gift \<noteq> study \<and> (\<exists>h. divineObject h \<and> infused h \<and> revealed h) \<and> \<not> (\<forall>h. divineObject h \<longrightarrow> infused h \<and> revealed h)"
  using assms by blast

end
