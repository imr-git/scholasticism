theory What_The_Augustinian_Definition_Includes
  imports Moral_Virtue The_Temperate_Person_The_Insensible_And_The_Hero Lombard_Grace_Virtue_And_Exercise_Arguments
begin

lemma calling_the_form_good_can_be_grounded_in_a_bearer_made_good_by_it:
  fixes v :: "'f" and p :: "'p" and inheres makesGood :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
  assumes present: "inheres v p" and effect: "makesGood v p"
  shows "(\<exists>x. inheres v x \<and> makesGood v x) \<and>
    (\<exists>furtherForm::'f \<Rightarrow> 'f \<Rightarrow> bool. (\<forall>f. \<not> furtherForm f v) \<and> makesGood v p)"
proof -
  have witness: "\<exists>furtherForm::'f \<Rightarrow> 'f \<Rightarrow> bool. (\<forall>f. \<not> furtherForm f v) \<and> makesGood v p"
    by (intro exI[of _ "\<lambda>f g. False"]; simp add: effect)
  show ?thesis using witness present effect by blast
qed

lemma the_goodness_that_divides_the_genus_cannot_be_the_goodness_every_real_quality_has:
  fixes habit realGood right :: "'h \<Rightarrow> bool"
  assumes both: "habit v \<and> habit w" and conv: "\<forall>h. habit h = realGood h" and ord: "right v \<and> \<not> right w"
  shows "(\<exists>h. habit h \<and> realGood h \<and> \<not> right h) \<and> \<not> (\<forall>h. realGood h = right h)"
proof -
  have result: "realGood v \<and> realGood w \<and> \<not> (\<forall>h. realGood h = right h)"
    by (rule a_transcendental_good_common_to_all_habits_cannot_replace_goodness_of_operation[where existsAsHabit=habit and goodAsBeing=realGood and fits=right and virtue=v and vice=w, OF both conv ord])
  then show ?thesis using both ord by blast
qed

lemma one_subject_of_two_habits_does_not_make_their_specific_material_objects_one:
  fixes habit :: "'h \<Rightarrow> bool" and bearer :: "'h \<Rightarrow> 's" and object :: "'h \<Rightarrow> 'o"
  assumes same: "bearer j = bearer t" and virtues: "habit j \<and> habit t" and diff: "object j \<noteq> object t"
  shows "(\<exists>s. bearer j = s \<and> bearer t = s) \<and> \<not> (\<exists>matter. \<forall>h. habit h \<longrightarrow> object h = matter) \<and> j \<noteq> t"
  using assms by metis

lemma a_sensitive_subject_can_qualify_under_participation_while_a_merely_sensitive_power_fails:
  fixes rational shares :: "'p \<Rightarrow> bool"
  assumes "\<not> rational appetite" "shares appetite" "\<not> rational sense \<and> \<not> shares sense"
  shows "(rational appetite \<or> shares appetite) \<and> \<not> (rational sense \<or> shares sense) \<and>
    \<not> (\<forall>p. (rational p \<or> shares p) \<longrightarrow> rational p)"
  using assms by blast

lemma common_rectitude_can_extend_beyond_the_external_matter_in_which_justice_is_distinctive:
  fixes right dueToAnother :: "'a \<Rightarrow> bool"
  assumes "right repayment \<and> dueToAnother repayment" "right abstinence \<and> \<not> dueToAnother abstinence"
  shows "(\<exists>a. right a \<and> dueToAnother a) \<and> (\<exists>a. right a \<and> \<not> dueToAnother a) \<and>
    \<not> (\<forall>a. right a \<longrightarrow> dueToAnother a)"
  using assms by blast

lemma right_exercise_and_an_exclusion_of_bad_proper_use_distinguish_three_kinds_of_habit:
  defines "atLeastOne \<equiv> (\<lambda>work::bool \<Rightarrow> bool. \<exists>x. work x = True)"
    and "noneBad \<equiv> (\<lambda>work::bool \<Rightarrow> bool. \<forall>x. work x = True)"
    and "vice \<equiv> (\<lambda>_::bool. False)" and "opinion \<equiv> (\<lambda>x::bool. x)" and "virtue \<equiv> (\<lambda>_::bool. True)"
  shows "\<not> atLeastOne vice \<and> (atLeastOne opinion \<and> \<not> noneBad opinion) \<and>
    (atLeastOne virtue \<and> noneBad virtue)"
  unfolding atLeastOne_def noneBad_def vice_def opinion_def virtue_def by auto

lemma a_proud_act_about_a_virtue_cannot_proceed_from_it_as_its_proper_principle:
  fixes about fromHabit :: "'a \<Rightarrow> 'h \<Rightarrow> bool" and right proud :: "'a \<Rightarrow> bool"
  assumes obj: "about deed v" and pride: "proud deed" and disorder: "\<forall>a. proud a \<longrightarrow> \<not> right a"
    and proper: "\<forall>a. fromHabit a v \<longrightarrow> right a"
  shows "(about deed v \<and> \<not> fromHabit deed v) \<and> \<not> (\<forall>a. about a v \<longrightarrow> fromHabit a v)"
  using assms by blast

lemma adding_the_efficient_cause_clause_restricts_the_definition_to_a_proper_subclass:
  fixes acquired infused good gift :: "'h \<Rightarrow> bool"
  assumes training: "acquired a" and given: "infused i"
    and practice: "\<forall>h. acquired h \<longrightarrow> good h \<and> \<not> gift h" and infusion: "\<forall>h. infused h \<longrightarrow> good h \<and> gift h"
  shows "(\<exists>h. good h \<and> gift h) \<and> (\<exists>h. good h \<and> \<not> gift h) \<and> a \<noteq> i"
proof -
  have pair: "good a \<and> good i \<and> a \<noteq> i"
    by (rule infusion_clause_distinguishes_definition[where acquired=acquired and infused=infused and goodOperative=good and producedByGodWithoutPractice=gift and a=a and i=i, OF training given practice infusion])
  then show ?thesis using training given practice infusion by blast
qed

lemma consent_to_an_infusion_and_the_free_exercise_of_what_was_received_have_distinct_roles:
  fixes graced human merit :: "'a \<Rightarrow> bool"
  assumes gift: "receives \<and> \<not> produces" and accepts: "receives \<longrightarrow> consents"
    and grace: "graced deed" and exercise: "human deed" and reward: "\<forall>a. graced a \<longrightarrow> human a \<longrightarrow> merit a"
  shows "(consents \<and> \<not> produces) \<and> (\<exists>a. merit a \<and> graced a \<and> human a) \<and>
    \<not> (\<forall>a. graced a \<longrightarrow> \<not> human a)"
proof -
  have joined: "(\<exists>a. merit a \<and> graced a \<and> human a) \<and> \<not> (\<forall>a. graced a \<longrightarrow> \<not> human a)"
    by (rule grace_as_principal_source_and_the_wills_cooperation_do_not_compete_for_the_same_role[where believing=deed and graced=graced and human=human and merit=merit, OF grace exercise reward])
  then show ?thesis using gift accepts by blast
qed

lemma an_ordered_internal_work_and_a_disordered_further_intention_can_be_attributed_separately:
  defines "properEnd \<equiv> (\<lambda>s::bool \<times> bool. fst s = True)" and "furtherEnd \<equiv> (\<lambda>s::bool \<times> bool. snd s = True)"
  shows "(properEnd (True,False) \<and> \<not> furtherEnd (True,False)) \<and> \<not> (\<forall>s. properEnd s \<longrightarrow> furtherEnd s)"
  unfolding properEnd_def furtherEnd_def by (auto dest: spec[where x="(True,False)"])

lemma successive_clauses_can_distinguish_bodily_quality_stable_vice_and_acquired_virtue:
  defines "quality \<equiv> (\<lambda>_::bool \<times> bool \<times> bool. True)" and "habit \<equiv> (\<lambda>s::bool \<times> bool \<times> bool. fst s = True)"
    and "right \<equiv> (\<lambda>s::bool \<times> bool \<times> bool. fst (snd s) = True)" and "infused \<equiv> (\<lambda>s::bool \<times> bool \<times> bool. snd (snd s) = True)"
  shows "(\<exists>s. quality s \<and> \<not> habit s) \<and> (\<exists>s. quality s \<and> habit s \<and> \<not> right s) \<and>
    (\<exists>s. quality s \<and> habit s \<and> right s \<and> \<not> infused s) \<and> (\<exists>s. quality s \<and> habit s \<and> right s \<and> infused s)"
  unfolding quality_def habit_def right_def infused_def by (auto intro!: exI[where x="(False,False,False)"] exI[where x="(True,False,False)"] exI[where x="(True,True,False)"] exI[where x="(True,True,True)"])

end
