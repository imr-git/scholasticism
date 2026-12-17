theory Repeated_Practice_And_The_Loss_Foreseen_On_The_Way
  imports Ordinary_Virtue_And_Readiness_For_Great_Expenditure Habit_Act_And_The_Loss_Of_An_Infused_Virtue Execution_Consequences_And_Moral_Unity
begin

lemma repeated_contrary_practice_can_remove_prudence_while_a_local_good_inclination_survives:
  fixes singleForms singleDestroys requiredEnd localGood perfect :: "'v \<Rightarrow> bool"
  assumes practice: "\<not> singleForms impaired" and symmetry: "\<forall> v. singleDestroys v \<longrightarrow> singleForms v"
    and newHabit: "contraryHabit" and loss: "contraryHabit \<Longrightarrow> \<not> requiredEnd impaired" and inclination: "localGood retained"
    and principles: "prudent \<Longrightarrow> \<forall> v. requiredEnd v" and formal: "\<And>v. perfect v \<Longrightarrow> prudent"
  shows "\<not> singleDestroys impaired \<and> localGood retained \<and> \<not> prudent \<and> (\<forall> v. \<not> perfect v)"
  proof -
    have one: "\<not> singleDestroys impaired" using the_analogy_between_generation_and_destruction_by_contrary_practices_excludes_the_loss_of_an_acquired_virtue_by_one_act[where acquired=impaired and oneActCreates=singleForms and oneActDestroys=singleDestroys] practice symmetry by blast
    have rest: "localGood retained \<and> \<not> prudent \<and> (\<forall> v. \<not> perfect v)"
      using disorder_in_one_end_leaves_room_for_local_self_control_but_excludes_perfect_virtue[where restrained=localGood and requiredEnd=requiredEnd and perfect=perfect and prudent=prudent and anger=retained and desire=impaired, OF inclination loss[OF newHabit] principles formal] .
    show ?thesis using one rest by blast
  qed

lemma the_travelers_foreseen_damage_can_count_indirectly_even_when_harming_the_crop_is_outside_the_aim:
  fixes foreseen ordinary incidental counts intended :: "'e \<Rightarrow> bool"
  assumes warning: "foreseen crop" and aim: "\<not> intended crop" and normal: "\<not> foreseen usual \<and> ordinary usual"
    and exceptional: "\<not> foreseen accident \<and> incidental accident" and kinds: "\<forall>x. incidental x \<longrightarrow> \<not> ordinary x"
    and accepted: "\<forall>x. foreseen x \<longrightarrow> counts x" and belongs: "\<forall>x. ordinary x \<longrightarrow> counts x" and limits: "\<forall>x. counts x \<longrightarrow> foreseen x \<or> ordinary x"
  shows "(counts crop \<and> \<not> intended crop) \<and> (counts usual \<and> \<not> counts accident) \<and> \<not> (\<forall> x. counts x \<longrightarrow> intended x)"
  using foreseeing_a_consequence_and_its_flowing_from_the_kind_of_deed_suffice_in_different_cases[where anticipated=crop and customary=usual and unusual=accident and foreseen=foreseen and ordinary=ordinary and incidental=incidental and counts=counts]
    assms by blast

end
