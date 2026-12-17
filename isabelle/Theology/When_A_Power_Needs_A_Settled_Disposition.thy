theory When_A_Power_Needs_A_Settled_Disposition
  imports Moral_Habit_Distinctions Aquinas_Simplicity Aquinas_Genesis
begin

lemma the_need_for_a_disposition_in_some_subjects_does_not_require_that_need_in_every_being:
  assumes "receives animal \<and> alternative animal \<and> proportions animal"
    "\<forall>b. receives b \<longrightarrow> alternative b \<longrightarrow> proportions b \<longrightarrow> needs b"
    "\<forall>b. needs b \<longrightarrow> receives b" "\<not> receives simple"
  shows "(\<exists>b. needs b) \<and> \<not> (\<forall>b. needs b)"
  using assms by blast

context composition
begin
lemma a_first_cause_without_receptive_potency_cannot_require_an_acquired_habit:
  assumes acc: "\<And>h. qualifies h \<Longrightarrow> accident h" and receives: "\<And>a. accident a \<Longrightarrow> potential"
    and pure: "\<not> potential"
  shows "\<not> (\<exists>h. qualifies h)"
proof -
  have none: "\<forall>a. \<not> accident a"
  proof (rule no_inhering_accident)
    fix a assume "accident a" then show potential by (rule receives)
  next
    show "\<not> potential" by (rule pure)
  qed
  from none acc show ?thesis by blast
qed
end

lemma the_celestial_example_depends_separately_on_the_range_of_forms_and_the_range_of_motions:
  assumes no_other: "\<not> can_receive_another (matter sky)" and mutable: "can_receive_another (matter element)"
    and form: "\<forall>b. for_form b \<longrightarrow> can_receive_another (matter b)"
    and motion: "\<forall>b. for_motion b \<longrightarrow> (\<exists>x y. can_move b x \<and> can_move b y \<and> x \<noteq> y)"
    and only: "\<forall>x y. can_move sky x \<longrightarrow> can_move sky y \<longrightarrow> x = y"
  shows "matter sky \<noteq> matter element \<and> \<not> for_form sky \<and> \<not> for_motion sky"
  using different_potencies_in_the_two_kinds_of_body[where matterOf=matter and heaven=sky and element=element and canReceiveSubstantialForm=can_receive_another, OF no_other mutable]
    unique_determination_excludes_habitual_disposition[where admitsHabit=for_motion and can=can_move and p=sky, OF motion only]
    form no_other by blast

lemma equal_totals_of_constituents_can_be_apportioned_in_a_fitting_or_an_unfitting_way:
  defines "constituent_total \<equiv> (\<lambda>s::nat \<times> nat. fst s + snd s)" and "fits \<equiv> (\<lambda>s::nat \<times> nat. fst s = snd s)"
  shows "constituent_total (2,2) = constituent_total (1,3) \<and> fits (2,2) \<and> \<not> fits (1,3) \<and>
    \<not> (\<forall>x y. constituent_total x = constituent_total y \<longrightarrow> (fits x \<longleftrightarrow> fits y))"
proof -
  have h: "constituent_total (2,2) = constituent_total (1,3) \<and> fits (2,2) \<and> \<not> fits (1,3)" by (simp add: constituent_total_def fits_def)
  then show ?thesis by blast
qed

lemma a_completed_nature_can_leave_the_manner_of_its_operation_undetermined:
  assumes "formed chooser" "can chooser x \<and> can chooser y \<and> x \<noteq> y"
    "\<forall>a b. can natural a \<longrightarrow> can natural b \<longrightarrow> a = b"
  shows "formed chooser \<and> (\<forall>a b. can natural a \<longrightarrow> can natural b \<longrightarrow> a = b) \<and>
    \<not> (\<forall>s. formed s \<longrightarrow> (\<forall>a b. can s a \<longrightarrow> can s b \<longrightarrow> a = b))"
  using assms by blast

lemma a_perfection_required_for_the_end_need_not_be_required_for_every_exercise:
  assumes "\<forall>s. attains s \<longrightarrow> ordered s" "acts failed \<and> \<not> ordered failed"
  shows "\<not> attains failed \<and> \<not> (\<forall>s. acts s \<longrightarrow> ordered s)"
  using assms by blast

lemma one_inactive_faculty_can_admit_opposite_courses_without_identifying_the_habits_that_incline_it:
  assumes v: "fits (species virtue)" and f: "\<not> fits (species vice)"
    and r: "eligible right \<and> good right" and w: "eligible wrong \<and> \<not> good wrong" and idle: "\<not> acting"
  shows "species virtue \<noteq> species vice \<and> right \<noteq> wrong \<and> (\<exists>a. eligible a \<and> good a) \<and>
    (\<exists>a. eligible a \<and> \<not> good a) \<and> \<not> acting"
  using virtue_and_vice_diverge_in_species[where species=species and virtue=virtue and vice=vice and rationallyFitting=fits, OF v f] r w idle by blast

lemma the_conditional_about_a_composite_heaven_can_hold_without_asserting_that_it_is_composite:
  assumes supposition: "composite \<longrightarrow> fixed_form" and fixed: "fixed_form \<longrightarrow> \<not> needs_habit"
  shows "(composite \<longrightarrow> \<not> needs_habit) \<and> \<not> (\<forall>p q::bool. (p \<longrightarrow> q) \<longrightarrow> p)"
proof -
  have counter: "\<not> (\<forall>p q::bool. (p \<longrightarrow> q) \<longrightarrow> p)"
  proof
    assume h: "\<forall>p q::bool. (p \<longrightarrow> q) \<longrightarrow> p"
    from h[rule_format, of False True] show False by simp
  qed
  then show ?thesis using assms by blast
qed
end
