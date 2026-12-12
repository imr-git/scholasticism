theory The_Health_Of_The_Soul_And_The_Act_Of_Beatitude
  imports Moral_Virtue_Subjects Exercise_And_Continuity Aquinas_Knowledge
begin

lemma a_shared_capacity_for_bodily_being_cannot_supply_the_specific_perfection_of_rational_action:
  fixes faculty :: "'h \<Rightarrow> 'p" and rational acts sustainsBeing animal :: "'p \<Rightarrow> bool" and operative :: "'h \<Rightarrow> bool"
  assumes specific: "rational (faculty v)" and distinct: "\<forall>p. rational p \<longrightarrow> \<not> animal p"
    and shared: "\<forall>p. sustainsBeing p \<longrightarrow> animal p" and division: "\<forall>p. sustainsBeing p \<or> acts p"
    and perfection: "\<forall>h. acts (faculty h) \<longrightarrow> operative h"
  shows "operative v \<and> \<not> sustainsBeing (faculty v)"
proof -
  have byForm: "\<forall>p. rational p \<longrightarrow> acts p" using shared division distinct by blast
  have "operative v" by (rule human_virtue_is_operative[where facultyOf=faculty and rational=rational and operativePower=acts and operativeHabit=operative, OF specific byForm perfection])
  then show ?thesis using shared distinct specific by blast
qed

lemma duration_of_being_does_not_determine_the_quality_of_an_exercise:
  defines "continues \<equiv> (\<lambda>lasting::bool. \<lambda>t::nat. lasting = True \<or> t < 2)"
  shows "(\<forall>t. continues True t) \<and> (continues False 1 \<and> \<not> continues False 2) \<and>
    (\<exists>a b::bool \<times> bool. (\<forall>t. continues (fst a) t = continues (fst b) t) \<and> snd a \<noteq> snd b)"
proof -
  have ex: "\<exists>a b::bool \<times> bool. (\<forall>t. continues (fst a) t = continues (fst b) t) \<and> snd a \<noteq> snd b"
    by (intro exI[of _ "(False,True)"] exI[of _ "(False,False)"]; simp)
  show ?thesis using ex unfolding continues_def by simp
qed

lemma sharing_the_character_of_due_order_does_not_exclude_the_souls_direction_of_choice:
  defines "ordered \<equiv> (\<lambda>_::bool. True)" and "directsChoice \<equiv> (\<lambda>r::bool. r = True)"
  shows "(ordered False \<and> ordered True) \<and> (\<not> directsChoice False \<and> directsChoice True) \<and>
    \<not> (\<forall>a b. ordered a \<longrightarrow> ordered b \<longrightarrow> (directsChoice a = directsChoice b))"
  unfolding ordered_def directsChoice_def by auto

lemma inward_agreement_reaches_a_due_external_object_only_with_a_right_judgment:
  fixes desire appraisal fitting :: "'x"
  assumes "desire = appraisal"
  shows "((desire = fitting) = (appraisal = fitting)) \<and>
    (\<exists>d j f::bool. d = j \<and> d \<noteq> f \<and> j \<noteq> f)"
  using assms by auto

lemma the_good_work_of_sight_is_tested_across_objects_and_not_by_one_accurate_response:
  defines "sound \<equiv> (\<lambda>x::bool. x)" and "impaired \<equiv> (\<lambda>_::bool. True)"
  shows "(\<forall>x. sound x = x) \<and> impaired True = sound True \<and>
    impaired False \<noteq> sound False \<and> \<not> (\<forall>x. impaired x = x)"
  unfolding sound_def impaired_def by (auto dest: spec[where x=False])

lemma likeness_in_the_act_of_beatitude_preserves_the_distinction_of_divine_and_created_actuality:
  fixes divineAct substance :: "'e" and potency resembles :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and ready exercise potential ultimate :: "'g \<Rightarrow> bool" and human :: "'g \<Rightarrow> 'e"
  assumes completion: "divineAct \<noteq> substance \<longrightarrow> potency substance divineAct"
    and pure: "\<forall>x. \<not> potency substance x" and division: "ready g \<or> exercise g"
    and idle: "\<forall>x. ready x \<longrightarrow> potential x" and happiness: "ultimate g"
    and finished: "\<forall>x. ultimate x \<longrightarrow> \<not> potential x" and distinct: "human g \<noteq> substance"
    and likeness: "resembles (human g) substance"
  shows "exercise g \<and> \<not> ready g \<and> resembles (human g) divineAct \<and> human g \<noteq> divineAct"
proof -
  have identical: "divineAct = substance"
    by (rule the_divine_act_of_understanding_is_substance[where intellectAct=divineAct and substance=substance and potentialTo=potency, OF completion pure])
  have fulfillment: "exercise g \<and> \<not> ready g"
    by (rule a_last_perfection_in_act_reaches_exercise_under_the_form_operation_division[where form=ready and exercise=exercise and still_potential=potential and ultimate=ultimate and g=g, OF division idle happiness finished])
  show ?thesis using fulfillment distinct likeness identical by simp
qed

lemma reason_can_direct_an_act_whose_perfection_is_blocked_by_an_undisposed_appetite:
  fixes perfect :: "'a \<Rightarrow> bool" and directs serves :: "'p \<Rightarrow> 'a \<Rightarrow> bool" and disposed :: "'p \<Rightarrow> bool"
  assumes r: "directs reason a" and s: "serves appetite a"
    and agent: "\<forall>x p. perfect x \<longrightarrow> directs p x \<longrightarrow> disposed p"
    and instrument: "\<forall>x p. perfect x \<longrightarrow> serves p x \<longrightarrow> disposed p" and resists: "\<not> disposed appetite"
  shows "directs reason a \<and> \<not> perfect a"
proof -
  have ordered: "perfect a \<longrightarrow> disposed reason \<and> disposed appetite"
    by (intro impI; rule sensitive_power_must_share_in_rational_order[where reason=reason and appetite=appetite and perfect=perfect and disposed=disposed and directs=directs and serves=serves and a=a]; use assms in blast)
  show ?thesis using ordered resists r by blast
qed

end
