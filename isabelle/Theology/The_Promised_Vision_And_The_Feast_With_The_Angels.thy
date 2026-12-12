theory The_Promised_Vision_And_The_Feast_With_The_Angels
  imports The_Object_Of_Vision Contemplation_And_Its_Limits
begin

lemma hope_can_prepare_for_a_vision_that_supersedes_hope_of_the_same_thing:
  assumes before: "hopes person earlier good" and after: "sees person later good"
    and unseen: "\<And>p t g. hopes p t g \<Longrightarrow> \<not> sees p t g"
  shows "\<not> sees person earlier good \<and> \<not> hopes person later good \<and> earlier \<noteq> later"
  using before after unseen by blast

lemma a_subject_of_rightful_glory_does_not_make_each_of_its_descriptions_the_final_object:
  assumes end_good: "beatifying last" and bridge: "\<And>x. beatifying x \<Longrightarrow> glory x"
    and prophet: "\<And>x. glory x \<Longrightarrow> x = god"
    and merciful: "ascribed mercy god" and just: "ascribed justice god" and distinct: "mercy \<noteq> justice"
  shows "last = god \<and> ascribed mercy last \<and> ascribed justice last \<and>
    \<not> (\<forall>p q. ascribed p last \<longrightarrow> ascribed q last \<longrightarrow> p = q)"
proof -
  have one: "last = god" by (rule jeremiahs_object_of_final_glory_identifies_the_end_of_blessed_knowledge[where g=last and god=god and beatifying=beatifying and glory=glory, OF end_good bridge prophet])
  show ?thesis using one merciful just distinct by blast
qed

lemma recurring_attendance_at_easter_does_not_decide_participation_in_the_eternal_feast:
  shows "\<exists>(atEaster :: bool \<Rightarrow> nat \<Rightarrow> bool) (joins :: bool \<Rightarrow> bool).
    (\<forall>year. atEaster True year \<and> atEaster False year) \<and>
    joins True \<and> \<not> joins False \<and> \<not> (\<forall>p. (\<forall>year. atEaster p year) \<longrightarrow> joins p)"
  by (rule exI[where x="\<lambda>_ _. True"], rule exI[where x="\<lambda>p. p"], auto)

lemma a_promise_of_vision_and_likeness_does_not_settle_every_detail_of_the_future:
  assumes first: "appears x" and second: "appears y" and both: "\<And>s. appears s \<Longrightarrow> resembles s \<and> sees s"
    and positive: "extra x" and negative: "\<not> extra y"
  shows "(\<exists>s. resembles s \<and> sees s) \<and>
    (\<exists>s. appears s \<and> resembles s \<and> sees s \<and> extra s) \<and>
    (\<exists>s. appears s \<and> resembles s \<and> sees s \<and> \<not> extra s)"
proof -
  have witness: "\<exists>s. appears s" using first by blast
  have known: "\<exists>s. resembles s \<and> sees s" by (rule the_promised_manifestation_supplies_a_witness_of_likeness_and_vision[where appears=appears and like_god=resembles and sees_as_he_is=sees, OF witness both])
  from known show ?thesis using first second positive negative both by blast
qed

end
