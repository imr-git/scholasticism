theory Loving_A_Good_Before_Rejoicing_In_Its_Presence
  imports Presence_And_Rectitude
begin

lemma the_good_loved_while_absent_cannot_yet_be_held_as_present:
  fixes before after :: "'s" and g :: "'g" and loves hopes sees present rejoices holds :: "'s \<Rightarrow> 'g \<Rightarrow> bool"
  assumes initial: "loves before g \<and> hopes before g" and later: "loves after g \<and> sees after g"
    and absence: "\<And>s a. hopes s a \<Longrightarrow> \<not> present s a" and sight: "\<And>s a. sees s a \<Longrightarrow> present s a"
    and rest: "\<And>s a. loves s a \<Longrightarrow> present s a \<Longrightarrow> rejoices s a"
    and object: "\<And>s a. rejoices s a \<Longrightarrow> present s a" and possession: "\<And>s a. holds s a \<longleftrightarrow> present s a"
  shows "(loves before g \<and> \<not> holds before g \<and> \<not> rejoices before g) \<and>
    (loves after g \<and> holds after g \<and> rejoices after g)"
proof -
  have result: "loves before g \<and> \<not> rejoices before g \<and> present after g \<and> rejoices after g"
    by (rule a_single_appetite_can_love_and_hope_then_possess_and_rejoice_in_the_same_good[where start=before and finish=after and g=g and loves=loves and hopes=hopes and sees=sees and present=present and joys=rejoices, OF initial later absence sight rest object])
  show ?thesis using result initial later absence possession by blast
qed

end
