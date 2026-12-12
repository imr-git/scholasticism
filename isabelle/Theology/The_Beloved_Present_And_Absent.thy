theory The_Beloved_Present_And_Absent
  imports Moral_Love_Effects
begin

lemma enjoyment_as_intended_can_precede_love_while_realized_joy_follows_desire:
  shows "(stage Love < stage Desire \<and> stage Desire < stage Joy) \<and>
    (\<exists>intention :: passion \<Rightarrow> nat. intention Joy < intention Love \<and> stage Love < stage Joy)"
proof (rule conjI)
  show "stage Love < stage Desire \<and> stage Desire < stage Joy" by (rule love_desire_enjoyment)
  show "\<exists>intention :: passion \<Rightarrow> nat. intention Joy < intention Love \<and> stage Love < stage Joy"
    by (rule exI[where x="\<lambda>p. if p = Joy then 0 else 1"], simp)
qed

lemma an_existing_bond_of_love_can_ground_the_search_for_an_absent_friend:
  fixes loves bond absent desires seeks present :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "loves p q" "absent p q" "\<forall>x y. loves x y \<longrightarrow> bond x y"
    "\<forall>x y. bond x y \<longrightarrow> absent x y \<longrightarrow> desires x y" "\<forall>x y. desires x y \<longrightarrow> seeks x y"
    "\<forall>x y. absent x y \<longrightarrow> \<not> present x y"
  shows "(bond p q \<and> seeks p q) \<and> \<not> present p q \<and> \<not> (\<forall>x y. bond x y \<longrightarrow> present x y)"
proof -
  have joined: "bond p q \<and> seeks p q"
    by (rule affective_union_and_sought_presence[where loves=loves and affectivelyUnited=bond and absent=absent and desiresPresence=desires and seeksPresence=seeks and p=p and q=q, OF assms(1-5)])
  from joined assms(2,6) show ?thesis by blast
qed

lemma a_faculty_can_be_named_from_the_more_obvious_effect_of_love:
  shows "\<exists>(recognition :: bool \<Rightarrow> nat) (origin :: bool \<Rightarrow> nat).
    recognition True < recognition False \<and> origin False < origin True \<and>
    \<not> (\<forall>x y. recognition x < recognition y \<longrightarrow> origin x < origin y)"
  by (rule exI[where x="\<lambda>desire. if desire then 0 else 1"],
      rule exI[where x="\<lambda>desire. if desire then 1 else 0"], auto)

lemma aversion_can_presuppose_a_particular_good_without_presupposing_every_good:
  fixes pursues avoids :: "'a \<Rightarrow> bool" and opposes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "avoids evil" "opposes evil good" "\<forall>e g. avoids e \<longrightarrow> opposes e g \<longrightarrow> pursues g"
    "\<not> pursues other"
  shows "pursues good \<and> (\<exists>g. opposes evil g \<and> pursues g) \<and> \<not> (\<forall>g. avoids evil \<longrightarrow> pursues g)"
  using assms by blast

end
