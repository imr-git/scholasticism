theory The_Absent_Good_And_The_Unnamed_Aversion
  imports Moral_Desire
begin

lemma possession_can_change_the_kind_of_affection_while_a_change_of_absent_object_need_not:
  assumes movement: "\<forall>x g. desires x g \<longrightarrow> \<not> present x g" and repose: "\<forall>x g. enjoys x g \<longrightarrow> present x g"
    and first: "desires p a" and second: "desires p b" and different: "a \<noteq> b"
  shows "(\<not> enjoys p a \<and> \<not> enjoys p b) \<and> (p,a) \<noteq> (p,b) \<and> (\<exists>g. desires p g \<and> \<not> present p g)"
proof -
  have excludes: "\<And>g. desires p g \<Longrightarrow> \<not> enjoys p g"
    by (rule absent_good_moves_present_good_quiets[where desires=desires and enjoys=enjoys and present=present
      and p=p, OF movement repose])
  from excludes movement first second different show ?thesis by auto
qed

lemma ordering_desire_after_love_and_toward_delight_distinguishes_all_three_movements:
  fixes stage :: "'a \<Rightarrow> nat"
  assumes "produces love desire" "tendsToward desire delight"
    "\<And>a b. produces a b \<Longrightarrow> stage a < stage b" "\<And>a b. tendsToward a b \<Longrightarrow> stage a < stage b"
  shows "love \<noteq> desire \<and> desire \<noteq> delight \<and> love \<noteq> delight"
proof -
  have "stage love < stage desire" "stage desire < stage delight" using assms by blast+
  then show ?thesis by auto
qed

lemma the_unlabelled_recoil_from_a_simple_future_evil_and_fear_have_different_faculties:
  shows "passion_object Desire \<noteq> passion_object Aversion \<and> paired Desire = Some Aversion \<and>
    faculty_of Aversion = Concupiscible \<and> faculty_of Fear = Irascible \<and> paired Desire \<noteq> Some Fear"
proof (rule conjI)
  have pair: "paired Desire = Some Aversion" by simp
  have fac: "faculty_of Desire = Concupiscible" by simp
  show "passion_object Desire \<noteq> passion_object Aversion"
    by (rule mp[OF conjunct1[OF paired_objects[OF pair]] fac])
  show "paired Desire = Some Aversion \<and> faculty_of Aversion = Concupiscible \<and>
    faculty_of Fear = Irascible \<and> paired Desire \<noteq> Some Fear" by simp
qed

lemma a_name_covering_love_and_hope_supplies_no_identity_of_their_species:
  shows "\<exists>wide. wide Love \<and> wide Desire \<and> wide Hope \<and> faculty_of Love \<noteq> faculty_of Hope \<and>
    \<not> (\<forall>p. wide p \<longrightarrow> p = Desire)"
  by (rule exI[of _ "\<lambda>p. p = Love \<or> p = Desire \<or> p = Hope"]) auto

lemma a_single_sensible_good_can_be_desired_before_it_is_enjoyed:
  assumes draws: "\<forall>t x. desires t x \<longrightarrow> \<not> present t x" and rests: "\<forall>t x. enjoys t x \<longrightarrow> present t x"
    and longing: "desires before g" and enjoyment: "enjoys after g"
  shows "\<not> enjoys before g \<and> \<not> desires after g \<and> before \<noteq> after"
proof -
  have "\<not> enjoys before g" by (rule absent_good_moves_present_good_quiets[where desires=desires
    and enjoys=enjoys and present=present and p=before and g=g, OF draws rests longing])
  with draws rests enjoyment show ?thesis by blast
qed

end
