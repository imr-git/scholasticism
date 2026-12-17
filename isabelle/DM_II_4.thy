theory DM_II_4
  imports DM_I_1
begin

text \<open>DM II.4, paragraphs 3--5 and 9. The noun signifies a capacity to exist.
  The participle signifies actual existence. Whatever exists meets the first condition.\<close>
locale senses_of_being =
  fixes has_real_essence actually_exists :: "'a \<Rightarrow> bool"
  assumes actual_has_essence: "actually_exists x \<Longrightarrow> has_real_essence x"
begin

abbreviation capable_of_existence where "capable_of_existence \<equiv> has_real_essence"

definition potential_only :: "'a \<Rightarrow> bool" where
  "potential_only x \<longleftrightarrow> capable_of_existence x \<and> \<not> actually_exists x"

abbreviation unrealized_possibility where "unrealized_possibility \<equiv> potential_only"

theorem actual_or_potential:
  "capable_of_existence x \<longleftrightarrow> actually_exists x \<or> unrealized_possibility x"
  using actual_has_essence by (auto simp: potential_only_def)

theorem actual_excludes_potential:
  "actually_exists x \<Longrightarrow> \<not> unrealized_possibility x"
  by (simp add: potential_only_def)

text \<open>Read I.1, paragraph 26, in light of II.4, paragraphs 3 and 11--12.\<close>
theorem actual_existence_too_narrow:
  assumes "adequate direct capable_of_existence" and "unrealized_possibility x"
  shows "\<not> adequate direct actually_exists"
  using assms unfolding adequate_def potential_only_def by blast

end
end
