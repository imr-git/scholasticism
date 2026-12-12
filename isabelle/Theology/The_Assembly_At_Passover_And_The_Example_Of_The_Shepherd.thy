theory The_Assembly_At_Passover_And_The_Example_Of_The_Shepherd
  imports Persons_Wronged_And_Persons_Responsible
begin

lemma hezekiahs_intercession_applies_to_the_assembly_without_settling_an_unrelated_deliberate_case:
  fixes present seeks deficient forgiven :: "'p \<Rightarrow> bool"
  assumes pilgrim: "present pilgrim \<and> seeks pilgrim \<and> deficient pilgrim"
    and heard: "\<forall> p. present p \<longrightarrow> seeks p \<longrightarrow> deficient p \<longrightarrow> forgiven p"
    and otherCase: "\<not> present official \<and> seeks official \<and> \<not> forgiven official"
  shows "(present pilgrim \<and> seeks pilgrim \<and> forgiven pilgrim) \<and> \<not> (\<forall> p. seeks p \<longrightarrow> forgiven p)"
  proof -
    have p: "(present pilgrim \<and> seeks pilgrim) \<and> deficient pilgrim" using pilgrim by blast
    have h: "\<forall> a. (present a \<and> seeks a) \<longrightarrow> deficient a \<longrightarrow> forgiven a" using heard by blast
    have forgiven: "forgiven pilgrim" using hezekiahs_prayer_gives_a_case_of_pardon_for_ritual_deficiency_among_those_seeking_god_in_their_heart[where worshipper=pilgrim and seeksGod="\<lambda>a. present a \<and> seeks a" and rituallyDeficient=deficient and forgiven=forgiven] p h by blast
    show ?thesis using pilgrim forgiven otherCase by blast
  qed

lemma a_gift_common_to_two_stewards_leaves_ingratitude_dependent_on_the_use_each_makes_of_it:
  fixes entrusted misuses ungrateful :: "'p \<Rightarrow> bool"
  assumes "entrusted faithful \<and> entrusted unjust" "\<not> misuses faithful \<and> misuses unjust"
    "\<forall> p. entrusted p \<longrightarrow> (ungrateful p \<longleftrightarrow> misuses p)"
  shows "ungrateful unjust \<and> \<not> ungrateful faithful \<and> \<not> (\<forall> p. entrusted p \<longrightarrow> ungrateful p)" using assms by blast

lemma the_spread_of_an_officials_example_requires_a_follower_beyond_the_person_who_holds_the_office:
  fixes imitates :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "follower \<noteq> leader \<and> imitates follower leader" "\<forall> p. p \<noteq> isolated \<longrightarrow> \<not> imitates p isolated"
  shows "(\<exists> p. p \<noteq> leader \<and> imitates p leader) \<and> \<not> (\<exists> p. p \<noteq> isolated \<and> imitates p isolated) \<and> leader \<noteq> isolated"
  using assms by metis

end
