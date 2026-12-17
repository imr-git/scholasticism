theory Moral_Venial_Effects
  imports Moral_Venial_Mortal
begin

lemma venial_disorder_impedes_use_while_preserving_habitual_splendor:
  fixes venial impedesUse preservesHabit properStain :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "venial a"
    "\<forall> x. venial x \<longrightarrow> impedesUse x \<and> preservesHabit x"
    "\<forall> x. properStain x \<longrightarrow> \<not> preservesHabit x"
  shows "impedesUse a \<and> \<not> properStain a"
  using assms by blast

lemma removable_material_can_leave_the_foundation_intact:
  fixes attachment removed foundationRemains saved :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "attachment a \<and> removed a"
    "foundationRemains a"
    "\<forall> x. removed x \<longrightarrow> foundationRemains x \<longrightarrow> saved x"
  shows "attachment a \<and> saved a"
  using assms by blast

lemma the_first_disorder_in_innocence_cannot_begin_below_the_highest_power:
  fixes highestSubject lowerOrdered venialAlone :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<forall> x. highestSubject x \<longrightarrow> lowerOrdered x"
    "\<forall> x. venialAlone x \<longrightarrow> \<not> lowerOrdered x"
    "highestSubject a"
  shows "\<not> venialAlone a"
  using assms by blast

lemma the_fixed_angelic_end_precludes_a_merely_venial_choice:
  fixes fromCharity fromAvertedEnd merelyVenial :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "fromCharity choice \<or> fromAvertedEnd choice"
    "\<forall> x. fromCharity x \<longrightarrow> \<not> merelyVenial x"
    "\<forall> x. fromAvertedEnd x \<longrightarrow> \<not> merelyVenial x"
  shows "\<not> merelyVenial choice"
  using assms by blast

lemma absence_of_faith_does_not_supply_missing_deliberate_consent:
  fixes unbelieving consent mortal :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "unbelieving movement"
    "\<not> consent movement"
    "\<forall> x. mortal x \<longrightarrow> consent x"
  shows "unbelieving movement \<and> \<not> mortal movement"
  using assms by blast

lemma first_deliberation_leaves_no_case_of_venial_and_original_fault_alone:
  fixes directed remitted mortal original :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "directed a \<or> mortal a"
    "\<forall> x. directed x \<longrightarrow> remitted x"
    "\<forall> x. remitted x \<longrightarrow> \<not> original x"
  shows "\<not> (original a \<and> \<not> mortal a)"
  using assms by blast

end
