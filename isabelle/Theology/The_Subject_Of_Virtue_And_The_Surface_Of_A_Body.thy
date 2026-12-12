theory The_Subject_Of_Virtue_And_The_Surface_Of_A_Body
  imports Moral_Virtue_Subjects Aquinas_VitalPowers The_Color_Of_A_Surface_And_The_Grace_Of_A_Soul
begin

lemma the_faculty_perfected_by_the_habit_identifies_the_unique_immediate_subject:
  fixes human :: "'h \<Rightarrow> bool" and faculty :: "'p \<Rightarrow> bool" and perfects inheres :: "'h \<Rightarrow> 'p \<Rightarrow> bool"
  assumes virtue: "human v" and scope: "\<forall>x. human x \<longrightarrow> (\<exists>p. faculty p \<and> perfects x p)"
    and bearer: "\<forall>x p. perfects x p \<longrightarrow> inheres x p" and located: "inheres v candidate"
    and unique: "\<forall>p. inheres v p \<longrightarrow> p = candidate"
  shows "faculty candidate \<and> (\<exists>p. faculty p \<and> inheres v p \<and> p = candidate)"
proof -
  have witness: "\<exists>p. faculty p \<and> inheres v p"
    by (rule virtue_inheres_in_the_power_it_perfects[where virtue=human and power=faculty and perfects=perfects and inheres=inheres and v=v, OF virtue scope bearer])
  show ?thesis using witness unique located by blast
qed

lemma an_end_attained_through_an_exercise_still_leads_back_to_an_operative_faculty:
  fixes issues :: "'a \<Rightarrow> 'p \<Rightarrow> bool" and exerciseAsEnd productOf :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
  assumes choice: "(\<exists>a. exerciseAsEnd e a) \<or> (\<exists>a. productOf e a)" and principle: "\<forall>a. \<exists>p. issues a p"
  shows "\<exists>a p. issues a p \<and> (exerciseAsEnd e a \<or> productOf e a)"
  using assms by blast

lemma a_completed_work_can_remain_a_distinct_end_reached_from_one_faculty:
  defines "exercised \<equiv> (\<lambda>kind::bool. kind = False)" and "product \<equiv> (\<lambda>kind::bool. kind = True)"
    and "source \<equiv> (\<lambda>_::bool. True)"
  shows "(exercised False \<and> product True \<and> source False = source True) \<and> \<not> exercised True"
  unfolding exercised_def product_def source_def by simp

lemma the_life_of_a_sleeping_subject_leaves_room_for_living_to_name_another_exercise:
  fixes presentIn :: "'e \<Rightarrow> 's \<Rightarrow> bool" and seeing :: "'s \<Rightarrow> bool"
  assumes alive: "presentIn soul sleeper" and rest: "\<not> seeing sleeper"
    and identity: "soul = sight \<longrightarrow> (\<forall>s. presentIn soul s \<longrightarrow> seeing s)"
  shows "soul \<noteq> sight \<and> \<not> (\<forall>s. presentIn soul s \<longrightarrow> seeing s)"
proof -
  have "soul \<noteq> sight" by (rule a_living_subject_can_lack_a_second_actuality[where soul=soul and sight=sight and seeing=seeing and sleeper=sleeper and presentIn=presentIn, OF alive rest identity])
  then show ?thesis using rest alive by blast
qed

lemma an_agents_goodness_in_respect_of_an_operation_can_vary_while_both_agents_are_alive:
  defines "living \<equiv> (\<lambda>_::bool. True)" and "disposed \<equiv> (\<lambda>p::bool. p = True)"
  shows "(living True \<and> living False) \<and> (disposed True \<and> \<not> disposed False) \<and>
    \<not> (\<forall>p. living p \<longrightarrow> disposed p)"
  unfolding living_def disposed_def by (auto dest: spec[where x=False])

lemma the_power_and_its_habit_can_have_one_substantial_bearer_without_the_power_subsisting:
  fixes bears :: "'s \<Rightarrow> 'a \<Rightarrow> bool" and depends :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and subsists :: "'a \<Rightarrow> bool"
    and power habit :: "'a"
  assumes hasHabit: "bears s habit" and ordering: "depends habit power"
    and ground: "\<forall>x a b. bears x a \<longrightarrow> depends a b \<longrightarrow> bears x b" and accidental: "\<forall>a. \<not> subsists a"
    and noHabit: "\<not> bears other habit"
  shows "(\<exists>x. bears x power \<and> bears x habit \<and> depends habit power) \<and> \<not> subsists power \<and> s \<noteq> other"
proof -
  have sourced: "(\<exists>x. bears x power \<and> bears x habit \<and> depends habit power) \<and> \<not> subsists power"
    by (rule a_body_can_bear_color_through_a_surface_while_no_accident_is_a_subject_in_its_own_right[where bears=bears and depends=depends and selfSubsisting=subsists and body=s and surface=power and color=habit, OF hasHabit ordering ground accidental])
  show ?thesis using sourced noHabit hasHabit by blast
qed

lemma the_habit_directing_the_work_reaches_a_subject_even_when_the_end_is_a_product:
  fixes directs :: "'h \<Rightarrow> 'a \<Rightarrow> bool" and elicits :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and inheres :: "'h \<Rightarrow> 'p \<Rightarrow> bool" and attainedBy :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
  assumes path: "\<exists>a. directs v a \<and> attainedBy e a" and faculty: "\<forall>a. \<exists>p. elicits p a"
    and mediate: "\<forall>h a p. directs h a \<longrightarrow> elicits p a \<longrightarrow> inheres h p"
  shows "\<exists>p a. inheres v p \<and> directs v a \<and> elicits p a \<and> attainedBy e a"
  using assms by blast

end
