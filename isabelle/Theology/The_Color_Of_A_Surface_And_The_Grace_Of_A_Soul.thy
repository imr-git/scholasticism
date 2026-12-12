theory The_Color_Of_A_Surface_And_The_Grace_Of_A_Soul
  imports Moral_Habit_Subjects Moral_Essence_Of_Grace
begin

lemma being_the_form_toward_which_the_body_is_disposed_does_not_make_the_soul_its_own_recipient:
  assumes "toward body soul" "\<forall>s. \<not> toward s s"
  shows "body \<noteq> soul \<and> \<not> toward soul soul"
  using assms by blast

lemma participation_and_the_priority_of_supernatural_life_locate_grace_before_its_operative_virtues:
  fixes subj :: "'h \<Rightarrow> 's"
  assumes share: "sharesLife grace" and reading: "\<forall>h. sharesLife h \<longrightarrow> sourceOfLife h"
    and life: "\<forall>h. sourceOfLife h \<longrightarrow> beforePowers (subj h)"
    and location: "\<forall>s. beforePowers s \<longrightarrow> s = essence" and faculty: "subj virtue \<noteq> essence"
  shows "subj grace = essence \<and> subj grace \<noteq> subj virtue \<and> grace \<noteq> virtue"
proof -
  have prior: "beforePowers (subj grace)" using share reading life by blast
  have at_essence: "subj grace = essence"
    by (rule Moral_Essence_Of_Grace.priority_to_the_powers_locates_grace_in_the_souls_essence[where subjectOf=subj and grace=grace and essence=essence and priorToPowers=beforePowers, OF prior location])
  show ?thesis using at_essence faculty by auto
qed

lemma a_shared_promise_can_reach_someone_who_has_yet_to_participate:
  "\<exists>promised participates :: bool \<Rightarrow> bool. (\<forall>b. promised b) \<and> participates True \<and>
      \<not> participates False \<and> \<not> (\<forall>b. promised b \<longrightarrow> participates b)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>b. b = True"], auto)

lemma the_distribution_of_wisdom_and_temperance_requires_distinct_proximate_subjects:
  fixes operative :: "'h \<Rightarrow> bool" and proximate power rational :: "'p \<Rightarrow> bool"
    and inSubject :: "'h \<Rightarrow> 'p \<Rightarrow> bool"
  assumes w: "operative wisdom" and t: "operative temperance"
    and principle: "\<forall>h. operative h \<longrightarrow> (\<exists>p. proximate p \<and> inSubject h p)"
    and faculty: "\<forall>p. proximate p \<longrightarrow> power p"
    and intellectual: "\<forall>p. inSubject wisdom p \<longrightarrow> rational p"
    and appetitive: "\<forall>p. inSubject temperance p \<longrightarrow> \<not> rational p"
  shows "\<exists>p q. power p \<and> power q \<and> inSubject wisdom p \<and> inSubject temperance q \<and> p \<noteq> q"
proof -
  have wsub: "\<exists>p. power p \<and> inSubject wisdom p"
    by (rule Moral_Habit_Subjects.operative_habits_in_powers_of_soul[where operative=operative and proximate=proximate and powerOfSoul=power and inSubject=inSubject and h=wisdom, OF w principle faculty])
  have tsub: "\<exists>p. power p \<and> inSubject temperance p"
    by (rule Moral_Habit_Subjects.operative_habits_in_powers_of_soul[where operative=operative and proximate=proximate and powerOfSoul=power and inSubject=inSubject and h=temperance, OF t principle faculty])
  show ?thesis using wsub tsub intellectual appetitive by metis
qed

lemma a_body_can_bear_color_through_a_surface_while_no_accident_is_a_subject_in_its_own_right:
  fixes bears :: "'s \<Rightarrow> 'a \<Rightarrow> bool" and depends :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes c: "bears body color" and surf: "depends color surface"
    and ground: "\<forall>s x y. bears s x \<longrightarrow> depends x y \<longrightarrow> bears s y"
    and accidental: "\<forall>a. \<not> selfSubsisting a"
  shows "(\<exists>s. bears s surface \<and> bears s color \<and> depends color surface) \<and> \<not> selfSubsisting surface"
  using assms by blast

lemma the_learners_capacity_and_completed_knowledge_can_have_opposite_orders:
  "let acquired = (\<lambda>complete. if complete then (1::nat) else 0);
       degree = (\<lambda>complete. if complete then (2::nat) else 1) in
   acquired False < acquired True \<and> degree False < degree True \<and>
     \<not> (\<forall>a b. degree b < degree a \<longrightarrow> acquired a < acquired b)"
  by (simp add: Let_def, metis (full_types))

lemma the_priority_of_nature_in_the_order_to_operation_does_not_put_each_operative_habit_before_its_power:
  fixes earlier :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and nature power habit :: "'s"
  assumes "earlier nature power" "earlier power habit"
    "\<forall>a b c. earlier a b \<longrightarrow> earlier b c \<longrightarrow> earlier a c" "\<forall>a. \<not> earlier a a"
  shows "earlier nature habit \<and> \<not> earlier habit power"
  using assms by blast

lemma agreement_about_who_participates_does_not_determine_the_subject_of_grace:
  "\<exists>participants :: bool \<Rightarrow> bool \<Rightarrow> bool. \<exists>locus :: bool \<Rightarrow> bool.
    participants True True \<and> \<not> participants True False \<and> locus True \<noteq> locus False \<and>
    \<not> (\<forall>a b. (\<forall>p. participants a p \<longleftrightarrow> participants b p) \<longrightarrow> locus a = locus b)"
  by (rule exI[of _ "\<lambda>_ p. p"], rule exI[of _ "\<lambda>a. a"], auto)

end
