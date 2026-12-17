theory Infused_And_Acquired_Knowledge
  imports Human_Knowledge
begin

lemma natural_and_revealed_objects_of_infused_knowledge:
  fixes natural revealed known :: "'ob \<Rightarrow> bool" and impressed :: "'f \<Rightarrow> bool"
    and represents :: "'f \<Rightarrow> 'ob \<Rightarrow> bool"
  assumes forms: "\<And>x. natural x \<or> revealed x \<Longrightarrow> \<exists>f. impressed f \<and> represents f x"
    and actualizes: "\<And>f x. impressed f \<Longrightarrow> represents f x \<Longrightarrow> known x"
  shows "(\<forall>x. natural x \<longrightarrow> known x) \<and> (\<forall>x. revealed x \<longrightarrow> known x)"
proof -
  have "\<forall>x. (natural x \<or> revealed x) \<longrightarrow> known x"
    by (rule an_impressed_form_actualizes_receptive_capacity[where within="\<lambda>x. natural x \<or> revealed x"
      and impressed=impressed and represents=represents, OF forms actualizes])
  thus ?thesis by blast
qed

lemma practical_direction_requires_knowledge_of_particulars:
  fixes knows :: "'c \<Rightarrow> bool"
  assumes "\<And>a. action a \<Longrightarrow> directs a" "\<And>a c. directs a \<Longrightarrow> circumstance a c \<Longrightarrow> knows c"
  shows "\<forall>c. (\<exists>a. action a \<and> circumstance a c) \<longrightarrow> knows c" using assms by blast

lemma images_can_serve_without_being_needed_for_every_act:
  "\<exists>understands with_image. understands True \<and> with_image True \<and> understands False \<and>
    \<not> with_image False \<and> \<not> (\<forall>e. understands e \<longrightarrow> with_image e)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>t. t"]) (simp add: all_bool_eq)

lemma reasoning_from_the_subjects_of_a_tax:
  assumes "\<And>p. owes p \<Longrightarrow> outsider p" "\<And>p. son p \<Longrightarrow> \<not> outsider p"
  shows "\<forall>p. son p \<longrightarrow> \<not> owes p" using assms by blast

lemma inference_in_use_need_not_be_acquisition:
  "\<exists>already_known deduced learned. already_known True \<and> deduced True \<and> \<not> learned True \<and>
    (\<forall>p. learned p \<longrightarrow> \<not> already_known p)"
  by (rule exI[of _ "\<lambda>p. p"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>p. \<not> p"]) simp

lemma degree_from_the_source_and_mode_of_the_receiver:
  "\<exists>(certainty :: bool \<Rightarrow> nat) (scope :: bool \<Rightarrow> nat) (native_mode :: bool \<Rightarrow> nat).
    certainty False < certainty True \<and> scope False < scope True \<and> native_mode True < native_mode False"
  by (rule exI[of _ "\<lambda>b. if b then 1 else 0"], rule exI[of _ "\<lambda>b. if b then 1 else 0"],
    rule exI[of _ "\<lambda>b. if b then 0 else 1"]) simp

lemma retained_habit_and_voluntary_use:
  "\<exists>habit wills acts. (\<forall>t. habit t) \<and> (\<forall>t. acts t = (habit t \<and> wills t)) \<and> \<not> acts False \<and> acts True"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>t. t"], rule exI[of _ "\<lambda>t. t"]) simp

lemma different_genera_require_distinct_habits:
  assumes "\<And>x. subject_of (habit x) = genus x" "genus a \<noteq> genus b"
  shows "habit a \<noteq> habit b" using assms by metis

lemma the_range_of_acquisition_can_be_proper:
  "\<exists>natural acquired infused. (\<forall>x. acquired x = natural x) \<and>
    acquired False \<and> \<not> acquired True \<and> infused True"
  by (rule exI[of _ "\<lambda>x. \<not> x"], rule exI[of _ "\<lambda>x. \<not> x"], rule exI[of _ "\<lambda>_. True"]) simp

lemma later_abstraction_can_enlarge_the_acquired_habit:
  "\<exists>(acquired :: bool \<Rightarrow> bool \<Rightarrow> bool) (infused :: bool \<Rightarrow> bool \<Rightarrow> bool).
      (\<forall>x. acquired False x \<longrightarrow> acquired True x) \<and> (\<exists>x. acquired True x \<and> \<not> acquired False x) \<and>
      (\<forall>x::bool. infused False x = infused True x)"
  by (rule exI[of _ "\<lambda>t x. t \<or> \<not> x"], rule exI[of _ "\<lambda>_ _. True"]) (simp add: all_bool_eq ex_bool_eq)

lemma the_first_teacher_and_his_questions:
  assumes "first christ" "\<And>p. first p \<Longrightarrow> \<forall>q. \<not> learns_from p q" "asks christ"
  shows "asks christ \<and> \<not> (\<forall>p. asks p \<longrightarrow> (\<exists>q. learns_from p q))" using assms by blast

lemma ministration_does_not_entail_angelic_instruction:
  assumes "\<And>e. knowledge e \<Longrightarrow> experience e \<or> infused e"
    "\<And>e. experience e \<Longrightarrow> \<not> angelic e" "\<And>e. infused e \<Longrightarrow> \<not> angelic e"
  shows "\<forall>e. knowledge e \<longrightarrow> \<not> angelic e" using assms by blast

end
