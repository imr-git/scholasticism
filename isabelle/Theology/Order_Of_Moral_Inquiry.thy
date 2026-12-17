theory Order_Of_Moral_Inquiry
  imports Attainment_Of_The_End Moral_Acquisition Moral_Objects Moral_Counsel
begin

lemma even_a_fixed_final_object_leaves_open_who_is_happy:
  "\<exists>(goal :: bool \<Rightarrow> unit) (happy :: bool \<Rightarrow> bool). (\<forall>x y. goal x = goal y) \<and> happy True \<and> \<not> happy False"
proof -
  obtain g :: "bool \<Rightarrow> unit" and r :: "bool \<Rightarrow> unit \<Rightarrow> bool" where no: "\<not> r False (g False)" and yes: "r True (g True)"
    using the_thing_sought_can_be_constant_while_its_attainment_varies by blast
  have common: "\<forall>x y. g x = g y" by simp
  show ?thesis by (rule exI[of _ g], rule exI[of _ "\<lambda>x. r x (g x)"], rule conjI[OF common conjI[OF yes no]])
qed

lemma a_creatures_attainment_calls_for_a_practical_inquiry:
  assumes order: "\<forall>x. attains x \<longrightarrow> \<not> (\<exists>a. performs x a \<and> contributes x a) \<longrightarrow> natural x"
    and beyond: "\<forall>x. creature x \<longrightarrow> \<not> natural x" and created: "creature p" and attainment: "attains p"
  shows "\<exists>a. performs p a \<and> contributes p a"
  by (rule preceding_action_in_the_ordained_order[where priorAct="\<lambda>x. \<exists>a. performs x a \<and> contributes x a", OF order beyond created attainment])

lemma general_descriptions_do_not_settle_divergent_particular_verdicts:
  assumes "kind a = kind b" "promotes a" "\<not> promotes b"
  shows "\<not> (\<exists>by_kind. \<forall>x. promotes x \<longleftrightarrow> by_kind (kind x))" using assms by metis

lemma a_rational_principle_supplies_a_proximity_that_shared_passion_alone_leaves_open:
  assumes "from_will a" "shared_passion b" "\<not> from_will b" "\<And>x. proportionate x \<longleftrightarrow> from_will x"
  shows "proportionate a \<and> shared_passion b \<and> \<not> proportionate b" using assms by blast

lemma the_voluntary_source_can_be_common_to_elicited_and_commanded_acts:
  assumes "immediate e" "through c" "\<And>x. through x \<Longrightarrow> \<not> immediate x"
    "\<And>x. immediate x \<Longrightarrow> voluntary x" "\<And>x. through x \<Longrightarrow> voluntary x"
  shows "voluntary e \<and> voluntary c \<and> e \<noteq> c" using assms by auto

lemma the_scope_of_will_extends_to_means_with_only_derivative_goodness:
  assumes base: "intrinsic ultimate" "useful means" and relative: "\<not> intrinsic means"
    and rules: "\<forall>x. intrinsic x \<longrightarrow> good x" "\<forall>x. useful x \<longrightarrow> good x" "\<forall>x. good x \<longrightarrow> within_will x"
  shows "within_will ultimate \<and> within_will means \<and> means \<noteq> ultimate"
proof -
  have range: "within_will ultimate \<and> within_will means" by (rule faculty_reaches_means_and_ends[OF base rules])
  with base(1) relative show ?thesis by auto
qed

lemma deliberation_can_precede_a_choice_that_is_treated_first_in_the_book:
  fixes time_counsel time_choice page_choice page_counsel :: nat
  assumes choice: "\<forall>x. chosen x \<longrightarrow> judged x" and inquiry: "\<forall>x. judged x \<longrightarrow> uncertain x \<longrightarrow> investigated x"
    and decision: "chosen g" and doubt: "uncertain g" and prior: "investigated g \<Longrightarrow> time_counsel < time_choice"
    and arrangement: "page_choice < page_counsel"
  shows "investigated g \<and> time_counsel < time_choice \<and> page_choice < page_counsel"
proof -
  have examined: "investigated g" by (rule uncertainty_calls_for_inquiry[OF choice inquiry doubt decision])
  with prior[OF examined] arrangement show ?thesis by blast
qed

end
