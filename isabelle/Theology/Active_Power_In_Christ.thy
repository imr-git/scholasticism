theory Active_Power_In_Christ
  imports Aquinas_Creation
begin

lemma understanding_creation_without_the_power_to_create:
  fixes god soul :: "'a" and creates principal instrumental understands :: "'a \<Rightarrow> bool"
    and uses_matter :: "'a \<Rightarrow> 'm \<Rightarrow> bool"
  assumes separate: "soul \<noteq> god" and knows: "understands soul"
    and modes: "\<forall>a. creates a \<longrightarrow> principal a \<or> instrumental a"
    and first: "\<forall>a. principal a \<longrightarrow> creates a \<longrightarrow> a = god"
    and tool: "\<forall>a. instrumental a \<longrightarrow> (\<exists>m. uses_matter a m)"
    and creation: "\<forall>a m. creates a \<longrightarrow> \<not> uses_matter a m"
  shows "understands soul \<and> \<not> creates soul"
proof -
  have "\<forall>a. creates a \<longrightarrow> a = god"
    by (rule creation_excludes_an_independently_creating_instrument[OF modes first tool creation])
  with separate knows show ?thesis by blast
qed

lemma an_effect_beyond_the_form_bounds_native_power:
  assumes "\<And>e. native e \<Longrightarrow> in_range e" "\<exists>e. possible e \<and> \<not> in_range e"
  shows "\<not> (\<forall>e. possible e \<longrightarrow> native e)" using assms by blast

lemma instrumental_miracles_and_dependence_for_being:
  assumes "soul \<noteq> god" "\<And>e. miracle e \<Longrightarrow> ordered e \<Longrightarrow> acts soul e"
    "changes ceasing" "\<And>a. acts a ceasing \<Longrightarrow> sustains a" "\<And>a. sustains a \<Longrightarrow> a = god"
  shows "(\<forall>e. miracle e \<and> ordered e \<longrightarrow> acts soul e) \<and> \<not> (\<forall>e. changes e \<longrightarrow> acts soul e)"
  using assms by blast

lemma being_mutable_does_not_make_every_change_creaturely:
  "\<exists>changes :: unit \<Rightarrow> bool \<Rightarrow> bool. (\<forall>c. \<exists>m. changes c m) \<and> (\<exists>m. \<forall>c. \<not> changes c m)"
  by (rule exI[of _ "\<lambda>_ m. m"]) (simp add: ex_bool_eq)

lemma the_bodys_dispositions_under_two_causes:
  assumes "\<exists>d. bodily d \<and> \<not> native d" "\<And>d. bodily d \<Longrightarrow> through_word d"
    "\<And>d. through_word d \<Longrightarrow> from_word d"
  shows "(\<forall>d. bodily d \<longrightarrow> from_word d) \<and> (\<exists>d. bodily d \<and> through_word d \<and> \<not> native d)"
  using assms by blast

lemma preserving_a_condition_does_not_confer_all_transformations:
  "\<exists>permitted :: bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>s. permitted s s) \<and> \<not> (\<forall>a b. permitted a b)"
  by (rule exI[of _ "(=)"]) (simp add: all_bool_eq)

lemma execution_corresponds_to_the_intended_agent:
  assumes "\<And>e. intend_own e \<Longrightarrow> own e" "\<And>e. intend_through_word e \<Longrightarrow> instrument e"
    "\<exists>e. intend_through_word e \<and> \<not> own e"
  shows "(\<forall>e. intend_own e \<or> intend_through_word e \<longrightarrow> own e \<or> instrument e) \<and>
    (\<exists>e. instrument e \<and> \<not> own e)"
  using assms by blast

end
