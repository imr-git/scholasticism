theory Integrated_Change
  imports Integrated_World AccidentsXLIX "HOL.Complex_Main"
begin

text \<open>At zero the fruit is generated. Its generator subsequently ceases to act.
  XXI.2 §§8–11 and XXI.3 §§2–6 discuss this change of conserver.\<close>
definition world_at_time :: "real \<Rightarrow> world_topic suarez_world" where
  "world_at_time t = sample_world\<lparr>
   w_actual := (\<lambda>x. exists_here sample_world x \<and> (x = Fruit \<longrightarrow> 0 \<le> t)),
   w_efficient := (\<lambda>s x. produces sample_world s x \<and> (x = Fruit \<longrightarrow> 0 \<le> t \<and> (s = Tree \<longrightarrow> t = 0))),
   w_depends := (\<lambda>x s. depends_on sample_world x s \<and> (x = Fruit \<longrightarrow> 0 \<le> t \<and> (s = Tree \<longrightarrow> t = 0))) \<rparr>"

theorem at_generation_is_sample: "world_at_time 0 = sample_world"
  by (simp add: world_at_time_def)

text \<open>The fruit is the terminus of substantial production. The underlying
  matter receives that production. XLVIII.4,6 distinguish these roles.\<close>
datatype change_bearer = Fruit_Matter | Tree_Matter
datatype exercise = Generate_Fruit | Conserve_Fruit | Conserve_Tree | Conserve_Size

fun exercise_term :: "exercise \<Rightarrow> world_topic" where
  "exercise_term Generate_Fruit = Fruit" | "exercise_term Conserve_Fruit = Fruit"
| "exercise_term Conserve_Tree = Tree" | "exercise_term Conserve_Size = Size"

fun exercise_bearer :: "exercise \<Rightarrow> change_bearer" where
  "exercise_bearer Generate_Fruit = Fruit_Matter" | "exercise_bearer Conserve_Fruit = Fruit_Matter"
| "exercise_bearer Conserve_Tree = Tree_Matter" | "exercise_bearer Conserve_Size = Tree_Matter"

fun occurs :: "exercise \<Rightarrow> real \<Rightarrow> bool" where
  "occurs Generate_Fruit t \<longleftrightarrow> t = 0" | "occurs Conserve_Fruit t \<longleftrightarrow> 0 < t"
| "occurs Conserve_Tree t \<longleftrightarrow> True" | "occurs Conserve_Size t \<longleftrightarrow> True"

text \<open>XXII.3 §§2–5, 7–12. A single external exercise proceeds from the first
  and secondary cause in different orders.\<close>
definition proceeds_from :: "exercise \<Rightarrow> world_topic \<Rightarrow> bool" where
  "proceeds_from a s \<longleftrightarrow> s = First \<or> (a = Generate_Fruit \<and> s = Tree)"

lemma exercise_exists: "(\<exists>a. P a) \<longleftrightarrow> P Generate_Fruit \<or> P Conserve_Fruit \<or> P Conserve_Tree \<or> P Conserve_Size"
  by (metis exercise.exhaust)

theorem efficient_iff_exercised:
  "produces (world_at_time t) s x \<longleftrightarrow> (\<exists>a. occurs a t \<and> proceeds_from a s \<and> exercise_term a = x)"
  by (cases s; cases x; auto simp: world_at_time_def sample_world_def proceeds_from_def exercise_exists)

definition from_tree :: "exercise \<Rightarrow> bool" where
  "from_tree e \<longleftrightarrow> occurs e 0 \<and> proceeds_from e Tree \<and> exercise_term e = Fruit"
definition received_in_fruit_matter :: "exercise \<Rightarrow> bool" where
  "received_in_fruit_matter e \<longleftrightarrow> occurs e 0 \<and> exercise_bearer e = Fruit_Matter"

lemma unique_generation: "occurs e 0 \<and> exercise_term e = Fruit \<Longrightarrow> e = Generate_Fruit"
  by (cases e; simp)

text \<open>XLVIII.1 §§14–20, XLIX.1 §§3–10 and XXII.3 §§2–5, 7–12. Descriptions
  from distinct sources and from the patient refer to one external generation.\<close>
theorem active_passive_and_concurrent:
  assumes active: "from_tree a" and received: "received_in_fruit_matter p"
  shows "a = p \<and> proceeds_from a First \<and> proceeds_from a Tree \<and> exercise_bearer p = Fruit_Matter \<and>
    produces (world_at_time 0) Tree (exercise_term p) \<and> produces (world_at_time 0) First (exercise_term p)"
proof -
  have fruit_term: "exercise_term p = Fruit" using received by (cases p; simp add: received_in_fruit_matter_def)
  have shared: "a = p \<and> proceeds_from Generate_Fruit Tree \<and> exercise_bearer Generate_Fruit = Fruit_Matter"
  proof (rule dm_49_1_one_change_two_respects[where
      dependenceFor="\<lambda>e c. occurs e 0 \<and> exercise_term e = exercise_term c"
      and fromAgent=from_tree and receivedBySubject=received_in_fruit_matter
      and underActiveAccount="\<lambda>e. proceeds_from e Tree" and underPassiveAccount="\<lambda>e. exercise_bearer e = Fruit_Matter"
      and change=Generate_Fruit])
    show "(occurs a 0 \<and> exercise_term a = exercise_term Generate_Fruit) \<and>
      (occurs p 0 \<and> exercise_term p = exercise_term Generate_Fruit)"
      using active received fruit_term by (simp add: from_tree_def received_in_fruit_matter_def)
    show "\<forall>u v. (occurs u 0 \<and> exercise_term u = exercise_term Generate_Fruit) \<and>
      (occurs v 0 \<and> exercise_term v = exercise_term Generate_Fruit) \<longrightarrow> u = v"
      using unique_generation by auto
  qed (simp_all add: from_tree_def received_in_fruit_matter_def proceeds_from_def)
  have first: "proceeds_from a First" by (simp add: proceeds_from_def)
  show ?thesis using active received shared first
    unfolding efficient_iff_exercised from_tree_def received_in_fruit_matter_def by blast
qed

text \<open>L.2 §§10–16. Positive perseverance is existence throughout a real
  interval with an earlier beginning.\<close>
definition perseveres :: "world_topic \<Rightarrow> real \<Rightarrow> bool" where
  "perseveres x t \<longleftrightarrow> (\<exists>u<t. \<forall>v. u \<le> v \<longrightarrow> v \<le> t \<longrightarrow> exists_here (world_at_time v) x)"

theorem fruit_perseveres_iff: "perseveres Fruit t \<longleftrightarrow> 0 < t"
proof
  assume "perseveres Fruit t"
  then obtain u where lt: "u < t" and interval: "\<And>v. u \<le> v \<Longrightarrow> v \<le> t \<Longrightarrow> exists_here (world_at_time v) Fruit"
    unfolding perseveres_def by blast
  have "0 \<le> u" using interval[of u] lt by (simp add: world_at_time_def)
  with lt show "0 < t" by simp
next
  assume "0 < t"
  moreover have "\<forall>v. 0 \<le> v \<longrightarrow> v \<le> t \<longrightarrow> exists_here (world_at_time v) Fruit"
    by (simp add: world_at_time_def sample_world_def)
  ultimately show "perseveres Fruit t" unfolding perseveres_def by blast
qed

text \<open>XXI.2 §§8–11 and XXI.3 §§2–6. Loss of the generator as a present
  source distinguishes conservation in this case. The formal term remains.\<close>
theorem generation_and_later_conservation:
  assumes later: "0 < t" and made: "from_tree production"
    and kept: "occurs conservation t \<and> exercise_term conservation = Fruit"
  shows "production \<noteq> conservation \<and> exercise_term production = exercise_term conservation \<and>
    proceeds_from production First \<and> proceeds_from conservation First \<and> \<not> proceeds_from conservation Tree \<and>
    exists_here (world_at_time t) Fruit \<and> depends_on (world_at_time t) Fruit First \<and>
    \<not> depends_on (world_at_time t) Fruit Tree \<and> \<not> perseveres Fruit 0 \<and> perseveres Fruit t"
proof -
  have stopped: "\<not> proceeds_from conservation Tree" using later kept
    by (auto simp: proceeds_from_def)
  have distinct: "production \<noteq> conservation" using stopped made unfolding from_tree_def by blast
  show ?thesis using distinct stopped made kept later
    by (auto simp: from_tree_def proceeds_from_def world_at_time_def sample_world_def fruit_perseveres_iff)
qed

theorem fruit_generation_witness:
  "\<exists>a p. from_tree a \<and> received_in_fruit_matter p \<and> a = p \<and> proceeds_from a First"
proof -
  have active: "from_tree Generate_Fruit" by (simp add: from_tree_def proceeds_from_def)
  have received: "received_in_fruit_matter Generate_Fruit" by (simp add: received_in_fruit_matter_def)
  show ?thesis using active received active_passive_and_concurrent[OF active received] by blast
qed

end
