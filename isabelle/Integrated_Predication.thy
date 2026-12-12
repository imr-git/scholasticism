theory Integrated_Predication
  imports Integrated_System Foundations03 Foundations05 Foundations06 Foundations07 Foundations09 Foundations11
begin

datatype ('a,'k) description = Individual 'a | Specific 'k

fun exemplifies where
  "exemplifies W K (Individual y) x = (exists_here W x \<and> x = y)"
| "exemplifies W K (Specific k) x = (exists_here W x \<and> K x k)"

text \<open>V.1, VI.5. Numerical identity and predicability in common on the
  same actual beings. The two trees coexist in the second circumstance.\<close>
theorem common_predication:
  assumes ax: "exists_here W x" and ay: "exists_here W y" and diff: "x \<noteq> y" and kx: "K x k" and ky: "K y k"
  shows "(\<exists>d. exemplifies W K d x \<and> exemplifies W K d y) \<and>
         \<not> (\<exists>z. exemplifies W K (Individual z) x \<and> exemplifies W K (Individual z) y)"
proof -
  let ?same = "\<lambda>p q. exists_here W p \<and> exists_here W q \<and> K p k \<and> K q k"
  have shared: "\<exists>d. exemplifies W K d x \<and> exemplifies W K d y"
    by (rule universal_from_real_similarity[where humanity="Specific k" and resembles="?same"
      and abstractsAs="\<lambda>p d. exemplifies W K d p"]) (use ax ay kx ky in auto)
  let ?realized = "\<lambda>z t. exemplifies W K (Individual z) t"
  have individual: "\<forall>z. exists_here W z \<longrightarrow> (\<exists>t. ?realized z t \<and> (\<forall>b. ?realized z b \<longrightarrow> b = t))"
    by (rule immediate_existence_is_individual) auto
  have "\<not> (\<exists>z. ?realized z x \<and> ?realized z y)"
  proof
    assume "\<exists>z. ?realized z x \<and> ?realized z y"
    then obtain z where xz: "?realized z x" and yz: "?realized z y" by blast
    have "exists_here W z" using xz by auto
    then obtain t where "\<forall>b. ?realized z b \<longrightarrow> b = t" using individual by blast
    with xz yz diff show False by metis
  qed
  with shared show ?thesis by blast
qed

definition tree_kind :: "world_topic \<Rightarrow> unit \<Rightarrow> bool" where
  "tree_kind x k \<longleftrightarrow> x = Tree \<or> x = Possible_Tree"

theorem two_trees_one_kind:
  "(\<exists>d. exemplifies with_second_tree tree_kind d Tree \<and> exemplifies with_second_tree tree_kind d Possible_Tree) \<and>
   \<not> (\<exists>z. exemplifies with_second_tree tree_kind (Individual z) Tree \<and>
          exemplifies with_second_tree tree_kind (Individual z) Possible_Tree)"
  by (rule common_predication[where k="()"]) (simp_all add: tree_kind_def with_second_tree_def sample_world_def)

datatype stance = Affirm | Deny | Entertain

definition asserts where "asserts s \<longleftrightarrow> s \<noteq> Entertain"
fun agrees where "agrees p Affirm = p" | "agrees p Deny = (\<not> p)" | "agrees p Entertain = True"
definition judges_truly where "judges_truly p s \<longleftrightarrow> asserts s \<and> agrees p s"
definition judges_falsely where "judges_falsely p s \<longleftrightarrow> asserts s \<and> \<not> agrees p s"

theorem judgment_of_absent:
  assumes "\<not> p"
  shows "judges_truly p Deny \<and> judges_falsely p Affirm \<and> \<not> judges_falsely p Entertain"
proof -
  have aff: "judges_truly p Affirm \<longleftrightarrow> p" and neg: "judges_truly p Deny \<longleftrightarrow> \<not> p"
    by (simp_all add: judges_truly_def asserts_def)
  note opposed = truth_of_composition_and_division[where stateObtains=id and content=p
    and affirms=Affirm and denies=Deny and trueJudgment="judges_truly p"]
  have error: "judges_falsely p Affirm \<and> \<not> judges_falsely p Entertain"
    by (rule falsity_in_judgment[where asserts=asserts and agrees="agrees p"])
       (use assms in \<open>simp_all add: judges_falsely_def asserts_def\<close>)
  from error opposed aff neg assms show ?thesis by simp
qed

datatype attrib = At_One | At_True | At_Good
fun attribution where
  "attribution W A At_One x = actually_undivided W A x"
| "attribution W A At_True x = actually_exists_and_is_representable W A x"
| "attribution W A At_Good x = has_fitting_feature A x"

theorem (in attribute_laws) attributes_distinct_and_convertible:
  "(At_One \<noteq> At_True \<and> At_One \<noteq> At_Good \<and> At_True \<noteq> At_Good) \<and>
    (\<forall>k x. attribution W A k x \<longleftrightarrow> exists_here W x)"
proof -
  have distinct: "At_One \<noteq> At_True \<and> At_One \<noteq> At_Good \<and> At_True \<noteq> At_Good"
    by (rule three_formally_distinct_properties[where connotesIntellect="\<lambda>k. k = At_True"
      and connotesAppetite="\<lambda>k. k = At_Good"]) simp_all
  have "attribution W A k x \<longleftrightarrow> exists_here W x" for k x
    using actual_attributes[of x] by (cases k) auto
  with distinct show ?thesis by blast
qed

theorem (in metaphysical_system) evil_and_actual_goodness:
  assumes intentional_case: "is_thought_construct W p" and loss: "evil p" and intact: "\<not> evil (w_god W)"
  shows "\<not> (\<forall>x. can_exist W x \<longrightarrow> evil x) \<and> \<not> (\<forall>x. evil x \<longrightarrow> can_exist W x) \<and>
    has_fitting_feature A (w_god W) \<and> \<not> has_fitting_feature A p"
proof -
  have nonreal: "\<not> can_exist W p" using intentional intentional_case by blast
  have "\<not> (\<forall>x. can_exist W x \<longrightarrow> evil x) \<and> \<not> (\<forall>x. evil x \<longrightarrow> can_exist W x)"
    by (rule evil_is_not_a_transcendental[where intact="w_god W" and privation=p])
       (use first_actual scope.actual_has_essence intact nonreal loss in blast)+
  with nonreal first_actual scope.actual_has_essence attr.actual_attributes show ?thesis by blast
qed

fun quantity_circumstance where
  "quantity_circumstance False = sample_world" | "quantity_circumstance True = separated_quantity"

theorem separated_mode_of_inherence:
  "(\<lambda>t. exists_here (quantity_circumstance t) Size) \<noteq> (\<lambda>t. is_borne_by (quantity_circumstance t) Size Tree) \<and>
   \<not> (\<exists>t. is_borne_by (quantity_circumstance t) Size Tree \<and> \<not> exists_here (quantity_circumstance t) Size)"
proof -
  let ?actual = "\<lambda>t. exists_here (quantity_circumstance t) Size"
  let ?inheres = "\<lambda>t. is_borne_by (quantity_circumstance t) Size Tree"
  have separation: "?actual True \<and> \<not> ?inheres True"
    by (simp add: separated_quantity_def sample_world_def)
  have required: "\<forall>t. ?inheres t \<longrightarrow> ?actual t"
    by (simp add: all_bool_eq separated_quantity_def sample_world_def)
  show ?thesis using signs_of_distinction[where occurs="\<lambda>(description :: bool \<Rightarrow> bool) t. description t"
      and bearer="?actual" and mode="?inheres" and alone=True, OF separation required] .
qed

theorem possible_tree_judgments:
  "judges_truly (exists_here sample_world Possible_Tree) Deny \<and>
   judges_falsely (exists_here sample_world Possible_Tree) Affirm \<and>
   \<not> judges_falsely (exists_here sample_world Possible_Tree) Entertain \<and>
   judges_truly (can_exist sample_world Possible_Tree) Affirm"
  using possible_tree_before_production judgment_of_absent[of "exists_here sample_world Possible_Tree"]
  unfolding world_potential_def judges_truly_def asserts_def by auto

end
