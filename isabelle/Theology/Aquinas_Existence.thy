theory Aquinas_Existence
  imports Main
begin

lemma evidence_in_itself_and_for_us:
  assumes "\<And>t. essential t t" "subject = predicate" "\<not> understood subject"
  shows "essential subject predicate \<and> \<not> (essential subject predicate \<and> understood subject \<and> understood predicate)"
  using assms by auto

lemma proper_cause_from_effect:
  assumes "exists_now effect" "exists_now effect \<Longrightarrow> \<exists>c. causes c effect"
    "\<And>c. causes c effect \<Longrightarrow> exists_now c" "\<And>c. causes c effect \<Longrightarrow> proper c"
  shows "\<exists>c. exists_now c \<and> proper c"
  using assms by blast

definition in_series :: "('a \<Rightarrow> 'a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "in_series R a b \<longleftrightarrow> (\<forall>S. S b \<longrightarrow> (\<forall>p c. R p c \<longrightarrow> S c \<longrightarrow> S p) \<longrightarrow> S a)"

lemma series_has_first:
  assumes "wfP R"
  shows "\<exists>r. in_series R r x \<and> \<not> (\<exists>p. R p r)"
  using assms
proof (induction x rule: wfP_induct_rule)
  case (less x)
  show ?case
  proof (cases "\<exists>p. R p x")
    case True
    then obtain p where px: "R p x" by blast
    from less.IH[OF px] obtain r where rp: "in_series R r p" and first: "\<not> (\<exists>a. R a r)" by blast
    have "in_series R r x" using rp px unfolding in_series_def by blast
    with first show ?thesis by blast
  next
    case False
    moreover have "in_series R x x" unfolding in_series_def by blast
    ultimately show ?thesis by blast
  qed
qed

lemma no_self_actualization:
  assumes "\<And>m x f. moves m x f \<Longrightarrow> actual m f \<and> potential x f"
    "\<And>x f. actual x f \<Longrightarrow> \<not> potential x f"
  shows "\<forall>x f. \<not> moves x x f"
  using assms by blast

lemma first_way:
  assumes motion: "\<exists>m. moves m changed" and order: "wfP moves"
  shows "\<exists>r. (\<exists>y. moves r y) \<and> in_series moves r changed \<and> \<not> (\<exists>p. moves p r)"
proof -
  from motion obtain m where initial: "moves m changed" by blast
  from series_has_first[OF order, of m] obtain r where
    chain: "in_series moves r m" and first: "\<not> (\<exists>p. moves p r)" by blast
  have lift: "\<And>S. S m \<Longrightarrow> (\<And>p c. moves p c \<Longrightarrow> S c \<Longrightarrow> S p) \<Longrightarrow> S r"
    using chain unfolding in_series_def by blast
  have active: "\<exists>y. moves r y" by (rule lift[of \<open>\<lambda>x. \<exists>y. moves x y\<close>]; use initial in blast)
  have "in_series moves r changed" using chain initial unfolding in_series_def by blast
  with active first show ?thesis by blast
qed

lemma second_way:
  assumes observed: "\<exists>c. causes c effect" and priority: "\<And>c x. causes c x \<Longrightarrow> prior c x"
    and irreflexive: "\<And>x. \<not> prior x x" and order: "wfP causes"
  shows "(\<forall>x. \<not> causes x x) \<and>
    (\<exists>r. (\<exists>y. causes r y) \<and> in_series causes r effect \<and> \<not> (\<exists>p. causes p r))"
  using first_way[OF observed order] priority irreflexive by blast

lemma third_way:
  assumes present: "\<exists>x. exists_at x now"
    and lapse: "(\<forall>x. contingent x) \<Longrightarrow> \<exists>t. past t \<and> (\<forall>x. \<not> exists_at x t)"
    and persistence: "\<And>t. past t \<Longrightarrow> (\<forall>x. \<not> exists_at x t) \<Longrightarrow> \<forall>x. \<not> exists_at x now"
    and lender: "\<And>p x. lends p x \<Longrightarrow> \<not> contingent p" and order: "wfP lends"
  shows "\<exists>r. \<not> contingent r \<and> \<not> (\<exists>p. lends p r)"
proof -
  have "\<exists>n. \<not> contingent n" using present lapse persistence by blast
  then obtain n where nec: "\<not> contingent n" by blast
  from series_has_first[OF order, of n] obtain r where
    chain: "in_series lends r n" and first: "\<not> (\<exists>p. lends p r)" by blast
  have lift: "\<And>S. S n \<Longrightarrow> (\<And>p c. lends p c \<Longrightarrow> S c \<Longrightarrow> S p) \<Longrightarrow> S r"
    using chain unfolding in_series_def by blast
  have "\<not> contingent r" by (rule lift[of \<open>\<lambda>x. \<not> contingent x\<close>]; use nec lender in blast)
  with first show ?thesis by blast
qed

lemma fourth_way:
  assumes "\<exists>a b f. more a b f"
    "\<And>a b f. more a b f \<Longrightarrow> \<exists>m. \<forall>x k. perfect x k \<longrightarrow> exceeds m x k"
    "\<And>m x k. exceeds m x k \<Longrightarrow> perfect x k \<Longrightarrow> imparts m x k"
  shows "\<exists>m. \<forall>x k. perfect x k \<longrightarrow> exceeds m x k \<and> imparts m x k"
  using assms by blast

lemma fifth_way:
  assumes "\<not> knows whole" "regular whole" "\<And>x. regular x \<Longrightarrow> purposive x"
    "\<And>x. \<not> knows x \<Longrightarrow> purposive x \<Longrightarrow> \<exists>d. knows d \<and> directs d x"
    "\<And>x. natural x \<Longrightarrow> member_of x whole"
    "\<And>d x. directs d whole \<Longrightarrow> member_of x whole \<Longrightarrow> directs d x"
  shows "\<exists>d. knows d \<and> (\<forall>x. natural x \<longrightarrow> directs d x)"
  using assms by blast

end
