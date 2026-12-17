theory Core_Consequences_Middle
  imports Metaphysics
begin

context world_basis
begin

lemma core_actual_witness_and_collection:
  "(\<exists>x. exists_here W x \<and> can_exist W x) \<and> common_ancestry W \<and>
   (\<forall>S. S \<noteq> {} \<longrightarrow> (\<forall>x\<in>S. exists_here W x) \<longrightarrow>
      (\<forall>x\<in>S. \<exists>c. produces W c x) \<longrightarrow>
      (\<exists>c x. c \<notin> S \<and> x \<in> S \<and> produces W c x))"
proof -
  have crossing: "\<exists>c x. c \<notin> S \<and> x \<in> S \<and> produces W c x" if
    "S \<noteq> {}" "\<forall>x\<in>S. exists_here W x" "\<forall>x\<in>S. \<exists>c. produces W c x" for S
    using expansion.order.external_source[OF expansion.order.from_members[OF that(1)]]
      that(2,3) by blast
  from source_actual actual_real[OF source_actual] ancestry crossing show ?thesis by blast
qed

lemma core_identifies_direct_unproduced_producer:
  assumes "\<exists>c. produces W c x \<and> world_unproduced W c"
  shows "produces W (w_god W) x"
proof -
  from assms obtain c where edge: "produces W c x" and root: "world_unproduced W c" by blast
  from expansion.source_identification endpoints[OF edge] root have "c = w_god W" by blast
  with edge show ?thesis by simp
qed

lemma core_closed_domain_source:
  assumes nonempty: "D \<noteq> {}" and actual: "\<And>x. x \<in> D \<Longrightarrow> exists_here W x"
    and closed: "\<And>c x. x \<in> D \<Longrightarrow> produces W c x \<Longrightarrow> c \<in> D"
  shows "w_god W \<in> D \<and> (\<forall>x\<in>D. (\<not>(\<exists>c\<in>D. produces W c x)) \<longleftrightarrow> x = w_god W)"
proof -
  from nonempty obtain a where member: "a \<in> D" by blast
  from expansion.source_identification actual[OF member] have path: "production_path W (w_god W) a" by blast
  from path have "a \<in> D \<longrightarrow> w_god W \<in> D"
    by (induction rule: rtranclp_induct) (use closed in blast)+
  with member have "w_god W \<in> D" by blast
  moreover have "\<And>x. x \<in> D \<Longrightarrow> ((\<not> (\<exists>c\<in>D. produces W c x)) \<longleftrightarrow> world_unproduced W x)"
    unfolding world_unproduced_def using closed by blast
  ultimately show ?thesis using actual expansion.source_identification by blast
qed

lemma core_collection_inside_observable_domain:
  assumes closed: "\<And>c x. x \<in> D \<Longrightarrow> produces W c x \<Longrightarrow> c \<in> D"
    and sub: "S \<subseteq> D" and nonempty: "S \<noteq> {}" and actual: "\<And>x. x \<in> S \<Longrightarrow> exists_here W x"
    and produced: "\<And>x. x \<in> S \<Longrightarrow> \<exists>c\<in>D. produces W c x"
  shows "\<exists>c\<in>D. \<exists>x\<in>S. c \<notin> S \<and> produces W c x"
  by (rule expansion.order.collection_in_closed_domain[OF assms])

lemma core_unproduced_producible_case:
  assumes possible: "w_producible W x" and root: "world_unproduced W x"
  shows "(\<not> exists_here W x) \<and> can_exist W x \<and> conceived_as_possible W x"
proof -
  have "x \<noteq> w_god W" using possible source_unproducible by blast
  then have "\<not> exists_here W x" using expansion.source_identification root by blast
  then show ?thesis using producible_real[OF possible] intelligibility[OF possible] by blast
qed

end

lemma actuality_from_perfection_hypotheses:
  assumes power: "\<And>p. positive p \<Longrightarrow> confers g p"
    and adequacy: "\<And>p. confers g p \<Longrightarrow> formally g p \<or> eminently g p"
    and missing: "unfulfilled \<Longrightarrow> \<exists>p. positive p \<and> \<not>(formally g p \<or> eminently g p)"
  shows "\<not> unfulfilled"
  using assms by blast

lemma unlimited_from_earlier_bounds:
  assumes "bounded \<Longrightarrow> (\<exists>x. giver x) \<or> (\<exists>x. recipient x)"
    and "\<And>x. giver x \<Longrightarrow> gives_existence x" and "\<And>x. \<not> gives_existence x" and "\<And>x. \<not> recipient x"
  shows "\<not> bounded"
  using assms by blast

lemma divine_intelligibility_of_producible:
  assumes "\<And>x. producible x \<Longrightarrow> realizable x" and "\<And>x. realizable x \<Longrightarrow> coherent x"
    and "\<And>x. coherent x \<Longrightarrow> within_divine_power x" and "\<And>x. within_divine_power x \<Longrightarrow> known_to_God x"
  shows "\<forall>x. producible x \<longrightarrow> known_to_God x"
  using assms by blast

lemma animality_from_essential_components:
  assumes "\<And>x. human x \<Longrightarrow> animal x \<and> specified_by_difference x"
  shows "\<forall>x. human x \<longrightarrow> animal x"
  using assms by blast

lemma power_for_coherent_determination:
  assumes "\<And>subject determination. coherent subject determination \<Longrightarrow> within_divine_power subject determination"
    and "coherent x d"
  shows "within_divine_power x d"
  by (rule assms(1)[OF assms(2)])

lemma substance_from_exhaustive_division:
  assumes "\<And>x. in_domain x \<Longrightarrow> substantial x \<or> accidental x"
    and "\<And>x. in_domain x \<Longrightarrow> accidental x \<longleftrightarrow> can_qualify x"
  shows "\<forall>x. in_domain x \<longrightarrow> \<not>can_qualify x \<longrightarrow> substantial x"
  using assms by blast

lemma (in world_basis) core_inherence_case:
  assumes "is_borne_by W f b"
  shows "can_exist W f \<and> can_exist W b \<and> \<not> w_substance W f \<and> depends_on W f b"
  using inherence[OF assms] actual_real contribution[of b f] unfolding proper_cause_def by blast

theorem personhood_irredundant_over_shared_world:
  fixes omitted :: personhood_clause
  shows "world_basis sample_world \<and> (\<exists>P S I U R T :: world_topic \<Rightarrow> bool.
    (\<forall>z. P z \<longrightarrow> exists_here sample_world z \<and> w_substance sample_world z \<and> (\<exists>c. produces sample_world c z)) \<and>
    (\<forall>cl. cl \<noteq> omitted \<longrightarrow> (\<forall>z. personhood_clause_holds cl P S I U R T z)) \<and>
    \<not>((P Tree \<longleftrightarrow> U Tree) \<and> (R Tree \<longleftrightarrow> P Tree \<and> T Tree)))"
proof -
  let ?P = "\<lambda>z::world_topic. z = Tree \<and> (omitted = Individual_Subsistence \<or> omitted = Incommunicability)"
  let ?S = "\<lambda>z::world_topic. z = Tree \<and> omitted = Incommunicability"
  let ?U = "\<lambda>z::world_topic. z = Tree \<and> omitted = Complete_Subject"
  let ?R = "\<lambda>z::world_topic. z = Tree \<and> omitted = Person_Criterion"
  let ?E = "\<lambda>_::world_topic. False"
  have tree: "exists_here sample_world Tree \<and> w_substance sample_world Tree \<and> produces sample_world First Tree"
    by (simp add: sample_world_def)
  have allowed: "\<forall>z. ?P z \<longrightarrow> exists_here sample_world z \<and> w_substance sample_world z \<and> (\<exists>c. produces sample_world c z)"
    using tree by blast
  have kept: "personhood_clause_holds cl ?P ?S ?E ?U ?R ?E z" if "cl \<noteq> omitted" for cl z
    using that by (cases cl; cases omitted; cases "z = Tree"; simp)
  have fails: "\<not>((?P Tree \<longleftrightarrow> ?U Tree) \<and> (?R Tree \<longleftrightarrow> ?P Tree \<and> ?E Tree))"
    by (cases omitted; simp)
  have model: "\<exists>P S I U R T :: world_topic \<Rightarrow> bool.
    (\<forall>z. P z \<longrightarrow> exists_here sample_world z \<and> w_substance sample_world z \<and> (\<exists>c. produces sample_world c z)) \<and>
    (\<forall>cl. cl \<noteq> omitted \<longrightarrow> (\<forall>z. personhood_clause_holds cl P S I U R T z)) \<and>
    \<not>((P Tree \<longleftrightarrow> U Tree) \<and> (R Tree \<longleftrightarrow> P Tree \<and> T Tree))"
    apply (rule exI[where x="?P"], rule exI[where x="?S"], rule exI[where x="?E"])
    apply (rule exI[where x="?U"], rule exI[where x="?R"], rule exI[where x="?E"])
    apply (rule conjI)
     apply (rule allowed)
    apply (rule conjI)
     apply (intro allI impI, rule kept, assumption)
    using fails by simp
  show ?thesis by (rule conjI[OF sample_system.world_basis_necessary model])
qed

lemma conservation_under_stagewise_earlier_premise:
  assumes "\<And>t x. creature x \<Longrightarrow> actual t x \<Longrightarrow> supported t x"
  shows "\<forall>t x. creature x \<longrightarrow> \<not> supported t x \<longrightarrow> \<not> actual t x"
  using assms by blast

lemma earlier_instrument_for_power_comparison:
  assumes "beyond property form"
  shows "(\<exists>instrument effect. beyond instrument effect) \<and>
    (\<forall>instrument effect. instrument = property \<longrightarrow> effect = form \<longrightarrow> beyond instrument effect)"
  using assms by blast

lemma (in world_basis) role_priority_from_earlier_dependence:
  assumes kind: "\<And>s r. gives_form_to W s r \<Longrightarrow> depends_on W r s \<Longrightarrow> prior_in_kind s r"
    and intention: "\<And>m a. is_end_for W m a \<Longrightarrow> depends_on W a m \<Longrightarrow> prior_in_intention m a"
  shows "(\<forall>s r. gives_form_to W s r \<longrightarrow> prior_in_kind s r) \<and>
    (\<forall>m a. is_end_for W m a \<longrightarrow> prior_in_intention m a)"
  using assms contribution unfolding proper_cause_def by blast

lemma soul_informing_requires_its_body:
  assumes "\<And>t. informs t \<Longrightarrow> united_to_its_matter t"
    and "\<And>t. informs t \<Longrightarrow> united_to_its_matter t \<Longrightarrow> body_exists t"
  shows "\<forall>t. informs t \<longrightarrow> united_to_its_matter t \<and> body_exists t"
  using assms by blast

lemma incarnation_requires_same_nature:
  assumes "exists_here' generic \<and> \<not> own_subsistence generic"
    and "sustains word humanity" and "generic = humanity"
  shows "exists_here' humanity \<and> sustains word humanity \<and> \<not> own_subsistence humanity"
  using assms by simp

lemma own_subsistence_presupposes_its_nature:
  assumes "mode_of m n" and "\<And>t m n. mode_of m n \<Longrightarrow> m \<noteq> n \<Longrightarrow> present t m \<Longrightarrow> present t n"
  shows "\<forall>t. present t m \<longrightarrow> present t n"
  using assms by (cases "m = n") auto

lemma coherent_spirit_from_admitted_witness:
  fixes admitted :: "'s \<Rightarrow> bool"
    and intellect immaterial created finite_perfection :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "\<exists>t x. admitted t \<and> intellect t x \<and> immaterial t x \<and> created t x"
    and "\<And>t x. intellect t x \<Longrightarrow> created t x \<Longrightarrow> finite_perfection t x"
  shows "\<exists>t x. admitted t \<and> intellect t x \<and> immaterial t x \<and> created t x \<and> finite_perfection t x"
  using assms by blast

end
