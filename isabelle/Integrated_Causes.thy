theory Integrated_Causes
  imports Integrated_World CausesXII CausesXVII Substances29
begin

text \<open>XII.2. Dependence is a relation between a recipient and a source of its existence. These
  premises relate it to the four roles a source can occupy.\<close>
locale world_communication =
  fixes W :: "'a suarez_world" and principle gives :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes characterizes: "proper_cause W x y \<longleftrightarrow> principle x y \<and> gives x y"
    and reception: "depends_on W y x \<longleftrightarrow> gives x y"
    and origin: "gives x y \<Longrightarrow> principle x y"
begin

lemma proper_cause_iff_received_dependence: "proper_cause W x y \<longleftrightarrow> depends_on W y x"
  by (rule dm_12_02_communication_and_dependence[where principleOf=principle
      and communicatesBeingPerSe=gives and receivesDistinctBeingFrom="\<lambda>y x. gives x y"])
     (auto simp: characterizes reception intro: origin)

end

lemma efficient_is_proper:
  assumes "produces W x y"
  shows "proper_cause W x y"
proof -
  have "proper_cause W x y \<longleftrightarrow>
    (materially_supports W x y \<or> gives_form_to W x y) \<or> produces W x y \<or> is_end_for W x y"
    by (rule dm_12_03_four_causal_roles[where intrinsic="\<lambda>x y. materially_supports W x y \<or> gives_form_to W x y"
      and extrinsic="\<lambda>x y. produces W x y \<or> is_end_for W x y"]) (simp_all add: proper_cause_def)
  with assms show ?thesis by blast
qed

text \<open>XVII.1. An exercised action connects a producer to its effect.\<close>
locale world_actions = world_communication W principle gives
  for W :: "'a suarez_world" and principle gives +
  fixes src dst :: "'b \<Rightarrow> 'a" and occurs :: "'b \<Rightarrow> bool"
  assumes realizes: "produces W x e \<longleftrightarrow> (\<exists>a. occurs a \<and> src a = x \<and> dst a = e)"
begin

lemma producer_and_received_being:
  assumes "occurs a"
  shows "produces W (src a) (dst a) \<and> proper_cause W (src a) (dst a) \<and> depends_on W (dst a) (src a)"
  proof -
  from assms have eff: "produces W (src a) (dst a)" unfolding realizes by blast
  from efficient_is_proper[OF eff] eff show ?thesis
    using proper_cause_iff_received_dependence[of "src a" "dst a"] by blast
qed

end

text \<open>XVII.2. An agent that receives its being can still produce a
  proportionate effect as a principal cause in its own order.\<close>
lemma derived_principal_power:
  assumes "\<exists>g. produces W g a" "produces W a e" "proportionate a e"
  shows "(\<exists>g. produces W g a) \<and> (produces W a e \<and> proportionate a e) \<and>
    \<not> (produces W a e \<and> \<not> proportionate a e)"
  using dm_17_02_principal_and_instrumental[where principalAgent="\<lambda>x y. produces W x y \<and> proportionate x y"
    and reallyProduces="produces W" and proportionatePower=proportionate
    and strictInstrument="\<lambda>x y. produces W x y \<and> \<not> proportionate x y"
    and subordinateToFirst="\<lambda>x. \<exists>g. produces W g x" and a=a and e=e] assms by blast

abbreviation production_path where
  "production_path W \<equiv> rtranclp (produces W)"

definition world_unproduced where
  "world_unproduced W x \<longleftrightarrow> \<not> (\<exists>c. produces W c x)"

definition world_intermediate where
  "world_intermediate W x \<longleftrightarrow> (\<exists>c. produces W c x) \<and> (\<exists>e. produces W x e)"

definition common_ancestry where
  "common_ancestry W \<longleftrightarrow> (\<forall>x y. exists_here W x \<longrightarrow> exists_here W y \<longrightarrow> (\<exists>a. production_path W a x \<and> production_path W a y))"

text \<open>XXIX.1, paragraphs 26–29. These premises apply to the totality of an
  actual ancestral order. They distinguish dependence of the collection from
  the requirement that it should receive a contribution from outside itself.\<close>
locale totality_laws =
  fixes W :: "'a suarez_world" and dependent_collection :: "'a set \<Rightarrow> bool"
  assumes actual_producer: "produces W x e \<Longrightarrow> exists_here W x"
    and from_members: "S \<noteq> {} \<Longrightarrow> (\<And>x. x \<in> S \<Longrightarrow> exists_here W x) \<Longrightarrow>
      (\<And>x. x \<in> S \<Longrightarrow> \<exists>c. produces W c x) \<Longrightarrow> dependent_collection S"
    and external_source: "dependent_collection S \<Longrightarrow> \<exists>c x. c \<notin> S \<and> x \<in> S \<and> produces W c x"
begin

lemma first_source_for:
  assumes actual: "exists_here W e"
  shows "\<exists>g. exists_here W g \<and> world_unproduced W g \<and> production_path W g e"
proof -
  let ?group = "\<lambda>t. {x. exists_here W x \<and> production_path W x t}"
  let ?sources = "\<lambda>c t. \<exists>x\<in>?group t. produces W c x"
  have "\<exists>g. g \<in> ?group e \<and> \<not> (\<exists>c. produces W c g)"
  proof (rule the_totality_of_dependent_beings[where t=e and InTotality="\<lambda>x t. x \<in> ?group t"
        and DependentTotality="\<lambda>t. dependent_collection (?group t)" and CauseOfTotality="?sources"])
    show "\<exists>x. x \<in> ?group e" using actual by auto
    show "\<forall>x. (x \<in> ?group e) = (x \<in> ?group e)" by simp
    show "(\<exists>x. x \<in> ?group e) \<longrightarrow> (\<forall>x. x \<in> ?group e \<longrightarrow> (\<exists>c. produces W c x)) \<longrightarrow> dependent_collection (?group e)"
      by (intro impI from_members) auto
    show "dependent_collection (?group e) \<longrightarrow> (\<exists>c. ?sources c e \<and> c \<notin> ?group e)"
      using external_source[of "?group e"] by blast
    show "\<forall>c. ?sources c e \<longrightarrow> c \<in> ?group e"
      proof (intro allI impI)
      fix c
      assume "?sources c e"
      then obtain x where path: "production_path W x e" and edge: "produces W c x" by blast
      from actual_producer[OF edge] converse_rtranclp_into_rtranclp[OF edge path]
      show "c \<in> ?group e" by simp
    qed
  qed
  then show ?thesis unfolding world_unproduced_def by blast
qed

text \<open>XXIX.2. Common ancestry is an additional unity premise on this actual
  order. A reflexive and transitive path is finite and allows self-identity.\<close>
lemma one_source_in_order:
  assumes unified: "common_ancestry W" and inhabited: "\<exists>e. exists_here W e"
  shows "\<exists>g. exists_here W g \<and> world_unproduced W g \<and>
    (\<forall>x. exists_here W x \<longrightarrow> production_path W g x) \<and>
    (\<forall>x. exists_here W x \<longrightarrow> (world_unproduced W x \<longleftrightarrow> x = g))"
proof -
  obtain g where actual: "exists_here W g" and first: "world_unproduced W g"
    using inhabited by (meson first_source_for)
  have reaches: "production_path W g x" if hx: "exists_here W x" for x
  proof -
    obtain a where ag: "production_path W a g" and ax: "production_path W a x"
      using unified[unfolded common_ancestry_def, rule_format, OF actual hx] by blast
    from ag have "a = g \<or> (\<exists>c. produces W c g)" by (cases rule: rtranclp.cases) auto
    with first have "a = g" unfolding world_unproduced_def by blast
    with ax show ?thesis by simp
  qed
  have strict: "world_unproduced W x \<longleftrightarrow> \<not> (\<exists>a. tranclp (produces W) a x)" for x
    proof
    assume h: "world_unproduced W x"
    show "\<not> (\<exists>a. tranclp (produces W) a x)"
    proof
      assume "\<exists>a. tranclp (produces W) a x"
      then obtain a where "tranclp (produces W) a x" by blast
      then have "\<exists>c. produces W c x" by (cases rule: tranclp.cases) auto
      with h show False unfolding world_unproduced_def by blast
    qed
  next
    assume "\<not> (\<exists>a. tranclp (produces W) a x)"
    then show "world_unproduced W x" unfolding world_unproduced_def
      using tranclp.r_into_trancl[where r="produces W"] by blast
  qed
  have unique: "\<forall>x. exists_here W x \<longrightarrow> (\<not> (\<exists>a. tranclp (produces W) a x) \<longleftrightarrow> x = g)"
    by (rule one_source_of_the_ordered_universe[where BelongsToCreatedOrder="\<lambda>x. exists_here W x \<and> x \<noteq> g"])
       (use first strict in blast, blast,
        use reaches rtranclpD[where R="produces W"] in blast)
  from actual first reaches unique strict show ?thesis by blast
qed

lemma common_ancestry_iff_unique_source:
  assumes inhabited: "\<exists>x. exists_here W x"
  shows "common_ancestry W \<longleftrightarrow> (\<exists>!g. exists_here W g \<and> world_unproduced W g)"
proof
  assume "common_ancestry W"
  from one_source_in_order[OF this inhabited]
    show "\<exists>!g. exists_here W g \<and> world_unproduced W g" by blast
next
  assume "\<exists>!g. exists_here W g \<and> world_unproduced W g"
  then obtain g where unique: "\<And>r. exists_here W r \<Longrightarrow> world_unproduced W r \<Longrightarrow> r = g" by blast
  have "production_path W g x" if "exists_here W x" for x
    using first_source_for[OF that] unique by blast
  then show "common_ancestry W" unfolding common_ancestry_def by blast
qed

end

text \<open>Fix the production graph and the actual entities. The XXIX.1 collection
  predicate admits an interpretation exactly when the unproduced sources reach all actual entities.\<close>
lemma totality_laws_iff_source_reachability:
  assumes actual_producer: "\<And>c x. produces W c x \<Longrightarrow> exists_here W c"
  shows "(\<exists>D. totality_laws W D) \<longleftrightarrow>
    (\<forall>x. exists_here W x \<longrightarrow> (\<exists>r. exists_here W r \<and> world_unproduced W r \<and> production_path W r x))"
proof
  assume "\<exists>D. totality_laws W D"
  then obtain D where laws: "totality_laws W D" by blast
  interpret order: totality_laws W D by (rule laws)
  show "\<forall>x. exists_here W x \<longrightarrow> (\<exists>r. exists_here W r \<and> world_unproduced W r \<and> production_path W r x)"
    using order.first_source_for by blast
next
  assume reached: "\<forall>x. exists_here W x \<longrightarrow> (\<exists>r. exists_here W r \<and> world_unproduced W r \<and> production_path W r x)"
  let ?crossing = "\<lambda>S. \<exists>c x. c \<notin> S \<and> x \<in> S \<and> produces W c x"
  show "\<exists>D. totality_laws W D"
  proof (rule exI[of _ ?crossing], unfold_locales)
    fix c x assume "produces W c x"
    then show "exists_here W c" by (rule actual_producer)
  next
    fix S
    assume nonempty: "S \<noteq> {}" and actual: "\<And>x. x \<in> S \<Longrightarrow> exists_here W x"
      and produced: "\<And>x. x \<in> S \<Longrightarrow> \<exists>c. produces W c x"
    obtain x where member: "x \<in> S" using nonempty by blast
    obtain r where root: "world_unproduced W r" and path: "production_path W r x"
      using reached actual[OF member] by blast
    have outside: "r \<notin> S" using root produced unfolding world_unproduced_def by blast
    from path have "x \<in> S \<longrightarrow> ?crossing S"
      by (induction rule: rtranclp_induct) (use outside in blast)+
    with member show "?crossing S" by blast
  next
    fix S assume "?crossing S" then show "?crossing S" .
  qed
qed

lemma source_reaches_of_common:
  assumes common: "common_ancestry W" and actual: "exists_here W g"
    and root: "world_unproduced W g" and target: "exists_here W x"
  shows "production_path W g x"
proof -
  obtain a where ag: "production_path W a g" and ax: "production_path W a x"
    using common actual target unfolding common_ancestry_def by blast
  from ag have "a = g \<or> (\<exists>c. produces W c g)" by (cases rule: rtranclp.cases) auto
  with root ax show ?thesis unfolding world_unproduced_def by blast
qed

lemma collection_of_common_source:
  assumes producer: "\<And>c x. produces W c x \<Longrightarrow> exists_here W c"
    and common: "common_ancestry W" and actual: "exists_here W g" and root: "world_unproduced W g"
  shows "totality_laws W (\<lambda>S. \<exists>c x. c \<notin> S \<and> x \<in> S \<and> produces W c x)"
proof
  fix c x assume "produces W c x" then show "exists_here W c" by (rule producer)
next
  fix S assume "S \<noteq> {}" and present: "\<And>x. x \<in> S \<Longrightarrow> exists_here W x"
    and produced: "\<And>x. x \<in> S \<Longrightarrow> \<exists>c. produces W c x"
  then obtain x where member: "x \<in> S" by blast
  have outside: "g \<notin> S" using root produced unfolding world_unproduced_def by blast
  from source_reaches_of_common[OF common actual root present[OF member]]
  have "x \<in> S \<longrightarrow> (\<exists>c y. c \<notin> S \<and> y \<in> S \<and> produces W c y)"
    by (induction rule: rtranclp_induct) (use outside in blast)+
  with member show "\<exists>c x. c \<notin> S \<and> x \<in> S \<and> produces W c x" by blast
qed simp

lemma (in totality_laws) collection_in_closed_domain:
  assumes closed: "\<And>c x. x \<in> D \<Longrightarrow> produces W c x \<Longrightarrow> c \<in> D"
    and sub: "S \<subseteq> D" and nonempty: "S \<noteq> {}"
    and actual: "\<And>x. x \<in> S \<Longrightarrow> exists_here W x"
    and produced: "\<And>x. x \<in> S \<Longrightarrow> \<exists>c\<in>D. produces W c x"
  shows "\<exists>c\<in>D. \<exists>x\<in>S. c \<notin> S \<and> produces W c x"
proof -
  have has_producer: "\<exists>c. produces W c x" if "x \<in> S" for x
    using produced[OF that] by blast
  from external_source[OF from_members[OF nonempty actual has_producer]] obtain c x where
    outside: "c \<notin> S" and member: "x \<in> S" and edge: "produces W c x" by blast
  have "x \<in> D" using member sub by blast
  from closed[OF this edge] outside member edge show ?thesis by blast
qed

lemma path_iff_direct_from:
  assumes extend: "\<And>x y. produces W r x \<Longrightarrow> produces W x y \<Longrightarrow> produces W r y"
  shows "production_path W r x \<longleftrightarrow> r = x \<or> produces W r x"
proof
  assume "production_path W r x"
  then show "r = x \<or> produces W r x" by (induction rule: rtranclp_induct) (auto intro: extend)
next
  assume "r = x \<or> produces W r x" then show "production_path W r x" by (auto intro: r_into_rtranclp)
qed

text \<open>If a production edge already includes indirect production, finite reachability
  in the collection theorem can be expressed by equality or a single edge.\<close>
lemma production_path_in_transitive_order:
  assumes transitive: "\<And>a b c. produces W a b \<Longrightarrow> produces W b c \<Longrightarrow> produces W a c"
  shows "production_path W a b \<longleftrightarrow> a = b \<or> produces W a b"
proof
  assume "production_path W a b"
  then show "a = b \<or> produces W a b"
    by (induction rule: rtranclp_induct) (auto intro: transitive)
next
  assume "a = b \<or> produces W a b"
  then show "production_path W a b" by (auto intro: r_into_rtranclp)
qed

interpretation sample_communication: world_communication sample_world "proper_cause sample_world"
    "\<lambda>x y. depends_on sample_world y x"
  by unfold_locales (auto simp: proper_cause_def sample_world_def)

datatype production_event = First_Tree | First_Fruit | First_Size | Tree_Fruit

fun sample_source where
  "sample_source First_Tree = First" | "sample_source First_Fruit = First"
| "sample_source First_Size = First" | "sample_source Tree_Fruit = Tree"

fun sample_effect where
  "sample_effect First_Tree = Tree" | "sample_effect First_Fruit = Fruit"
| "sample_effect First_Size = Size" | "sample_effect Tree_Fruit = Fruit"

interpretation sample_actions: world_actions sample_world "proper_cause sample_world"
    "\<lambda>x y. depends_on sample_world y x" sample_source sample_effect "\<lambda>_. True"
proof
  fix x e
  have possibilities: "(\<exists>a. P a) \<longleftrightarrow> P First_Tree \<or> P First_Fruit \<or> P First_Size \<or> P Tree_Fruit"
    for P :: "production_event \<Rightarrow> bool" using production_event.exhaust by metis
  show "produces sample_world x e \<longleftrightarrow> (\<exists>a. True \<and> sample_source a = x \<and> sample_effect a = e)"
    unfolding possibilities by (auto simp: sample_world_def)

qed

lemma sample_first_unproduced: "world_unproduced sample_world First"
  by (simp add: sample_world_def world_unproduced_def)

lemma sample_first_produces: "exists_here sample_world x \<Longrightarrow> x \<noteq> First \<Longrightarrow> produces sample_world First x"
  by (auto simp: sample_world_def)

definition sample_dependent_collection where
  "sample_dependent_collection S \<longleftrightarrow> S \<noteq> {} \<and> (\<forall>x\<in>S. exists_here sample_world x) \<and> First \<notin> S"

interpretation sample_order: totality_laws sample_world sample_dependent_collection
proof
  fix x e
  show "produces sample_world x e \<Longrightarrow> exists_here sample_world x"
    by (auto simp: sample_world_def)
next
  fix S
  assume "S \<noteq> {}" "\<And>x. x \<in> S \<Longrightarrow> exists_here sample_world x" "\<And>x. x \<in> S \<Longrightarrow> \<exists>c. produces sample_world c x"
  with sample_first_unproduced show "sample_dependent_collection S"
    unfolding sample_dependent_collection_def world_unproduced_def by blast
next
  fix S
  assume "sample_dependent_collection S"
  then show "\<exists>c x. c \<notin> S \<and> x \<in> S \<and> produces sample_world c x"
    unfolding sample_dependent_collection_def using sample_first_produces by blast
qed

lemma sample_common_ancestry: "common_ancestry sample_world"
proof -
  have "production_path sample_world First x" if "exists_here sample_world x" for x
    using that sample_first_produces by (cases "x = First") auto
  then show ?thesis unfolding common_ancestry_def by blast
qed

lemma sample_first_source_and_intermediate:
  "world_unproduced sample_world First \<and> (\<forall>x. exists_here sample_world x \<longrightarrow> production_path sample_world First x) \<and>
   world_intermediate sample_world Tree \<and> produces sample_world Tree Fruit \<and> depends_on sample_world Fruit Tree"
proof -
  have actual: "exists_here sample_world First" by (simp add: sample_world_def)
  obtain g where reaches: "\<forall>x. exists_here sample_world x \<longrightarrow> production_path sample_world g x"
    and unique: "\<forall>x. exists_here sample_world x \<longrightarrow> (world_unproduced sample_world x \<longleftrightarrow> x = g)"
    using sample_order.one_source_in_order[OF sample_common_ancestry exI[of "exists_here sample_world" First, OF actual]] by blast
  from sample_first_unproduced unique actual have "g = First" by blast
  moreover have action: "produces sample_world Tree Fruit \<and> depends_on sample_world Fruit Tree"
    using sample_actions.producer_and_received_being[of Tree_Fruit] by simp
  moreover have "world_intermediate sample_world Tree"
    unfolding world_intermediate_def by (auto simp: sample_world_def)
  ultimately show ?thesis using sample_first_unproduced reaches by blast
qed

text \<open>In this interpretation of the causal premises the actuals form two
  productive pairs. Both orders satisfy the collection premises of XXIX.1.\<close>
definition separate_orders where
  "separate_orders = sample_world\<lparr>
    w_efficient := \<lambda>x e. (x = First \<and> e = Fruit) \<or> (x = Tree \<and> e = Size),
    w_depends := \<lambda>e x. (x = First \<and> e = Fruit) \<or> (x = Tree \<and> e = Size)\<rparr>"

lemma separate_roots: "world_unproduced separate_orders First" "world_unproduced separate_orders Tree"
  by (simp_all add: world_unproduced_def separate_orders_def)

definition separate_dependent_collection where
  "separate_dependent_collection S \<longleftrightarrow> S \<noteq> {} \<and> (\<forall>x\<in>S. exists_here separate_orders x) \<and> First \<notin> S \<and> Tree \<notin> S"

interpretation separate_order: totality_laws separate_orders separate_dependent_collection
proof
  fix x e
  show "produces separate_orders x e \<Longrightarrow> exists_here separate_orders x"
    by (auto simp: separate_orders_def sample_world_def)
next
  fix S
  assume "S \<noteq> {}" "\<And>x. x \<in> S \<Longrightarrow> exists_here separate_orders x" "\<And>x. x \<in> S \<Longrightarrow> \<exists>c. produces separate_orders c x"
  with separate_roots show "separate_dependent_collection S"
    unfolding separate_dependent_collection_def world_unproduced_def by blast
next
  fix S assume "separate_dependent_collection S"
  then obtain x where hx: "x \<in> S" "exists_here separate_orders x" "First \<notin> S" "Tree \<notin> S"
    unfolding separate_dependent_collection_def by blast
  then have "x = Fruit \<or> x = Size" by (auto simp: separate_orders_def sample_world_def)
  then show "\<exists>c x. c \<notin> S \<and> x \<in> S \<and> produces separate_orders c x"
    using hx by (auto simp: separate_orders_def)
qed

lemma path_preserves_component:
  assumes "production_path separate_orders x y"
  shows "(x = First \<or> x = Fruit) \<longleftrightarrow> (y = First \<or> y = Fruit)"
  using assms by (induction rule: rtranclp_induct) (auto simp: separate_orders_def)

lemma separate_orders_counterexample:
  "world_unproduced separate_orders First \<and> world_unproduced separate_orders Tree \<and>
   produces separate_orders First Fruit \<and> produces separate_orders Tree Size \<and>
   \<not> production_path separate_orders First Size \<and> \<not> production_path separate_orders Tree Fruit \<and>
   \<not> common_ancestry separate_orders \<and>
   \<not> (\<exists>g. \<forall>x. exists_here separate_orders x \<longrightarrow> (world_unproduced separate_orders x \<longleftrightarrow> x = g))"
proof -
  have actual: "exists_here separate_orders First" "exists_here separate_orders Tree"
    by (simp_all add: separate_orders_def sample_world_def)
  have no_cross: "\<not> production_path separate_orders First Size" "\<not> production_path separate_orders Tree Fruit"
    using path_preserves_component[of First Size] path_preserves_component[of Tree Fruit] by auto
  have split: "\<not> common_ancestry separate_orders"
  proof
    assume "common_ancestry separate_orders"
    from this[unfolded common_ancestry_def, rule_format, OF actual]
    obtain a where "production_path separate_orders a First" "production_path separate_orders a Tree" by blast
    from path_preserves_component[OF this(1)] path_preserves_component[OF this(2)] show False by auto
  qed
  have multiple: "\<not> (\<exists>g. \<forall>x. exists_here separate_orders x \<longrightarrow> (world_unproduced separate_orders x \<longleftrightarrow> x = g))"
    using actual separate_roots world_topic.distinct by blast
  from separate_roots split multiple no_cross show ?thesis by (simp add: separate_orders_def)
qed

end
