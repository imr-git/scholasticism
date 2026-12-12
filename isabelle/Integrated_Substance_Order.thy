theory Integrated_Substance_Order
  imports Integrated_Predication Substances32 Substances33 Substances37
begin

text \<open>The selected domain comprises created substances and intrinsic accidents.
  Aptitude points to the ultimate substantial bearer. The proximate subject of an
  accident may itself be accidental.\<close>
locale substantial_order =
  fixes W :: "'a suarez_world" and selected_item :: "'a \<Rightarrow> bool" and apt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes suitable_bearer: "apt a s \<Longrightarrow> can_exist W a \<and> can_exist W s \<and> \<not> w_substance W a \<and> w_substance W s"
    and requires_bearer: "selected_item x \<Longrightarrow> \<not> w_substance W x \<Longrightarrow> \<exists>s. apt x s"
begin

text \<open>XXXII.1--2. A real accident has intrinsic being. Its nature refers it
  to its substantial bearer even when it exists separately.\<close>
theorem intrinsic_accident_and_substantial_order:
  assumes mem: "selected_item x"
  shows "(w_substance W x \<or> (\<exists>s. apt x s)) \<and> \<not> (w_substance W x \<and> (\<exists>s. apt x s)) \<and>
    (\<forall>s. apt x s \<longrightarrow> (can_exist W x \<and> can_exist W s) \<and> (apt x s \<and> \<not> apt s x))"
proof -
  have test: "(\<not> (\<exists>s. apt x s)) \<longleftrightarrow> w_substance W x" using mem requires_bearer suitable_bearer by blast
  have div: "(w_substance W x \<or> (\<exists>s. apt x s)) \<and> \<not> (w_substance W x \<and> (\<exists>s. apt x s))"
    by (rule division_by_accidental_affection[where AptToAffectAccidentally=apt]) (use test in blast)+
  have priority: "apt x s \<Longrightarrow> (can_exist W x \<and> can_exist W s) \<and> (apt x s \<and> \<not> apt s x)" for s
    by (rule the_priority_internal_to_attribution[where RealAccidentOf=apt])
      (use suitable_bearer in blast)+
  with div show ?thesis by blast
qed

text \<open>XXXVII.2, paragraphs 8--11, together with XXXII.2. Separate conservation
  leaves an actual accidental entity although the suitable subject is absent.
  Aptitude and asymmetry of order both persist.\<close>
theorem conserved_accident_retains_its_order:
  assumes acc: "accident_laws W apt presented" and chosen: "selected_item a" and remains: "exists_here W a"
    and gone: "\<not> exists_here W s" and fit: "apt a s"
  shows "exists_here W a \<and> \<not> w_substance W a \<and> \<not> is_borne_by W a s \<and>
    (can_exist W a \<and> can_exist W s) \<and> (apt a s \<and> \<not> apt s a)"
proof -
  interpret rec: accident_laws W apt presented by (rule acc)
  from intrinsic_accident_and_substantial_order[OF chosen] rec.reception[of a s] remains gone fit
    show ?thesis by blast
qed

text \<open>XXXVII.2, paragraphs 11--17. An act in a faculty can belong mediately
  to its substantial bearer. The priority concerns this ultimate bearer.\<close>
theorem affection_through_substantial_bearer:
  assumes mediation: "\<And>a f s. is_borne_by W a f \<Longrightarrow> faculty_of f s \<Longrightarrow> apt a s"
    and inside: "selected_item a" and received: "is_borne_by W a f" and faculty: "faculty_of f s"
    and proximate: "\<not> is_borne_by W a s"
  shows "(can_exist W a \<and> can_exist W s) \<and> (apt a s \<and> \<not> apt s a) \<and> \<not> is_borne_by W a s"
proof -
  have med: "apt a s \<and> \<not> is_borne_by W a s"
    by (rule affection_through_a_power[where FacultyOf=faculty_of and f=f])
      (use received faculty proximate mediation in blast)+
  from med intrinsic_accident_and_substantial_order[OF inside] show ?thesis by blast
qed

end

definition immediately_subsists_as where
  "immediately_subsists_as W own d \<longleftrightarrow> (\<exists>x. d=Individual x \<and> exists_here W x \<and> w_substance W x \<and> own x)"

text \<open>XXXIII.2. A realized specific nature has an actual singular bearer.
  Immediate subsistence belongs to the individual whose nature it is.\<close>
theorem realized_species_has_singular_bearer:
  fixes W :: "'a suarez_world" and K :: "'a \<Rightarrow> 'k \<Rightarrow> bool" and own :: "'a \<Rightarrow> bool"
  assumes complete: "\<And>x. exists_here W x \<Longrightarrow> K x k \<Longrightarrow> w_substance W x \<and> own x"
  shows "\<not> immediately_subsists_as W own (Specific k) \<and>
    ((\<exists>x. exemplifies W K (Specific k) x) \<longleftrightarrow>
     (\<exists>x. immediately_subsists_as W own (Individual x :: ('a,'k) description) \<and> exemplifies W K (Specific k) x))"
proof -
  let ?singular = "\<lambda>d :: ('a,'k) description. \<exists>x. d=Individual x"
  let ?inst = "\<lambda>i d. \<exists>x. i=Individual x \<and> immediately_subsists_as W own i \<and> exemplifies W K d x"
  have h: "\<not> immediately_subsists_as W own (Specific k) \<and>
    ((\<exists>x. exemplifies W K (Specific k) x) \<longrightarrow> (\<exists>i. ?singular i \<and> ?inst i (Specific k)))"
    by (rule priority_of_singular_substances[where Singular="?singular" and
      SecondSubstance="\<lambda>d. d=Specific k" and ActuallyRealized="\<lambda>d. \<exists>x. exemplifies W K d x"])
      (use complete in \<open>auto simp: immediately_subsists_as_def; blast\<close>)+
  from h show ?thesis by blast
qed

lemma quantity_substantial_order:
  "substantial_order (quantity_circumstance separated) (\<lambda>x. can_exist sample_world x \<and> x\<noteq>First) size_aptitude"
proof
  fix a s assume fit: "size_aptitude a s"
  then show "can_exist (quantity_circumstance separated) a \<and> can_exist (quantity_circumstance separated) s \<and>
    \<not> w_substance (quantity_circumstance separated) a \<and> w_substance (quantity_circumstance separated) s"
    by (cases separated; auto simp: size_aptitude_def sample_world_def separated_quantity_def)
next
  fix x assume "can_exist sample_world x \<and> x\<noteq>First" "\<not> w_substance (quantity_circumstance separated) x"
  then show "\<exists>s. size_aptitude x s"
    by (cases x; cases separated; simp_all add: size_aptitude_def sample_world_def separated_quantity_def)
qed

text \<open>In this finite interpretation the two tree descriptions exhaust individuals
  of one given species of tree. Its only actual individual bears the quantity in
  the ordinary case. Separate conservation preserves the accidental character of
  quantity even when that species has no present instance.\<close>
theorem size_survives_loss_of_the_only_actual_tree:
  "is_borne_by sample_world Size Tree \<and>
   immediately_subsists_as sample_world (\<lambda>x. x=Tree) (Individual Tree :: (world_topic,unit) description) \<and>
   exemplifies sample_world tree_kind (Specific ()) Tree \<and>
   \<not> immediately_subsists_as sample_world (\<lambda>x. x=Tree) (Specific ()) \<and>
   exists_here separated_quantity Size \<and> \<not> w_substance separated_quantity Size \<and>
   size_aptitude Size Tree \<and> \<not> size_aptitude Tree Size \<and> \<not> (\<exists>s. is_borne_by separated_quantity Size s) \<and>
   \<not> (\<exists>x. exemplifies separated_quantity tree_kind (Specific ()) x)"
proof -
  interpret sep: substantial_order separated_quantity "\<lambda>x. can_exist sample_world x \<and> x\<noteq>First" size_aptitude
    using quantity_substantial_order[of True] by simp
  have nat: "\<not> immediately_subsists_as sample_world (\<lambda>x. x=Tree) (Specific ()) \<and>
    ((\<exists>x. exemplifies sample_world tree_kind (Specific ()) x) \<longleftrightarrow>
    (\<exists>x. immediately_subsists_as sample_world (\<lambda>x. x=Tree) (Individual x :: (world_topic,unit) description) \<and>
       exemplifies sample_world tree_kind (Specific ()) x))"
    by (rule realized_species_has_singular_bearer) (auto simp: tree_kind_def sample_world_def)
  have t: "exemplifies sample_world tree_kind (Specific ()) Tree" by (simp add: tree_kind_def sample_world_def)
  from nat t obtain x where hx: "immediately_subsists_as sample_world (\<lambda>x. x=Tree)
      (Individual x :: (world_topic,unit) description)" by blast
  have same: "x=Tree" using hx unfolding immediately_subsists_as_def by auto
  have fit: "size_aptitude Size Tree" by (simp add: size_aptitude_def)
  have inside: "can_exist sample_world Size \<and> Size\<noteq>First" by (simp add: sample_world_def)
  have ordinary: "is_borne_by sample_world Size Tree" by (simp add: sample_world_def)
  have remains: "exists_here separated_quantity Size" and gone: "\<not> exists_here separated_quantity Tree"
    by (simp_all add: separated_quantity_def sample_world_def)
  have absent: "\<not> (\<exists>s. is_borne_by separated_quantity Size s) \<and> \<not> (\<exists>y. exemplifies separated_quantity tree_kind (Specific ()) y)"
    by (auto simp: separated_quantity_def sample_world_def tree_kind_def)
  from sep.conserved_accident_retains_its_order[OF separated_accident_laws inside remains gone fit]
    ordinary nat t same hx absent show ?thesis by blast
qed

end
