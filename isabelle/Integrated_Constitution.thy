theory Integrated_Constitution
  imports Integrated_Causes CausesXIII CausesXIV CausesXV CausesXVI Substances36
begin

text \<open>A primary substantial union and an accidental qualification have distinct
  wholes. Production in a subject also records what the change presupposes.\<close>

locale world_constitution =
  fixes W :: "'a suarez_world"
    and body qual :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" and first_matter :: "'a \<Rightarrow> bool"
    and produced_in presupposes_subject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes body_roles: "body m f b \<Longrightarrow> materially_supports W m b \<and> gives_form_to W f b \<and>
    w_substance W m \<and> w_substance W f \<and> w_substance W b \<and> exists_here W m \<and>
    first_matter m \<and> \<not> first_matter f"
    and unformed: "first_matter m \<Longrightarrow> \<not> (\<exists>n f. body n f m)"
    and accidental_roles: "qual s a q \<Longrightarrow> is_borne_by W a s \<and> gives_form_to W a q \<and> \<not> w_substance W a"
    and natural_support: "is_borne_by W a s \<Longrightarrow> materially_supports W s a"
    and production_in_subject: "produced_in a s \<Longrightarrow> presupposes_subject a s \<and> is_borne_by W a s"
begin

definition essential_part where
  "essential_part p b \<longleftrightarrow> (\<exists>f. body p f b) \<or> (\<exists>m. body m p b)"

definition constituent where
  "constituent p b \<longleftrightarrow> essential_part p b \<or> (\<exists>a. qual p a b) \<or> (\<exists>s. qual s p b)"

definition simple_form where
  "simple_form a \<longleftrightarrow> \<not> (\<exists>m f. body m f a) \<and> \<not> (\<exists>s f. qual s f a)"

text \<open>XIII.5 and XV.5. The actual material subject remains purely receptive
  in this constitution. Its substantial act differs in office from both matter
  and an accidental form of the constituted body.\<close>
theorem substantial_act_and_reception:
  assumes h: "body m f b"
  shows "exists_here W m \<and> (first_matter m \<and> \<not> (\<exists>n k. body n k m)) \<and>
    (w_substance W f \<and> essential_part f b) \<and> \<not> first_matter f \<and> \<not> (\<exists>q. qual b f q)"
proof -
  have mat: "exists_here W m \<and> (first_matter m \<and> \<not> (\<exists>n k. body n k m))"
    by (rule dm_13_05_pure_receptive_potency[where realSubject="\<lambda>x. first_matter x \<and> exists_here W x"
      and onlyReceivesForm=first_matter and intrinsicallyIncludesAct="\<lambda>x n. \<exists>k. body n k x"])
      (use body_roles[OF h] unformed in blast)+
  have form: "(w_substance W f \<and> essential_part f b) \<and> \<not> first_matter f \<and> \<not> (\<exists>q. qual b f q)"
    by (rule dm_15_05_substantial_form[where substantialAct="\<lambda>k n. \<exists>z. body n k z"
        and constitutesEssentially="\<lambda>k n z. body n k z" and m=m and whole=b
        and accidentalFormOf="\<lambda>k z. \<exists>q. qual z k q" and merelyReceptive="\<lambda>k n. first_matter k"])
       (use h body_roles[OF h] accidental_roles in \<open>auto simp: essential_part_def; blast\<close>)+
  from mat form show ?thesis by blast
qed

text \<open>XXXVI.2 and XIV.1. Both matter and form enter the natural body's essence.
  A subject supports its accident and enters the qualified whole. The simple
  accidental form itself has no such constituent.\<close>
theorem substantial_and_accidental_parts:
  assumes h: "body m f b" and q: "qual b a z" and simple: "simple_form a"
  shows "essential_part m b \<and> essential_part f b \<and> \<not> (\<forall>p. essential_part p b \<longrightarrow> p=f) \<and>
    \<not> essential_part a b \<and> materially_supports W b a \<and> constituent b z \<and> \<not> constituent b a"
proof -
  have parts: "essential_part m b \<and> essential_part f b \<and> \<not> (\<forall>p. essential_part p b \<longrightarrow> p=f)"
    by (rule matter_belongs_to_the_essential_whole[where MatterOf="\<lambda>n b. \<exists>k. body n k b"
        and FormOf="\<lambda>k b. \<exists>n. body n k b" and IntrinsicPrinciple=essential_part])
      (use h body_roles[OF h] in \<open>auto simp: essential_part_def\<close>)+
  have excl: "\<not> essential_part a b" using accidental_roles[OF q] body_roles
    unfolding essential_part_def by blast
  have acc: "materially_supports W b a \<and> constituent b z \<and> \<not> constituent b a"
    by (rule dm_14_01_subject_of_an_accident[where inheres="is_borne_by W"
      and constitutedBy="\<lambda>x s v. qual s v x" and simpleForm=simple_form])
      (use q simple accidental_roles[OF q] natural_support in
        \<open>auto simp: constituent_def essential_part_def simple_form_def\<close>)+
  from parts excl acc show ?thesis by blast
qed

text \<open>XVI.2 and XII.2. A proper change in a presupposed subject depends on
  that subject in becoming and in being. This separates it from production in
  the absence of any presupposed material subject.\<close>
theorem eduction_in_supported_subject:
  assumes comm: "world_communication W principle gives" and prod: "produced_in a s"
  shows "(produced_in a s \<and> presupposes_subject a s \<and> depends_on W a s) \<and>
    \<not> ((\<exists>e. produces W e a) \<and> \<not> (\<exists>x. presupposes_subject a x))"
proof -
  interpret comm: world_communication W principle gives by (rule comm)
  have mat: "materially_supports W s a" using production_in_subject[OF prod] natural_support by blast
  have dep: "depends_on W a s" using mat comm.proper_cause_iff_received_dependence[of s a]
    unfolding proper_cause_def by blast
  show ?thesis
    by (rule dm_16_02_eduction_of_accidents[where properProductionIn=produced_in
       and dependsInBecoming=presupposes_subject and dependsInBeing="depends_on W" and f=a and s=s])
       (use prod dep production_in_subject[OF prod] in blast)+
qed

end

text \<open>The richer interpretation embeds all earlier topics. Warm_Fruit refers
  to the fruit under its real qualification, in the sense distinguished in I.1
  paragraph 5. Propagation is the natural good at which fruiting aims.\<close>
datatype body_topic = Old_Topic world_topic | Fruit_Matter | Fruit_Form | Warmth | Warm_Fruit | Propagation

fun lift_body_pred where
  "lift_body_pred P Q (Old_Topic t) = P t"
| "lift_body_pred P Q x = Q x"

fun lift_body_rel where
  "lift_body_rel R (Old_Topic x) (Old_Topic y) = R x y"
| "lift_body_rel R x y = False"

definition material_role where
  "material_role x y \<longleftrightarrow> lift_body_rel (materially_supports sample_world) x y \<or>
    (x = Fruit_Matter \<and> y = Old_Topic Fruit) \<or> (x = Old_Topic Fruit \<and> (y = Warmth \<or> y = Warm_Fruit))"
definition formal_role where
  "formal_role x y \<longleftrightarrow> (x = Fruit_Form \<and> y = Old_Topic Fruit) \<or> (x = Warmth \<and> y = Warm_Fruit)"
definition efficient_role where
  "efficient_role x y \<longleftrightarrow> lift_body_rel (produces sample_world) x y \<or>
    (x = Old_Topic First \<and> lift_body_pred (\<lambda>_. False) (\<lambda>_. True) y)"
definition final_role where "final_role x y \<longleftrightarrow> x = Propagation \<and> y = Old_Topic Fruit"

definition natural_world :: "body_topic suarez_world" where
  "natural_world = \<lparr>
    w_actual = lift_body_pred (exists_here sample_world) (\<lambda>_. True),
    w_real = lift_body_pred (can_exist sample_world) (\<lambda>_. True),
    w_substance = lift_body_pred (w_substance sample_world) (\<lambda>x. x=Fruit_Matter \<or> x=Fruit_Form),
    w_immaterial = lift_body_pred (w_immaterial sample_world) (\<lambda>_. False),
    w_categorized = lift_body_pred (w_categorized sample_world) (\<lambda>_. True),
    w_reason = lift_body_pred (is_thought_construct sample_world) (\<lambda>_. False),
    w_aggregate = lift_body_pred (w_aggregate sample_world) (\<lambda>_. False),
    w_direct = lift_body_pred (in_scope sample_world) (\<lambda>_. True),
    w_producible = lift_body_pred (w_producible sample_world) (\<lambda>_. True),
    w_intelligible = lift_body_pred (conceived_as_possible sample_world) (\<lambda>_. True),
    w_god = Old_Topic First, w_material = material_role, w_formal = formal_role,
    w_efficient = efficient_role, w_final = final_role,
    w_inheres = (\<lambda>a s. lift_body_rel (is_borne_by sample_world) a s \<or> (a=Warmth \<and> s=Old_Topic Fruit)),
    w_depends = (\<lambda>y x. (material_role x y \<or> formal_role x y) \<or> efficient_role x y \<or> final_role x y) \<rparr>"

interpretation natural_communication: world_communication natural_world
  "proper_cause natural_world" "proper_cause natural_world"
  by unfold_locales (simp_all add: proper_cause_def natural_world_def)

lemma preserves_original_relations:
  "(materially_supports natural_world (Old_Topic x) (Old_Topic y) \<longleftrightarrow> materially_supports sample_world x y) \<and>
   (gives_form_to natural_world (Old_Topic x) (Old_Topic y) \<longleftrightarrow> gives_form_to sample_world x y) \<and>
   (produces natural_world (Old_Topic x) (Old_Topic y) \<longleftrightarrow> produces sample_world x y) \<and>
   (is_end_for natural_world (Old_Topic x) (Old_Topic y) \<longleftrightarrow> is_end_for sample_world x y) \<and>
   (is_borne_by natural_world (Old_Topic x) (Old_Topic y) \<longleftrightarrow> is_borne_by sample_world x y) \<and>
   (depends_on natural_world (Old_Topic x) (Old_Topic y) \<longleftrightarrow> depends_on sample_world x y)"
  by (auto simp: natural_world_def material_role_def formal_role_def efficient_role_def final_role_def sample_world_def)

definition fruit_union where "fruit_union m f b \<longleftrightarrow> m=Fruit_Matter \<and> f=Fruit_Form \<and> b=Old_Topic Fruit"
definition fruit_qualification where "fruit_qualification s a q \<longleftrightarrow> s=Old_Topic Fruit \<and> a=Warmth \<and> q=Warm_Fruit"
definition warming where "warming a s \<longleftrightarrow> a=Warmth \<and> s=Old_Topic Fruit"

interpretation natural_constitution: world_constitution natural_world fruit_union fruit_qualification
  "\<lambda>m. m=Fruit_Matter" warming warming
proof
  fix m f b assume "fruit_union m f b"
  then show "materially_supports natural_world m b \<and> gives_form_to natural_world f b \<and> w_substance natural_world m \<and>
      w_substance natural_world f \<and> w_substance natural_world b \<and> exists_here natural_world m \<and>
      m=Fruit_Matter \<and> f\<noteq>Fruit_Matter"
    by (simp add: fruit_union_def natural_world_def material_role_def formal_role_def sample_world_def)
next
  fix m assume "m=Fruit_Matter" then show "\<not> (\<exists>n f. fruit_union n f m)" by (simp add: fruit_union_def)
next
  fix s a q assume "fruit_qualification s a q"
  then show "is_borne_by natural_world a s \<and> gives_form_to natural_world a q \<and> \<not> w_substance natural_world a"
    by (simp add: fruit_qualification_def natural_world_def formal_role_def)
next
  fix s a assume "is_borne_by natural_world a s" then show "materially_supports natural_world s a"
    by (cases a; cases s; auto simp: natural_world_def material_role_def sample_world_def)
next
  fix s a assume "warming a s" then show "warming a s \<and> is_borne_by natural_world a s"
    by (simp add: warming_def natural_world_def)
qed

theorem fruit_constitution_and_warmth:
  "materially_supports natural_world Fruit_Matter (Old_Topic Fruit) \<and> gives_form_to natural_world Fruit_Form (Old_Topic Fruit) \<and>
   produces natural_world (Old_Topic Tree) (Old_Topic Fruit) \<and> is_end_for natural_world Propagation (Old_Topic Fruit) \<and>
   natural_constitution.essential_part Fruit_Matter (Old_Topic Fruit) \<and>
   natural_constitution.essential_part Fruit_Form (Old_Topic Fruit) \<and>
   \<not> natural_constitution.essential_part Warmth (Old_Topic Fruit) \<and>
   gives_form_to natural_world Warmth Warm_Fruit \<and> materially_supports natural_world (Old_Topic Fruit) Warmth \<and>
   natural_constitution.constituent (Old_Topic Fruit) Warm_Fruit \<and>
   \<not> natural_constitution.constituent (Old_Topic Fruit) Warmth \<and> depends_on natural_world Warmth (Old_Topic Fruit)"
proof -
  have B: "fruit_union Fruit_Matter Fruit_Form (Old_Topic Fruit)" by (simp add: fruit_union_def)
  have Q: "fruit_qualification (Old_Topic Fruit) Warmth Warm_Fruit" by (simp add: fruit_qualification_def)
  have S: "natural_constitution.simple_form Warmth"
    by (simp add: natural_constitution.simple_form_def fruit_union_def fruit_qualification_def)
  have P: "warming Warmth (Old_Topic Fruit)" by (simp add: warming_def)
  have A: "produces natural_world (Old_Topic Tree) (Old_Topic Fruit) \<and>
    is_end_for natural_world Propagation (Old_Topic Fruit)"
    by (simp add: natural_world_def efficient_role_def final_role_def sample_world_def)
  from natural_constitution.substantial_and_accidental_parts[OF B Q S]
    natural_constitution.eduction_in_supported_subject[OF natural_communication.world_communication_axioms P]
    natural_constitution.body_roles[OF B] natural_constitution.accidental_roles[OF Q] A
  show ?thesis by blast
qed

end
