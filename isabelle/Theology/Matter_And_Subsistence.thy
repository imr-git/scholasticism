theory Matter_And_Subsistence
  imports Aquinas_Simplicity Knowing_That_God_Is Scriptural_Senses
begin

lemma the_soul_named_in_hebrews_can_signify_what_the_will_approves:
  assumes "intends word = approval" "\<And>w t. literal_reading w t \<longleftrightarrow> intends w = t" "approval \<noteq> informing_soul"
  shows "literal_reading word approval \<and> \<not> literal_reading word informing_soul"
  by (rule the_arm_signifies_operative_power_in_the_literal_sense[where intended=intends]) (use assms in auto)

lemma a_shared_punitive_effect_does_not_force_a_shared_passion:
  "\<exists>(angry :: bool \<Rightarrow> bool) (punishes :: bool \<Rightarrow> bool). (\<forall>x. angry x \<longrightarrow> punishes x) \<and>
    (\<exists>x. angry x \<and> punishes x) \<and> (\<exists>x. punishes x \<and> \<not> angry x)"
  by (rule exI[of _ id], rule exI[of _ "\<lambda>_. True"]) auto

context composition
begin
lemma incorporeality_excludes_a_dimensionally_extended_material_composite:
  assumes extended: "composite \<Longrightarrow> quantitative" and bodily: "quantitative \<Longrightarrow> body"
    and divisibility: "body \<Longrightarrow> quantitative" and division: "quantitative \<Longrightarrow> potential" and pure: "\<not> potential"
  shows "\<not> composite"
proof
  assume h: composite
  from first_is_incorporeal[OF divisibility division pure] bodily[OF extended[OF h]] show False by contradiction
qed
end

lemma material_participation_in_goodness_would_require_a_prior_good:
  assumes "\<And>x. composite x \<Longrightarrow> receives_good x" "\<And>x. receives_good x \<Longrightarrow> participates x"
    "\<And>x. participates x \<Longrightarrow> \<exists>a. prior_good a x" "\<not> (\<exists>a. prior_good a g)"
  shows "\<not> composite g" using assms by blast

lemma agency_through_received_form_excludes_being_the_first_agent:
  assumes "agent g" "\<And>x. agent x \<Longrightarrow> by_receipt x \<or> per_se_form x" "\<And>x. composite x \<Longrightarrow> by_receipt x"
    "\<And>x. by_receipt x \<Longrightarrow> derivative x" "\<not> derivative g"
  shows "per_se_form g \<and> \<not> composite g" using assms by blast

lemma individuation_by_subsistence_need_not_involve_a_material_receiver:
  assumes "subsists f" "\<And>x. subsists x \<Longrightarrow> \<not> receivable x" "\<And>x. subsists x \<Longrightarrow> \<not> receivable x \<Longrightarrow> individual x"
    "\<And>x. designated_matter x \<Longrightarrow> receivable x"
  shows "individual f \<and> \<not> designated_matter f \<and> \<not> (\<forall>x. individual x \<longrightarrow> designated_matter x)" using assms by blast

lemma designated_flesh_distinguishes_the_individual_from_its_specific_account:
  assumes "in_individual this_flesh" "\<not> in_definition this_flesh"
  shows "\<not> (\<forall>f. in_individual f \<longleftrightarrow> in_definition f)" using assms by blast

lemma the_concrete_and_abstract_names_can_corefer_under_distinct_conceptions:
  "\<exists>(reference :: bool \<Rightarrow> unit) (mode :: bool \<Rightarrow> bool). reference False = reference True \<and> mode False \<noteq> mode True"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ id]) simp

lemma multiplicity_in_the_representation_can_image_one_simple_source:
  "\<exists>represents :: bool \<Rightarrow> unit \<Rightarrow> bool. (\<forall>x. represents x ()) \<and>
    \<not> (\<forall>a b. represents a () \<longrightarrow> represents b () \<longrightarrow> a = b)"
  by (rule exI[of _ "\<lambda>a b. True"]) auto

lemma predication_of_life_itself_supports_identity_with_deity_given_the_analogy:
  assumes "is_itself g life" "is_itself g life \<Longrightarrow> is_itself g deity" "\<And>x y. is_itself x y \<Longrightarrow> x = y"
  shows "g = life \<and> g = deity" using assms by blast

lemma excluding_a_determination_differs_from_leaving_it_unspecified:
  "\<exists>(common :: bool \<Rightarrow> bool) (exclusive :: bool \<Rightarrow> bool) (rational :: bool \<Rightarrow> bool).
    (\<forall>x. exclusive x \<longrightarrow> common x \<and> \<not> rational x) \<and> (\<exists>x. exclusive x) \<and>
    (\<exists>x. common x \<and> rational x) \<and> (\<exists>x. common x \<and> \<not> rational x)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>x. \<not> x"], rule exI[of _ id]) auto

lemma an_existential_judgment_about_god_can_precede_comprehension_of_his_being:
  assumes observed: "exists_now effect" and depends: "exists_now effect \<Longrightarrow> \<exists>c. causes c effect"
    and priority: "\<And>c. causes c effect \<Longrightarrow> exists_now c" and meaning: "\<And>c. causes c effect \<Longrightarrow> proper c"
    and finite_effect: "\<And>c. proper c \<Longrightarrow> \<not> grasps c" and identifies: "\<And>c. proper c \<Longrightarrow> c = g"
  shows "exists_now g \<and> \<not> grasps g"
  using a_disproportionate_effect_can_identify_an_existing_cause_without_comprehension
    [where exists_now=exists_now and effect=effect and causes=causes and proper=proper and comprehended=grasps,
    OF observed depends priority meaning finite_effect] identifies by metis

lemma hilarys_subsisting_truth_identifies_what_subsists_with_its_act:
  assumes "subsists g" "subsists being" "\<And>a b. subsists a \<Longrightarrow> subsists b \<Longrightarrow> a = b"
  shows "g = being" using assms by blast

lemma pure_act_excludes_an_essence_receptive_of_a_distinct_act_of_being:
  assumes "essence \<noteq> being \<Longrightarrow> receptive essence" "\<And>e. receptive e \<Longrightarrow> potential e" "\<not> potential essence"
  shows "essence = being" using assms by blast

context composition
begin
lemma a_first_being_identical_with_its_essence_cannot_participate_in_existence:
  assumes reception: "matter \<Longrightarrow> potential" and pure: "\<not> potential"
    and individuation: "substance \<noteq> essence \<Longrightarrow> matter"
    and borrowed: "substance \<noteq> act_of_being \<Longrightarrow> participates substance" and first: "\<not> participates substance"
  shows "essence = act_of_being"
  using subsistent_nature[OF reception pure individuation] borrowed first by metis
end
end
