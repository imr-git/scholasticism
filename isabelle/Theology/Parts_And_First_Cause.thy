theory Parts_And_First_Cause
  imports Genus_And_Accident
begin

lemma composition_would_require_prior_parts_and_a_cause_of_unity:
  assumes "\<And>x. composite x \<Longrightarrow> \<exists>p. prior p x" "\<And>x. composite x \<Longrightarrow> \<exists>c. unites c x"
  shows "((\<not> (\<exists>p. prior p g)) \<longrightarrow> \<not> composite g) \<and> ((\<not> (\<exists>c. unites c g)) \<longrightarrow> \<not> composite g)"
  using assms by blast

lemma both_senses_of_potential_parts_conflict_with_pure_act:
  assumes "composite g \<Longrightarrow> (\<exists>p q. actualizes p q g) \<or> parts_potential g"
    "\<And>p q. actualizes p q g \<Longrightarrow> internal_potency g" "parts_potential g \<Longrightarrow> internal_potency g"
    "\<not> internal_potency g"
  shows "\<not> composite g" using assms by blast

lemma a_homogeneous_part_can_lack_the_extent_of_its_whole:
  fixes extent :: "'e \<Rightarrow> nat"
  assumes same: "kind whole = kind part" and two: "extent whole = 2" and shorter: "extent part < 2"
  shows "kind whole = kind part \<and> \<not> (\<forall>P. P whole \<longrightarrow> P part)"
proof (intro conjI notI)
  show "kind whole = kind part" by (rule same)
  assume transfer: "\<forall>P. P whole \<longrightarrow> P part"
  from transfer[rule_format, of "\<lambda>x. extent x = 2"] two have "extent part = 2" by simp
  with shorter show False by simp
qed

lemma a_caused_imitator_can_be_composite_while_its_source_is_simple:
  assumes "imitates effect g" "received effect" "\<And>x. received x \<Longrightarrow> composite x" "\<not> composite g"
  shows "composite effect \<and> \<not> (\<forall>a b. imitates a b \<longrightarrow> composite a \<longrightarrow> composite b)"
  using assms by blast

lemma dispersed_created_perfections_do_not_require_divine_composition:
  assumes "P a \<and> \<not> Q a" "Q b \<and> \<not> P b" "P g \<and> Q g" "\<not> composite g"
  shows "a \<noteq> b \<and> \<not> (\<forall>x. P x \<longrightarrow> Q x \<longrightarrow> composite x)" using assms by blast

lemma augustines_attribution_of_simplicity_excludes_each_proposed_mode:
  assumes simple "simple \<Longrightarrow> \<forall>m. \<not> has_mode m"
  shows "\<not> (\<exists>m. has_mode m)" using assms by blast

lemma universal_efficient_and_exemplary_causality_need_not_be_immanent_form:
  "\<exists>(source :: bool option) (causes :: bool option \<Rightarrow> bool \<Rightarrow> bool) (models :: bool option \<Rightarrow> bool \<Rightarrow> bool)
     (form :: bool \<Rightarrow> bool option).
    (\<forall>x. causes source x \<and> models source x \<and> source \<noteq> form x) \<and> form True \<noteq> form False"
  by (rule exI[of _ None], rule exI[of _ "\<lambda>_ _. True"], rule exI[of _ "\<lambda>_ _. True"], rule exI[of _ Some]) simp

lemma an_exemplar_can_be_form_of_a_work_without_being_a_constituent:
  assumes "exemplar model work" "\<And>x y. exemplar x y \<Longrightarrow> directs x y" "\<not> constituent model work"
  shows "directs model work \<and> \<not> (\<forall>x y. exemplar x y \<longrightarrow> constituent x y)" using assms by blast

lemma primitive_diversity_does_not_require_an_added_specific_difference:
  "\<exists>(distinguishes :: bool \<Rightarrow> bool \<Rightarrow> unit \<Rightarrow> bool). True \<noteq> False \<and> \<not> (\<exists>f. distinguishes True False f)"
  by (rule exI[of _ "\<lambda>_ _ _. False"]) simp

lemma governing_a_whole_without_admixture_excludes_membership_as_a_part:
  assumes "\<And>x. governs g x" "\<And>x. \<not> mixed g x" "\<And>p x. part_of p x \<Longrightarrow> mixed p x"
  shows "\<forall>x. governs g x \<and> \<not> part_of g x" using assms by blast

lemma the_producer_can_share_the_specific_form_without_being_the_products_constituent:
  assumes "produces agent form" "\<And>x. \<not> produces x x" "species agent = species form" "actual agent"
    "potential matter" "\<And>x. actual x \<Longrightarrow> \<not> potential x"
    "species agent = species matter \<Longrightarrow> potential agent"
  shows "species agent = species form \<and> agent \<noteq> form \<and> agent \<noteq> matter \<and> species agent \<noteq> species matter"
  using assms by blast

lemma firstness_excludes_material_and_participated_formal_constituency:
  assumes "\<And>x. material x \<Longrightarrow> potency x" "\<And>x. potency x \<Longrightarrow> \<exists>a. prior a x"
    "\<And>x. formed_part x \<Longrightarrow> participates x" "\<And>x. participates x \<Longrightarrow> \<exists>a. prior a x" "\<not> (\<exists>a. prior a g)"
  shows "\<not> material g \<and> \<not> formed_part g" using assms by blast

lemma being_itself_admits_no_part_extraneous_to_what_it_is:
  assumes "\<And>x. composite x \<Longrightarrow> \<exists>f. in_subject x f \<and> \<not> in_account x f" "\<And>f. in_subject g f \<Longrightarrow> in_account g f"
  shows "\<not> composite g" using assms by blast

context composition
begin

lemma the_preceding_exclusions_together_establish_simplicity:
  assumes division: "quantitative \<Longrightarrow> potential" and pure: "\<not> potential"
    and reception: "matter \<Longrightarrow> potential" and individual: "substance \<noteq> essence \<Longrightarrow> matter"
    and cause: "essence \<noteq> act_of_being \<Longrightarrow> self_gives_being \<or> (\<exists>x. efficient x)"
    and no_self: "\<not> self_gives_being" and first: "\<And>x. \<not> efficient x"
    and generic: "\<And>g. species g \<Longrightarrow> potential"
    and restricted: "\<And>g. reduced g \<Longrightarrow> \<not> extends_beyond g" and universal: "\<And>g. extends_beyond g"
    and inheres: "\<And>a. accident a \<Longrightarrow> potential"
  shows "\<not> has_composition"
proof -
  have parts: "\<not> quantitative" using division pure by blast
  have immaterial: "\<not> matter" by (rule no_material_composition[OF reception pure])
  have nature: "substance = essence" by (rule subsistent_nature[OF reception pure individual])
  have being: "essence = act_of_being" by (rule essence_is_existence[OF cause no_self first])
  have genera: "\<forall>g. \<not> species g \<and> \<not> reduced g" by (rule outside_every_genus[OF generic pure restricted universal])
  have accidents: "\<forall>a. \<not> accident a" by (rule no_inhering_accident[OF inheres pure])
  show ?thesis by (rule absolutely_simple[OF parts immaterial nature being genera[rule_format] accidents[rule_format]])
qed

end
end
