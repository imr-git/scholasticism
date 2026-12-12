theory Aquinas_SubstantialGenerationAndTheMediationOfCreatedMovers
  imports Aquinas_TheOrderOfCreatedRanksAndTheImmediateCauseOfMatter Lombard_Decalogue_And_Veracity_Arguments
begin

lemma the_argument_from_boethius_reaches_an_angelic_source_only_if_the_prior_immaterial_forms_in_his_statement_are_angels:
  fixes form :: "'kind"
    and inMatter outsideMatter angel :: "'kind \<Rightarrow> bool"
    and fromForm :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "inMatter form"
    "\<forall> f. inMatter f \<longrightarrow> (\<exists> m. outsideMatter m \<and> fromForm f m)"
    "\<forall> m. outsideMatter m \<longrightarrow> angel m"
  shows "\<exists> m. angel m \<and> fromForm form m"
  using assms by blast

lemma reduction_from_participation_to_essence_selects_an_angel_only_if_the_essential_source_of_this_form_is_in_the_angelic_order:
  fixes body :: "'kind"
    and participates essential angel :: "'kind \<Rightarrow> bool"
    and derives :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "participates body"
    "\<forall> x. participates x \<longrightarrow> (\<exists> e. essential e \<and> derives x e)"
    "\<forall> e. essential e \<longrightarrow> derives body e \<longrightarrow> angel e"
  shows "\<exists> e. essential e \<and> angel e \<and> derives body e"
  using assms by blast

lemma a_higher_power_inherits_a_lower_powers_mode_of_causation_only_by_an_explicit_mode_preserving_comparison:
  fixes spirit star :: "'person"
    and form :: "'kind"
    and rank :: "'person \<Rightarrow> nat"
    and canCause infuses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "canCause star form"
    "rank star < rank spirit"
    "\<forall> a b x. rank a < rank b \<longrightarrow> canCause a x \<longrightarrow> canCause b x"
  shows "canCause spirit form \<and> ((\<forall> a x. canCause a x \<longrightarrow> infuses a x) \<longrightarrow> infuses spirit form)"
  using assms by blast

lemma created_agents_arranging_antecedent_seeds_lack_the_command_over_matter_which_augustine_assigns_to_the_creator:
  fixes angelic :: "'kind"
    and takesSeed :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and givesAll :: "'kind \<Rightarrow> bool"
  assumes "\<exists> s. takesSeed angelic s"
    "\<forall> act. givesAll act \<longrightarrow> (\<forall> s. \<not> takesSeed act s)"
  shows "(\<exists> s. takesSeed angelic s) \<and> \<not> givesAll angelic"
  proof -
  have n: "\<not> givesAll angelic" by (rule seed_mediation_is_not_creation_from_nothing[OF assms])
  show ?thesis using assms(1) n by blast
qed

lemma a_form_subsisting_as_an_exemplar_and_a_form_existing_in_a_created_intellect_are_distinct_hypotheses_even_when_both_make_it_a_source:
  fixes platonic avicennian :: "'kind"
    and priorSource selfSubsists inAnIntellect :: "'kind \<Rightarrow> bool"
  assumes "priorSource platonic \<and> selfSubsists platonic"
    "priorSource avicennian \<and> inAnIntellect avicennian"
    "\<forall> x. inAnIntellect x \<longrightarrow> \<not> selfSubsists x"
  shows "(priorSource platonic \<and> priorSource avicennian) \<and> platonic \<noteq> avicennian \<and> \<not> (\<forall> x. priorSource x \<longrightarrow> selfSubsists x)"
  using assms by blast

lemma the_bronze_sphere_can_be_generated_while_its_shape_begins_to_inform_this_bronze_without_being_generated_as_a_separate_subject:
  fixes sphere shape :: "'kind"
    and properlyMade subsists inherent before after :: "'kind \<Rightarrow> bool"
  assumes "properlyMade sphere"
    "\<not> before shape \<and> after shape"
    "inherent shape"
    "\<forall> x. properlyMade x \<longrightarrow> subsists x"
    "\<forall> x. inherent x \<longrightarrow> \<not> subsists x"
  shows "(properlyMade sphere \<and> \<not> properlyMade shape) \<and> (\<not> before shape \<and> after shape) \<and> sphere \<noteq> shape"
  proof -
  have n: "\<not> properlyMade shape" using what_is_created_properly_and_what_is_concreated[where subsists=subsists and createdProperly=properlyMade and accessory=inherent, OF assms(4,5)] assms(3) by blast
  show ?thesis using n assms(1,2) by auto
qed

lemma a_body_can_receive_its_form_through_a_natural_agent_while_a_created_spirit_causes_that_change_by_moving_the_agent:
  fixes spirit flame :: "'person"
    and shape :: "'kind"
    and actualizes fromPotency :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and explains :: "'kind \<Rightarrow> bool"
    and moves :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and mediates infuses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fromPotency flame shape"
    "\<forall> a f. fromPotency a f \<longrightarrow> actualizes a f"
    "\<forall> f. (\<exists> a. actualizes a f) \<longrightarrow> explains f"
    "moves spirit flame"
    "\<forall> p a f. moves p a \<longrightarrow> actualizes a f \<longrightarrow> mediates p f"
    "\<not> infuses spirit shape"
  shows "(actualizes flame shape \<and> explains shape) \<and> mediates spirit shape \<and> \<not> (\<forall> p f. mediates p f \<longrightarrow> infuses p f)"
  proof -
  note h = natural_agents_bring_potential_forms_to_act[where agent=flame and form=shape and causesActual=actualizes and inducesFromPotential=fromPotency and explainsOrder=explains, OF assms(1,2,3)]
  show ?thesis using h assms(4,5,6) by blast
qed

lemma the_first_formation_in_genesis_cannot_be_a_motion_from_preexisting_matter_even_though_later_forms_are_induced_by_motion:
  fixes first later :: "'kind"
    and forms byChange :: "'kind \<Rightarrow> bool"
    and uses :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "forms first"
    "\<forall> x. \<not> uses first x"
    "\<forall> w. byChange w \<longrightarrow> (\<exists> x. uses w x)"
    "forms later \<and> byChange later"
  shows "(forms first \<and> \<not> byChange first) \<and> (forms later \<and> byChange later) \<and> first \<noteq> later"
  using assms by blast

lemma attributing_positive_form_and_order_to_the_word_does_not_make_the_idols_claim_to_worship_a_work_of_the_word:
  fixes idol :: "'kind"
    and orderedForm fromWord setForWorship disorder warrantsCult :: "'kind \<Rightarrow> bool"
  assumes "orderedForm idol"
    "\<forall> x. orderedForm x \<longrightarrow> fromWord x"
    "setForWorship idol"
    "\<forall> x. setForWorship x \<longrightarrow> disorder x"
    "\<forall> x. disorder x \<longrightarrow> \<not> warrantsCult x"
  shows "(fromWord idol \<and> disorder idol \<and> \<not> warrantsCult idol) \<and> \<not> (\<forall> x. fromWord x \<longrightarrow> warrantsCult x)"
  proof -
  note h = a_real_artifact_can_come_from_created_matter_while_its_idolatrous_use_is_disordered[where idol=idol and hasForm=orderedForm and made=fromWord and setForWorship=setForWorship and disorder=disorder, OF assms(1,2,3,4)]
  show ?thesis using h assms(5) by blast
qed

lemma two_readings_of_boethiuss_immaterial_forms_can_converge_on_one_visible_effect_while_assigning_different_causal_roles:
  fixes god angel :: "'person"
    and work :: "'kind"
    and exemplar movesTo infuses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and explains :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "exemplar god work"
    "movesTo angel work"
    "\<forall> a x. exemplar a x \<longrightarrow> explains a x"
    "\<forall> a x. movesTo a x \<longrightarrow> explains a x"
    "\<not> infuses angel work"
  shows "(explains god work \<and> explains angel work) \<and> \<not> (\<forall> a x. explains a x \<longrightarrow> infuses a x)"
  using assms by blast

lemma implanting_a_seed_and_moving_it_to_actuality_assign_different_offices_without_requiring_a_subsisting_form_of_the_same_species:
  fixes god angel :: "'person"
    and seed form :: "'kind"
    and implants moves :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and potency actual :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and fromSource :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "implants god seed \<and> potency seed form"
    "moves angel seed"
    "\<forall> p s f. moves p s \<longrightarrow> potency s f \<longrightarrow> actual s f"
    "\<forall> p s f. implants p s \<longrightarrow> actual s f \<longrightarrow> fromSource f p"
  shows "actual seed form \<and> fromSource form god"
  using assms by blast

lemma a_heavenly_body_can_be_called_a_cause_of_generation_in_the_moving_sense_without_instantiating_infusion:
  fixes star lower :: "'kind"
    and movesToGeneration causesForm infusesForm :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "movesToGeneration star lower"
    "\<forall> a x. movesToGeneration a x \<longrightarrow> causesForm a x"
    "\<not> infusesForm star lower"
  shows "(causesForm star lower \<and> \<not> infusesForm star lower) \<and> \<not> (\<forall> a x. causesForm a x \<longrightarrow> infusesForm a x)"
  using assms by blast

end
