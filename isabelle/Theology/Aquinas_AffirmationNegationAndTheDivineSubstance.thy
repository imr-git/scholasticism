theory Aquinas_AffirmationNegationAndTheDivineSubstance
  imports Aquinas_NamingThroughSignsAndPerfections
begin

lemma the_damascene_division_excludes_substantial_signification_if_its_members_exhaust_every_sense_of_a_name:
  fixes used negative relative accompanies substantial :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. used n \<longrightarrow> negative n \<or> relative n \<or> accompanies n"
    "\<forall> n. (negative n \<or> relative n \<or> accompanies n) \<longrightarrow> \<not> substantial n"
  shows "\<forall> n. used n \<longrightarrow> \<not> substantial n"
  using assms by auto

lemma a_name_taken_from_a_divine_procession_points_only_to_the_procession_if_origin_exhausts_meaning:
  fixes used fromProcession signifiesOnlyProcession substantial :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. used n \<longrightarrow> fromProcession n"
    "\<forall> n. fromProcession n \<longrightarrow> signifiesOnlyProcession n"
    "\<forall> n. signifiesOnlyProcession n \<longrightarrow> \<not> substantial n"
  shows "\<forall> n. used n \<longrightarrow> \<not> substantial n"
  using assms by auto

lemma concluding_that_a_name_cannot_signify_substance_requires_substantial_reference_to_entail_essential_knowledge:
  fixes substantial :: "'kind \<Rightarrow> bool"
    and knowsEssence :: "bool"
  assumes "\<not> knowsEssence"
    "\<forall> n. substantial n \<longrightarrow> knowsEssence"
  shows "\<not> (\<exists> n. substantial n)"
  using assms by auto

lemma identity_of_strength_wisdom_and_being_in_god_supplies_substantial_predications:
  fixes wisdom strength being :: "'kind"
    and inGod :: "'kind \<Rightarrow> 'kind"
    and substantial :: "'kind \<Rightarrow> bool"
  assumes "inGod wisdom = inGod being \<and> inGod strength = inGod being"
    "\<forall> n. inGod n = inGod being \<longrightarrow> substantial n"
  shows "substantial wisdom \<and> substantial strength"
  using assms by auto

lemma creating_every_kind_of_thing_cannot_be_sufficient_for_predicating_every_created_kind_of_the_creator:
  fixes body goodness :: "'kind"
    and caused excludesBarePotency predicable :: "'kind \<Rightarrow> bool"
  assumes "caused goodness \<and> caused body"
    "excludesBarePotency body"
    "\<not> predicable body"
  shows "\<not> (\<forall> n. caused n \<longrightarrow> predicable n) \<and> \<not> (\<forall> n. excludesBarePotency n \<longrightarrow> predicable n)"
  using assms by auto

lemma a_purely_causative_sense_reverses_the_priority_aquinas_assigns_to_the_perfection:
  fixes goodness life :: "'kind"
    and merelyCausal secondary primary speakerAffirms intrinsic :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. merelyCausal n \<longrightarrow> secondary n"
    "primary goodness"
    "\<forall> n. primary n \<longrightarrow> \<not> secondary n"
    "speakerAffirms life"
    "\<forall> n. speakerAffirms n \<longrightarrow> intrinsic n"
  shows "\<not> merelyCausal goodness \<and> intrinsic life"
  using assms by auto

lemma the_pure_perfection_of_an_effect_is_predicable_of_its_first_cause_under_the_assumed_causal_likeness:
  fixes god creature :: "'person"
    and goodness :: "'kind"
    and made :: "'person \<Rightarrow> bool"
    and causes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and has eminent :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and nameFits :: "'kind \<Rightarrow> bool"
  assumes "made creature \<and> has creature goodness"
    "\<forall> x. made x \<longrightarrow> causes god x"
    "\<forall> c x k. causes c x \<longrightarrow> has x k \<longrightarrow> has c k \<or> eminent c k"
    "\<forall> k. (has god k \<or> eminent god k) \<longrightarrow> nameFits k"
  shows "nameFits goodness"
  using perfections_present_in_first_cause[where god=god and creature=made and causes=causes and has=has and eminent=eminent, OF assms(2,3), rule_format, where x=creature and f=goodness] assms(1,4) by blast

lemma maimonides_negative_reading_permits_an_inference_from_life_to_exclusion_of_inanimacy:
  fixes god element :: "'person"
    and calledLiving inanimate :: "'person \<Rightarrow> bool"
  assumes "calledLiving god"
    "\<forall> x. calledLiving x \<longrightarrow> \<not> inanimate x"
    "inanimate element"
  shows "\<not> inanimate god \<and> god \<noteq> element"
  using assms by auto

lemma imperfect_signification_can_reach_the_divine_subject_without_a_definition_of_its_nature:
  fixes wisdom :: "'kind"
    and refersToSubstance expressesDefinition :: "'kind \<Rightarrow> bool"
  assumes "refersToSubstance wisdom"
    "\<not> expressesDefinition wisdom"
  shows "\<not> (\<forall> n. refersToSubstance n \<longrightarrow> expressesDefinition n)"
  using assms by auto

lemma something_that_hurts_a_foot_without_being_a_stone_disproves_the_proposed_equivalence_of_meaning:
  fixes obstacle :: "'kind"
    and hurtsFoot stone :: "'kind \<Rightarrow> bool"
  assumes "hurtsFoot obstacle \<and> \<not> stone obstacle"
  shows "\<not> (\<forall> x. hurtsFoot x \<longleftrightarrow> stone x)"
  using assms by auto

lemma a_name_can_signify_the_substance_as_represented_in_an_effect_without_comprehending_it_in_itself:
  fixes word effect god :: "'kind"
    and namesThrough represents refers :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and understoodInItself :: "'kind \<Rightarrow> bool"
  assumes "namesThrough word effect"
    "represents effect god"
    "\<forall> n e x. namesThrough n e \<longrightarrow> represents e x \<longrightarrow> refers n x"
    "\<not> understoodInItself god"
  shows "refers word god \<and> \<not> understoodInItself god"
  using assms by auto

end
