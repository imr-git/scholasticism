theory Aquinas_TheAgentThePowerAndTheNatureCommunicated
  imports Aquinas_TheActivePrincipleOfBegettingAndSpiration
begin

lemma power_as_a_principle_of_another_person_would_be_wholly_relational_if_its_primary_referent_were_the_relation_of_being_a_principle:
  fixes power relationOfOrigin :: "'kind"
    and isPrinciple relativeName :: "'kind \<Rightarrow> bool"
  assumes "isPrinciple power"
    "\<forall> x. isPrinciple x \<longrightarrow> x = relationOfOrigin"
    "relativeName relationOfOrigin"
  shows "power = relationOfOrigin \<and> relativeName power"
  using assms by metis

lemma the_objection_transfers_a_relational_signification_from_act_to_power_through_identity_in_reality:
  fixes power generation :: "'kind"
    and reference :: "'kind \<Rightarrow> 'kind"
    and relativeMode :: "'kind \<Rightarrow> bool"
  assumes "reference power = reference generation"
    "relativeMode generation"
    "\<forall> x y. reference x = reference y \<longrightarrow> relativeMode y \<longrightarrow> relativeMode x"
  shows "relativeMode power \<and> relativeMode generation"
  using assms by blast

lemma exclusivity_to_the_father_would_preclude_an_essential_meaning_if_the_whole_expression_were_an_unqualified_essential_name:
  fixes father son :: "'person"
    and generationPower :: "'kind"
    and essential :: "'kind \<Rightarrow> bool"
    and bears :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "bears father generationPower \<and> \<not> bears son generationPower"
    "\<forall> n. essential n \<longrightarrow> bears father n \<longrightarrow> bears son n"
  shows "\<not> essential generationPower \<and> father \<noteq> son"
  using assms by metis

lemma the_comparison_with_willing_to_generate_supports_an_essential_head_despite_the_notional_complement:
  fixes willHead powerHead actComplement :: "'kind"
    and sameConstruction :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and essentialHead personalComplement :: "'kind \<Rightarrow> bool"
  assumes "essentialHead willHead"
    "sameConstruction willHead powerHead"
    "\<forall> x y. sameConstruction x y \<longrightarrow> essentialHead x \<longrightarrow> essentialHead y"
    "personalComplement actComplement"
  shows "essentialHead powerHead \<and> personalComplement actComplement"
  using assms by blast

lemma likeness_in_the_form_of_production_identifies_the_divine_nature_as_what_the_father_begets_by:
  fixes father son :: "'person"
    and nature formOfProduction :: "'person \<Rightarrow> 'kind"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> a c. begets a c \<longrightarrow> formOfProduction a = nature c"
    "nature father = nature son"
    "\<forall> p. \<not> begets p p"
  shows "formOfProduction father = nature father \<and> formOfProduction father = nature son \<and> father \<noteq> son"
  using assms by metis

lemma if_the_individual_mark_were_the_form_communicated_socrates_would_generate_socrates_and_the_father_a_father:
  fixes socrates child father son :: "'person"
    and personalMark :: "'person \<Rightarrow> 'kind"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "begets socrates child \<and> begets father son"
    "socrates \<noteq> child \<and> father \<noteq> son"
    "\<forall> p q. personalMark p = personalMark q \<longrightarrow> p = q"
  shows "(personalMark socrates \<noteq> personalMark child \<and> personalMark father \<noteq> personalMark son) \<and> \<not> (\<forall> p q. begets p q \<longrightarrow> personalMark p = personalMark q)"
  using assms by blast

lemma lombards_shared_natural_power_and_unshared_personal_role_rule_out_reading_power_to_generate_as_relational_only:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and power :: "'kind \<Rightarrow> 'kind"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and canBeFather canBeSon :: "'person \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> p q. begets p q \<longrightarrow> nature p = nature q"
    "\<forall> p. \<not> begets p p"
    "\<forall> p. canBeFather p \<longleftrightarrow> p = father"
    "\<forall> p. canBeSon p \<longleftrightarrow> p = son"
  shows "(power (nature father) = power (nature son) \<and> \<not> canBeFather son) \<and> (canBeSon son \<and> \<not> canBeSon father)"
  using the_same_natural_power_can_ground_distinct_personal_roles_without_an_exchange_of_fatherhood_and_sonship[where father=father and son=son and nature=nature and power=power and begets=begets and canBeFather=canBeFather and canBeSon=canBeSon] assms by blast

lemma distinguishing_begetter_and_begotten_does_not_require_two_numerically_distinct_natures_by_which_the_begetter_generates:
  fixes human child father son :: "'person"
    and nature species :: "'person \<Rightarrow> 'kind"
  assumes "nature human \<noteq> nature child \<and> species human = species child"
    "father \<noteq> son \<and> nature father = nature son"
    "species father = species son"
  shows "(\<exists> a b. species a = species b \<and> nature a \<noteq> nature b) \<and> \<not> (\<forall> a b. a \<noteq> b \<longrightarrow> species a = species b \<longrightarrow> nature a \<noteq> nature b)"
  using assms by metis

lemma identity_of_the_power_and_act_in_reality_fails_to_transfer_their_mode_of_signifying:
  fixes powerWord actWord :: "'kind"
    and reference mode :: "'kind \<Rightarrow> 'kind"
  assumes "reference powerWord = reference actWord"
    "mode powerWord \<noteq> mode actWord"
  shows "powerWord \<noteq> actWord \<and> \<not> (\<exists> f. \<forall> n. mode n = f (reference n))"
  using distinct_modes_of_signifying_the_same_order_require_neither_two_origins_nor_identity_of_the_expressions[where actWord=powerWord and relationWord=actWord and reference=reference and mode=mode] assms by blast

lemma a_common_head_and_a_restricted_modifier_yield_a_phrase_that_applies_only_to_the_father:
  fixes father son :: "'person"
    and divine hasPower paternal qualifiedPower :: "'person \<Rightarrow> bool"
  assumes "divine father \<and> divine son \<and> father \<noteq> son"
    "\<forall> p. divine p \<longrightarrow> hasPower p"
    "\<forall> p. paternal p \<longleftrightarrow> p = father"
    "\<forall> p. qualifiedPower p \<longleftrightarrow> hasPower p \<and> paternal p"
  shows "(hasPower son \<and> \<not> qualifiedPower son) \<and> (\<forall> p. qualifiedPower p \<longleftrightarrow> p = father)"
  using assms by metis

end
