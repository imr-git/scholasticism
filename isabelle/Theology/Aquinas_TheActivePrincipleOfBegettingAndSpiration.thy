theory Aquinas_TheActivePrincipleOfBegettingAndSpiration
  imports Aquinas_BirthFromTheFatherAndTheSensesOfFrom
begin

lemma excluding_personal_production_as_making_and_passive_potency_exhausts_the_objectors_division_only_if_every_active_power_makes:
  fixes generative :: "'kind"
    and power activePower passivePower makes :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. power k \<longrightarrow> activePower k \<or> passivePower k"
    "\<forall> k. activePower k \<longrightarrow> makes k"
    "\<not> passivePower generative \<and> \<not> makes generative"
  shows "\<not> power generative \<and> \<not> activePower generative"
  using assms by blast

lemma a_power_whose_object_must_be_contingent_could_not_be_a_power_toward_a_necessary_person:
  fixes son :: "'person"
    and necessary contingent objectOfPower :: "'person \<Rightarrow> bool"
  assumes "necessary son"
    "\<forall> p. necessary p \<longrightarrow> \<not> contingent p"
    "\<forall> p. objectOfPower p \<longrightarrow> contingent p"
  shows "\<not> contingent son \<and> \<not> objectOfPower son"
  using assms by blast

lemma the_exclusion_of_power_relative_to_simple_understanding_and_willing_reaches_the_two_origins_only_via_a_rule_of_transfer:
  fixes understanding willing birth procession :: "'kind"
    and inMode :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and hasPower :: "'kind \<Rightarrow> bool"
  assumes "inMode birth understanding \<and> inMode procession willing"
    "\<not> hasPower understanding \<and> \<not> hasPower willing"
    "\<forall> x m. inMode x m \<longrightarrow> \<not> hasPower m \<longrightarrow> \<not> hasPower x"
  shows "\<not> hasPower birth \<and> \<not> hasPower procession"
  using assms by blast

lemma augustines_dilemma_excludes_both_inability_and_unwillingness_to_give_the_son_equality:
  fixes father son :: "'person"
    and couldGive givesEqual :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and weak envious :: "'person \<Rightarrow> bool"
  assumes "\<not> couldGive father son \<longrightarrow> weak father"
    "couldGive father son \<longrightarrow> \<not> givesEqual father son \<longrightarrow> envious father"
    "\<not> weak father \<and> \<not> envious father"
  shows "couldGive father son \<and> givesEqual father son"
  using assms by blast

lemma the_three_assignments_of_a_principle_of_action_give_the_father_generative_power_and_both_sources_spirative_power:
  fixes father son :: "'person"
    and generation spiration :: "'kind"
    and performs holdsPower :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and grounds :: "'kind \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "performs father generation \<and> performs father spiration \<and> performs son spiration"
    "\<forall> p a. performs p a \<longrightarrow> (\<exists> g. grounds g p a)"
    "\<forall> g p a. grounds g p a \<longrightarrow> holdsPower p a"
  shows "holdsPower father generation \<and> holdsPower father spiration \<and> holdsPower son spiration"
  using assms by blast

lemma the_ground_of_common_spiration_can_be_one_while_the_fathers_ground_as_begetter_differs:
  fixes father son spirit :: "'person"
    and paternity filiation spiration :: "'kind"
    and bears :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and ground :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind"
  assumes "\<not> bears son paternity \<and> \<not> bears father filiation"
    "bears father spiration \<and> bears son spiration"
    "ground father son = paternity"
    "ground father spirit = spiration \<and> ground son spirit = spiration"
  shows "ground father son \<noteq> ground father spirit \<and> ground father spirit = ground son spirit"
  using the_common_spiration_and_the_private_paternity_supply_different_grounds_for_the_same_subject_to_be_principle[where father=father and son=son and spirit=spirit and paternity=paternity and filiation=filiation and spiration=spiration and bears=bears and ground=ground] assms by blast

lemma an_unmade_person_proceeding_from_another_breaks_the_rule_that_every_term_of_an_active_power_is_made:
  fixes father son :: "'person"
    and givesOrigin activeToward :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and made :: "'person \<Rightarrow> bool"
  assumes "givesOrigin father son"
    "\<not> made son"
    "\<forall> a b. givesOrigin a b \<longrightarrow> activeToward a b"
  shows "(activeToward father son \<and> \<not> made son) \<and> \<not> (\<forall> a b. activeToward a b \<longrightarrow> made b)"
  using assms by blast

lemma an_invariant_divine_birth_is_possible_in_the_inclusive_sense_and_excludes_the_alternative_required_for_contingency:
  fixes actualState :: "'kind"
    and admitted godExists sonIsBegotten :: "'kind \<Rightarrow> bool"
  assumes "admitted actualState"
    "\<forall> t. admitted t \<longrightarrow> godExists t \<and> sonIsBegotten t"
  shows "((\<exists> t. admitted t \<and> godExists t) \<and> (\<exists> t. admitted t \<and> sonIsBegotten t)) \<and> \<not> (\<exists> t. admitted t \<and> \<not> sonIsBegotten t)"
  using assms by blast

lemma a_real_terminus_can_differ_by_person_or_by_essence_while_the_simple_divine_action_is_only_conceptually_distinguished_from_its_agent:
  fixes creation generation understanding willing :: "'kind"
    and otherEssence otherPerson distinctTerm powerInProperSense :: "'kind \<Rightarrow> bool"
  assumes "otherEssence creation \<and> otherPerson generation"
    "\<forall> a. otherEssence a \<or> otherPerson a \<longrightarrow> distinctTerm a"
    "\<forall> a. powerInProperSense a \<longleftrightarrow> distinctTerm a"
    "\<not> distinctTerm understanding \<and> \<not> distinctTerm willing"
  shows "(powerInProperSense creation \<and> powerInProperSense generation) \<and> \<not> powerInProperSense understanding \<and> \<not> powerInProperSense willing"
  using assms by blast

end
