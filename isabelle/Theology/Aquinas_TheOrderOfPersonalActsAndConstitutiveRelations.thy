theory Aquinas_TheOrderOfPersonalActsAndConstitutiveRelations
  imports Aquinas_AbstractingTheDeterminingRelationFromAHypostasis
begin

lemma the_eternal_begetting_confessed_by_lombard_entails_uninterrupted_relational_fatherhood_without_by_itself_fixing_constitutive_priority:
  fixes generates paternal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. generates t"
    "\<forall> t. generates t \<longrightarrow> paternal t"
  shows "(\<forall> t. paternal t) \<and> \<not> (\<exists> a b. paternal a \<and> \<not> paternal b)"
  using everlasting_paternity_excludes_a_loss_of_the_personal_property[where paternal=paternal] assms by blast

lemma the_rule_for_a_relation_founded_on_an_act_places_generation_before_paternity_under_its_relational_description:
  fixes equality quantity paternity generation :: "'kind"
    and founded before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "founded equality quantity"
    "founded paternity generation"
    "\<forall> r g. founded r g \<longrightarrow> before g r"
  shows "before quantity equality \<and> before generation paternity"
  using assms by blast

lemma transferring_the_order_of_passive_birth_to_active_begetting_requires_an_additional_symmetry:
  fixes birth filiation begetting paternity :: "'kind"
    and before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and paired :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "before birth filiation"
    "paired birth begetting \<and> paired filiation paternity"
    "\<forall> a b c d. paired a c \<longrightarrow> paired b d \<longrightarrow> before a b \<longrightarrow> before c d"
  shows "before begetting paternity \<and> before birth filiation"
  using assms by blast

lemma paternity_precedes_the_action_in_thought_if_it_constitutes_the_agent_from_whom_the_action_proceeds:
  fixes paternity father generation :: "'kind"
    and constitutes actOf before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "constitutes paternity father"
    "actOf generation father"
    "\<forall> f p. constitutes f p \<longrightarrow> before f p"
    "\<forall> a p. actOf a p \<longrightarrow> before p a"
    "\<forall> a b c. before a b \<longrightarrow> before b c \<longrightarrow> before a c"
  shows "before paternity generation \<and> before father generation"
  using assms by blast

lemma when_relations_merely_manifest_prior_subjects_the_account_has_no_constitutive_reversal_to_balance_priority_of_the_act:
  fixes manifesting constituting :: "'kind"
    and formOfSubject :: "'kind \<Rightarrow> bool"
    and actionFirst agentFirst :: "'kind \<Rightarrow> bool"
  assumes "\<not> formOfSubject manifesting \<and> formOfSubject constituting"
    "\<forall> v. \<not> formOfSubject v \<longrightarrow> actionFirst v"
    "\<forall> v. formOfSubject v \<longrightarrow> agentFirst v"
  shows "(actionFirst manifesting \<and> agentFirst constituting) \<and> manifesting \<noteq> constituting"
  using assms by metis

lemma birth_and_passive_procession_precede_the_constitutive_properties_of_the_persons_reached_by_those_origins:
  fixes birth procession filiation spiritProperty son spirit :: "'kind"
    and wayTo constitutedBy before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "wayTo birth son \<and> wayTo procession spirit"
    "constitutedBy son filiation \<and> constitutedBy spirit spiritProperty"
    "\<forall> originPath p r. wayTo originPath p \<longrightarrow> constitutedBy p r \<longrightarrow> before originPath r"
  shows "before birth filiation \<and> before procession spiritProperty"
  using assms by blast

lemma active_spiration_precedes_its_common_unnamed_relation_without_constituting_either_actor_by_that_relation:
  fixes father son :: "'person"
    and act commonProperty :: "'kind"
    and bears :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and founded before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "bears commonProperty father \<and> bears commonProperty son"
    "father \<noteq> son"
    "founded commonProperty act"
    "\<forall> r a. founded r a \<longrightarrow> before a r"
  shows "before act commonProperty \<and> \<not> (\<forall> p q. bears commonProperty p \<longrightarrow> bears commonProperty q \<longrightarrow> p = q)"
  using assms by blast

lemma generation_precedes_paternity_as_relative_while_paternity_as_constituting_the_father_precedes_generation:
  fixes paternalForm generation paternalRelation :: "'kind"
    and before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "before paternalForm generation"
    "before generation paternalRelation"
    "\<forall> a b c. before a b \<longrightarrow> before b c \<longrightarrow> before a c"
    "\<forall> a. \<not> before a a"
  shows "before paternalForm paternalRelation \<and> paternalForm \<noteq> paternalRelation \<and> \<not> before paternalRelation paternalForm"
  using assms by metis

lemma lombards_same_bearer_allows_two_explanatory_orders_because_father_signifies_more_than_the_relation_alone:
  fixes fatherName begetting relativeUse subsistingUse :: "'kind"
    and denotesBearer propertyOnly :: "'kind \<Rightarrow> bool"
    and before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "denotesBearer fatherName"
    "\<forall> n. propertyOnly n \<longrightarrow> \<not> denotesBearer n"
    "before begetting relativeUse"
    "before subsistingUse begetting"
    "\<forall> x y. before x y \<longrightarrow> \<not> before y x"
  shows "\<not> propertyOnly fatherName \<and> (before begetting relativeUse \<and> before subsistingUse begetting) \<and> relativeUse \<noteq> subsistingUse"
  using a_name_designating_a_bearer_cannot_be_a_property_only_sign[where fatherName=fatherName and propertyOnly=propertyOnly and designatesBearer=denotesBearer] assms by metis

lemma the_rule_about_a_relations_foundation_addresses_only_the_relational_account:
  fixes act relation form :: "'kind"
    and founded before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "founded relation act"
    "\<forall> r a. founded r a \<longrightarrow> before a r"
    "before form act"
    "\<forall> a b. before a b \<longrightarrow> \<not> before b a"
  shows "before act relation \<and> \<not> before act form \<and> \<not> (\<forall> x. before act x)"
  using assms by blast

lemma the_path_to_the_son_and_the_action_from_the_father_have_opposite_relations_to_their_personal_grounds:
  fixes birth filiation generation paternity :: "'kind"
    and before :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "before birth filiation"
    "before paternity generation"
    "\<forall> x y. before x y \<longrightarrow> \<not> before y x"
  shows "(before birth filiation \<and> before paternity generation) \<and> \<not> (before birth filiation \<longrightarrow> before generation paternity)"
  using assms by blast

end
