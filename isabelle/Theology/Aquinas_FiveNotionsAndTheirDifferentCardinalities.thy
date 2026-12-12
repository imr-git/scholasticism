theory Aquinas_FiveNotionsAndTheirDifferentCardinalities
  imports Aquinas_TheOneSubjectAndItsSeveralNotions
begin

lemma if_every_notion_were_a_relation_the_four_relations_would_exhaust_the_notions:
  fixes paternity filiation spiration procession :: "'kind"
    and notion relation :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. notion n \<longrightarrow> relation n"
    "\<forall> n. relation n \<longrightarrow> n = paternity \<or> n = filiation \<or> n = spiration \<or> n = procession"
  shows "\<forall> n. notion n \<longrightarrow> n \<noteq> paternity \<longrightarrow> n \<noteq> filiation \<longrightarrow> n \<noteq> spiration \<longrightarrow> n = procession"
  using assms by blast

lemma transferring_every_explanatory_count_to_the_bearer_would_make_the_divine_subject_fivefold:
  fixes persons notions :: "nat"
    and allCountsTransfer :: "bool"
  assumes "allCountsTransfer \<longrightarrow> persons = notions"
    "persons = 3"
    "notions = 5"
  shows "persons \<noteq> notions \<and> \<not> allCountsTransfer"
  using assms by auto

lemma the_dilemma_from_three_properties_of_the_father_needs_a_substitution_rule_for_their_formal_accounts:
  fixes paternity spiration :: "'kind"
    and father :: "'person"
    and bearer :: "'kind \<Rightarrow> 'person"
    and account :: "'kind \<Rightarrow> 'kind"
  assumes "bearer paternity = father \<and> bearer spiration = father"
    "account paternity \<noteq> account spiration"
  shows "bearer paternity = bearer spiration \<and> \<not> (\<forall> p q. bearer p = bearer q \<longrightarrow> account p = account q)"
  using assms by metis

lemma a_sixth_notion_would_follow_if_every_negative_endpoint_had_the_status_of_innascibility:
  fixes unoriginated noSuccessor :: "'kind"
    and negativeEndpoint accepted :: "'kind \<Rightarrow> bool"
  assumes "negativeEndpoint unoriginated \<and> negativeEndpoint noSuccessor"
    "\<forall> n. negativeEndpoint n \<longrightarrow> accepted n"
    "unoriginated \<noteq> noSuccessor"
  shows "accepted unoriginated \<and> accepted noSuccessor \<and> unoriginated \<noteq> noSuccessor"
  using assms by auto

lemma a_notion_shared_by_son_and_spirit_would_follow_if_a_common_source_gave_one_specific_mode_of_origin:
  fixes father son spirit :: "'person"
    and source :: "'person \<Rightarrow> 'person"
    and mode :: "'person \<Rightarrow> 'kind"
  assumes "source son = father \<and> source spirit = father"
    "\<forall> p q. source p = source q \<longrightarrow> mode p = mode q"
  shows "source son = source spirit \<and> mode son = mode spirit"
  using assms by metis

datatype personal_notion_32 = Unoriginated32 | Fatherhood32 | Sonship32 | CommonSpiration32 | Procession32

definition personal_notions_32 :: "personal_notion_32 list" where
  "personal_notions_32 = [Unoriginated32, Fatherhood32, Sonship32, CommonSpiration32, Procession32]"

definition constitutes_person_32 :: "personal_notion_32 \<Rightarrow> bool" where
  "constitutes_person_32 n = (n = Fatherhood32 \<or> n = Sonship32 \<or> n = Procession32)"

lemma the_five_notions_give_four_positive_relations_four_proper_properties_and_three_constitutive_properties:
  "distinct personal_notions_32 \<and>
   (\<forall>n. n \<in> set personal_notions_32) \<and>
   length personal_notions_32 = 5 \<and>
   length (filter (\<lambda>n. n \<noteq> Unoriginated32) personal_notions_32) = 4 \<and>
   length (filter (\<lambda>n. n \<noteq> CommonSpiration32) personal_notions_32) = 4 \<and>
   length (filter constitutes_person_32 personal_notions_32) = 3"
proof -
  have covers: "\<forall>n. n \<in> set personal_notions_32"
  proof
    fix n :: personal_notion_32
    show "n \<in> set personal_notions_32" by (cases n) (simp_all add: personal_notions_32_def)
  qed
  show ?thesis using covers by (simp add: personal_notions_32_def constitutes_person_32_def)
qed

lemma two_actual_bearers_of_common_spiration_exclude_it_from_the_proper_properties:
  fixes father son :: "'person"
    and spiration paternity :: "'kind"
    and belongs :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and proper :: "'kind \<Rightarrow> bool"
  assumes "belongs spiration father \<and> belongs spiration son"
    "father \<noteq> son"
    "\<forall> n. proper n \<longleftrightarrow> (\<forall> p q. belongs n p \<longrightarrow> belongs n q \<longrightarrow> p = q)"
    "\<forall> p. belongs paternity p \<longrightarrow> p = father"
  shows "(\<not> proper spiration \<and> proper paternity) \<and> spiration \<noteq> paternity"
  using notions_shared_and_person_constituting[where father=father and son=son and spiration=spiration and paternity=paternity and belongs=belongs and proper=proper, OF assms] by auto

lemma innascibility_counts_as_a_notion_without_being_a_fifth_positive_relation:
  fixes innascibility :: "'kind"
    and identifies positiveRelation :: "'kind \<Rightarrow> bool"
  assumes "identifies innascibility \<and> \<not> positiveRelation innascibility"
  shows "(\<exists> n. identifies n \<and> \<not> positiveRelation n) \<and> \<not> (\<forall> n. identifies n \<longrightarrow> positiveRelation n)"
  using assms by auto

lemma different_constants_for_the_notion_count_and_the_person_count_exclude_transferring_fivefold_to_the_subject:
  fixes father :: "'person"
    and n m :: "'kind"
    and ofWhom :: "'kind \<Rightarrow> 'person"
  assumes "n \<noteq> m"
    "ofWhom n = father \<and> ofWhom m = father"
  shows "(\<exists> x y. x \<noteq> y \<and> ofWhom x = ofWhom y) \<and> \<not> (\<forall> x y. ofWhom x = ofWhom y \<longrightarrow> x = y)"
  using assms by metis

lemma predicating_power_of_knowledge_does_not_identify_the_formal_accounts_of_the_two_attributes:
  fixes power knowledge :: "'kind"
    and reality :: "'kind \<Rightarrow> 'person"
    and account :: "'kind \<Rightarrow> 'kind"
  assumes "reality power = reality knowledge"
    "account power \<noteq> account knowledge"
  shows "power \<noteq> knowledge \<and> \<not> (\<forall> p q. reality p = reality q \<longrightarrow> account p = account q)"
  using assms by metis

lemma absence_of_a_further_person_from_the_spirit_does_not_qualify_on_the_same_ground_as_the_fathers_innascibility:
  fixes underived noFurther :: "'kind"
    and negative disclosesDignity qualifies :: "'kind \<Rightarrow> bool"
  assumes "negative underived \<and> disclosesDignity underived"
    "negative noFurther \<and> \<not> disclosesDignity noFurther"
    "\<forall> n. qualifies n \<longrightarrow> disclosesDignity n"
  shows "\<not> qualifies noFurther \<and> \<not> (\<forall> n. negative n \<longrightarrow> disclosesDignity n) \<and> underived \<noteq> noFurther"
  using assms by blast

lemma one_specific_mode_of_active_spiration_does_not_make_generation_and_procession_one_specific_mode_of_reception:
  fixes father son spirit :: "'person"
    and fromWhom :: "'person \<Rightarrow> 'person"
    and receivedMode givesSpirit :: "'person \<Rightarrow> 'kind"
  assumes "fromWhom son = father \<and> fromWhom spirit = father"
    "receivedMode son \<noteq> receivedMode spirit"
    "givesSpirit father = givesSpirit son"
  shows "(givesSpirit father = givesSpirit son \<and> fromWhom son = fromWhom spirit) \<and> \<not> (\<forall> p q. fromWhom p = fromWhom q \<longrightarrow> receivedMode p = receivedMode q)"
  using assms by metis

end
