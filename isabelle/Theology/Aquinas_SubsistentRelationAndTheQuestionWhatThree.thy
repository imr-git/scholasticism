theory Aquinas_SubsistentRelationAndTheQuestionWhatThree
  imports Lombard_Trinitarian_Witness_Arguments Aquinas_DivinePredicationAndTheVocabularyOfPerson
begin

lemma augustines_absolute_use_of_person_carries_a_common_predicate_without_carrying_fatherhood_to_the_son:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and personal :: "'kind \<Rightarrow> bool"
    and paternal :: "'person \<Rightarrow> bool"
  assumes "nature father = nature son"
    "personal (nature father)"
    "paternal father"
    "\<not> paternal son"
  shows "(personal (nature father) \<and> personal (nature son)) \<and> \<not> (\<forall> p. personal (nature p) \<longrightarrow> paternal p)"
  using the_essential_reading_of_person_does_not_distinguish_the_father_from_the_son[where father=father and son=son and nature=nature and personal=personal and paternal=paternal, OF assms] assms(2) by blast

lemma a_heavenly_witness_text_can_preserve_distinct_witnesses_while_speaking_of_one_godhead:
  fixes father word spirit :: "'person"
    and testifies nature :: "'person \<Rightarrow> 'kind"
    and godhead :: "'kind"
    and divine :: "'person \<Rightarrow> bool"
  assumes "father \<noteq> word"
    "testifies father = testifies word \<and> testifies word = testifies spirit"
    "divine father \<and> divine word \<and> divine spirit"
    "\<forall> p. divine p \<longrightarrow> nature p = godhead"
  shows "(nature father = nature spirit \<and> testifies father = testifies spirit) \<and> \<not> (\<forall> a b. testifies a = testifies b \<longrightarrow> a = b)"
  proof -
  note h = the_three_heavenly_witnesses_support_essential_unity_on_lombards_stated_reading[where father=father and word=word and spirit=spirit and testifies=testifies and nature=nature and godhead=godhead and divine=divine, OF assms]
  have nf: "nature father = nature spirit" using h by simp
  have ts: "testifies father = testifies spirit" using h by blast
  show ?thesis using nf ts assms(1,2) by blast
qed

lemma answering_what_three_implies_essential_signification_only_if_the_question_itself_asks_after_essence:
  fixes whatThree persons essence :: "'kind"
    and asks :: "'kind \<Rightarrow> 'kind"
    and adequate signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "asks whatThree = essence"
    "adequate persons whatThree"
    "\<forall> w q. adequate w q \<longrightarrow> signifies w (asks q)"
  shows "signifies persons essence \<and> \<not> (\<exists> w. adequate w whatThree \<and> \<not> signifies w essence)"
  using the_schools_argument_from_what_the_three_are_requires_its_semantic_premise_about_an_adequate_answer[where whatThree=whatThree and persons=persons and essence=essence and asks=asks and adequate=adequate and signifies=signifies, OF assms] by blast

lemma using_the_common_definition_as_exhaustive_for_a_divine_person_would_preclude_a_specific_relational_condition:
  fixes relation substance :: "'kind"
    and inGeneral inSpecial :: "'kind \<Rightarrow> bool"
  assumes "inGeneral substance \<and> \<not> inGeneral relation"
    "\<forall> f. inSpecial f \<longrightarrow> inGeneral f"
  shows "\<not> inSpecial relation"
  using assms by auto

lemma an_extra_relational_condition_would_yield_equivocation_if_every_difference_of_specific_conditions_destroyed_common_meaning:
  fixes divine human angel :: "'kind"
    and distinguishedByOrigin :: "'kind \<Rightarrow> bool"
    and equivocal :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "distinguishedByOrigin divine \<and> \<not> distinguishedByOrigin human \<and> \<not> distinguishedByOrigin angel"
    "\<forall> p q. distinguishedByOrigin p \<longrightarrow> \<not> distinguishedByOrigin q \<longrightarrow> equivocal p q"
  shows "equivocal divine human \<and> equivocal divine angel"
  using assms by auto

lemma the_relational_names_distinguish_the_persons_in_a_way_that_common_predicates_cannot:
  fixes father son :: "'person"
    and fatherName :: "'kind"
    and applies :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and essential personalTitle relative :: "'kind \<Rightarrow> bool"
  assumes "applies fatherName father \<and> \<not> applies fatherName son"
    "\<forall> n. essential n \<longrightarrow> applies n father \<longrightarrow> applies n son"
    "personalTitle fatherName"
    "\<forall> n. personalTitle n \<longrightarrow> essential n \<or> relative n"
  shows "\<not> essential fatherName \<and> relative fatherName"
  using assms by blast

lemma a_plural_confession_could_not_distinguish_three_if_its_whole_content_were_just_the_one_essence:
  fixes father son :: "'person"
    and nature countedAs :: "'person \<Rightarrow> 'kind"
  assumes "father \<noteq> son"
    "nature father = nature son"
    "\<forall> p. countedAs p = nature p"
  shows "countedAs father = countedAs son \<and> \<not> (\<forall> p q. countedAs p = countedAs q \<longrightarrow> p = q)"
  using assms(1,2) assms(3)[rule_format, of father] assms(3)[rule_format, of son] by metis

lemma the_specific_account_of_a_human_can_contain_a_condition_the_generic_account_of_an_animal_leaves_open:
  fixes horse :: "'kind"
    and animal human rational :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. human x \<longrightarrow> animal x \<and> rational x"
    "animal horse \<and> \<not> rational horse"
  shows "(\<forall> x. human x \<longrightarrow> rational x) \<and> \<not> human horse \<and> \<not> (\<forall> x. animal x \<longrightarrow> rational x)"
  using assms by auto

lemma a_divine_person_has_a_constitutive_relation_of_origin_that_shares_the_being_of_its_subsistent_bearer:
  fixes father :: "'person"
    and personal subsists :: "'person \<Rightarrow> bool"
    and constitutes :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and relational :: "'kind \<Rightarrow> bool"
    and relationBeing :: "'kind \<Rightarrow> 'kind"
    and bearerBeing :: "'person \<Rightarrow> 'kind"
  assumes "personal father"
    "\<forall> p. personal p \<longrightarrow> subsists p"
    "\<forall> p. personal p \<longrightarrow> (\<exists> r. constitutes r p)"
    "\<forall> r p. constitutes r p \<longrightarrow> relational r"
    "\<forall> r p. constitutes r p \<longrightarrow> relationBeing r = bearerBeing p"
  shows "subsists father \<and> (\<exists> r. relational r \<and> constitutes r father \<and> relationBeing r = bearerBeing father)"
  proof -
  note h = divine_person_signifies_subsisting_relation[where personal=personal and subsistent=subsists and constitutes=constitutes and relational=relational, OF assms(2-4)]
  show ?thesis using h assms(1,5) by blast
qed

lemma the_two_orders_of_direct_and_indirect_signification_can_pick_out_one_subsisting_subject:
  fixes relativeRoute essentialRoute :: "'kind"
    and referent formalFocus :: "'kind \<Rightarrow> 'kind"
    and pointsToOpposite :: "'kind \<Rightarrow> bool"
  assumes "referent relativeRoute = referent essentialRoute"
    "pointsToOpposite (formalFocus relativeRoute)"
    "\<not> pointsToOpposite (formalFocus essentialRoute)"
  shows "(referent relativeRoute = referent essentialRoute \<and> formalFocus relativeRoute \<noteq> formalFocus essentialRoute) \<and> relativeRoute \<noteq> essentialRoute"
  using one_reality_under_absolute_and_relative_accounts[where essence=essentialRoute and relationTerm=relativeRoute and reality=referent and account=formalFocus and impliesOpposite=pointsToOpposite, OF assms] by auto

lemma a_name_spoken_of_the_subject_can_have_its_personal_ground_in_an_opposed_relation:
  fixes father son :: "'person"
    and paternity :: "'kind"
    and being :: "'person \<Rightarrow> 'kind"
    and signifies :: "'kind \<Rightarrow> 'kind"
    and borneBy :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and namedInItself :: "'person \<Rightarrow> bool"
  assumes "namedInItself father"
    "borneBy paternity father"
    "\<forall> r p. borneBy r p \<longrightarrow> signifies r = being p"
    "\<forall> p. borneBy paternity p \<longrightarrow> p = father"
    "son \<noteq> father"
  shows "namedInItself father \<and> (signifies paternity = being father \<and> \<not> borneBy paternity son)"
  using intrinsic_relation_determines_its_personal_bearer[where father=father and son=son and paternity=paternity and reality=being and signifies=signifies and inheres=borneBy, OF assms(2-5)] assms(1) by blast

lemma the_question_what_swims_in_the_sea_can_be_answered_by_identifying_a_subject:
  fixes fishReply seaQuestion :: "'kind"
    and adequate :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and identifiesSwimmer suppliesDefinition :: "'kind \<Rightarrow> bool"
  assumes "adequate fishReply seaQuestion \<and> identifiesSwimmer fishReply"
    "\<not> suppliesDefinition fishReply"
  shows "(\<exists> w. adequate w seaQuestion \<and> identifiesSwimmer w) \<and> \<not> (\<forall> w q. adequate w q \<longrightarrow> suppliesDefinition w)"
  using assms by auto

lemma an_incommunicable_subject_in_the_divine_nature_requires_a_personal_difference_unexplained_by_a_common_nature:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and originDifference :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "father \<noteq> son"
    "nature father = nature son"
    "\<forall> x y. x \<noteq> y \<longrightarrow> nature x = nature y \<longrightarrow> originDifference x y"
  shows "originDifference father son \<and> \<not> (\<forall> x y. originDifference x y \<longrightarrow> nature x \<noteq> nature y)"
  using assms by blast

lemma horse_and_ass_supply_a_counterexample_to_inferring_equivocation_from_every_difference_in_specific_accounts:
  fixes horse ass :: "'kind"
    and specificAccount genericAccount :: "'kind \<Rightarrow> 'kind"
  assumes "specificAccount horse \<noteq> specificAccount ass"
    "genericAccount horse = genericAccount ass"
  shows "(\<exists> x y. specificAccount x \<noteq> specificAccount y \<and> genericAccount x = genericAccount y) \<and> \<not> (\<forall> x y. specificAccount x \<noteq> specificAccount y \<longrightarrow> genericAccount x \<noteq> genericAccount y)"
  using assms by blast

end
