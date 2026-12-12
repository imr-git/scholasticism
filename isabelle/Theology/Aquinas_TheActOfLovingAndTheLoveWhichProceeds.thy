theory Aquinas_TheActOfLovingAndTheLoveWhichProceeds
  imports Aquinas_CountingTheSpiratingPersonsAndTheSinglePrinciple
begin

lemma a_predicate_distributed_as_one_charity_to_the_three_does_not_have_a_single_personal_bearer:
  fixes father spirit :: "'person"
    and charity :: "'person \<Rightarrow> 'kind"
    and divineCharity :: "'kind"
  assumes "\<forall> p. charity p = divineCharity"
    "father \<noteq> spirit"
  shows "charity father = charity spirit \<and> \<not> (\<forall> p. charity p = divineCharity \<longrightarrow> p = spirit)"
  using assms by metis

lemma a_transitive_action_from_lover_to_beloved_would_fail_the_objections_condition_for_a_personal_name:
  fixes love spirit :: "'kind"
    and passes subsists :: "'kind \<Rightarrow> bool"
  assumes "passes love"
    "\<forall> x. passes x \<longrightarrow> \<not> subsists x"
    "subsists spirit"
  shows "\<not> subsists love \<and> love \<noteq> spirit"
  using assms by metis

lemma treating_every_unitive_bond_as_intermediate_in_origin_conflicts_with_procession_from_both:
  fixes father son spirit :: "'person"
    and unites fromBoth :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "fromBoth spirit father son"
    "\<forall> x y z. unites x y z \<longrightarrow> \<not> fromBoth x y z"
  shows "\<not> unites spirit father son"
  using assms by blast

lemma treating_every_person_who_loves_as_the_source_of_personal_love_would_make_the_spirit_a_source:
  fixes spirit :: "'person"
    and loves :: "'person \<Rightarrow> bool"
    and produces :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "loves spirit"
    "\<not> (\<exists> p. produces spirit p)"
  shows "\<not> (\<forall> p. loves p \<longrightarrow> (\<exists> x. produces p x))"
  using assms by blast

lemma the_fire_at_pentecost_signifies_a_change_of_affection_in_the_disciples_who_receive_the_spirit:
  fixes fire heart :: "'kind"
    and visible kindled :: "'kind \<Rightarrow> bool"
    and signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "visible fire"
    "kindled heart \<and> \<not> visible heart"
    "signifies fire heart"
  shows "(signifies fire heart \<and> kindled heart) \<and> fire \<noteq> heart"
  using assms by metis

lemma gregory_identifies_the_spirit_as_love_while_johns_condition_links_loving_with_keeping_the_word:
  fixes hearer :: "'person"
    and professes loves keeps :: "'person \<Rightarrow> bool"
  assumes "professes hearer"
    "\<not> keeps hearer"
    "\<forall> x. loves x \<longrightarrow> keeps x"
  shows "(professes hearer \<and> \<not> loves hearer) \<and> \<not> (\<forall> x. professes x \<longrightarrow> loves x)"
  using assms by blast

lemma self_identity_the_object_as_understood_and_the_object_as_loved_supply_three_respects_of_self_presence:
  fixes self :: "'person"
    and understands loves presentToMind presentToWill :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "understands self self \<and> loves self self"
    "\<forall> x y. understands x y \<longrightarrow> presentToMind y x"
    "\<forall> x y. loves x y \<longrightarrow> presentToWill y x"
  shows "(presentToMind self self \<and> presentToWill self self) \<and> (\<exists> x. presentToMind x self \<and> presentToWill x self)"
  using assms by blast

lemma one_can_refer_to_the_beloved_without_naming_the_relation_of_an_impression_to_its_origin:
  fixes act habit affection :: "'kind"
    and originates absolute :: "'kind \<Rightarrow> bool"
  assumes "absolute act \<and> absolute habit"
    "\<forall> x. absolute x \<longrightarrow> \<not> originates x"
    "originates affection"
  shows "affection \<noteq> act \<and> \<not> (\<forall> x. originates x \<longrightarrow> absolute x)"
  using knowing_as_an_immanent_act_and_the_concept_formed_in_knowing_have_different_relations_to_origin[where act=act and habit=habit and product=affection and originates=originates and consideredAbsolutely=absolute, OF assms] assms by blast

lemma essential_love_personal_love_and_the_notional_act_are_distinguished_by_their_correlates:
  fixes father spirit beloved :: "'person"
    and loves produces :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "loves spirit beloved"
    "produces father spirit"
    "\<not> produces spirit spirit"
  shows "(loves spirit beloved \<and> (\<exists> x. produces x spirit)) \<and> \<not> (\<forall> x. loves x beloved \<longrightarrow> produces x spirit)"
  using assms by blast

lemma augustines_common_charity_and_his_proper_title_have_different_bearers_under_the_two_readings:
  fixes father son spirit :: "'person"
    and charity title :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. charity p"
    "\<forall> p. title p \<longleftrightarrow> p = spirit"
    "father \<noteq> spirit \<and> son \<noteq> spirit"
  shows "(charity father \<and> \<not> title father) \<and> title spirit \<and> \<not> (\<forall> p. charity p \<longleftrightarrow> title p)"
  using the_two_predicates_taken_distributively_and_the_single_personal_title_have_different_extensions[where father=father and son=son and spirit=spirit and holy=charity and spiritual=charity and title=title] assms by blast

lemma an_affection_can_belong_to_the_lover_while_really_referring_to_someone_else:
  fixes affection :: "'kind"
    and lover beloved :: "'person"
    and bearer referent :: "'kind \<Rightarrow> 'person"
  assumes "bearer affection = lover"
    "referent affection = beloved"
    "lover \<noteq> beloved"
  shows "bearer affection \<noteq> referent affection \<and> \<not> (\<forall> a. bearer a = referent a)"
  using assms by metis

lemma mutual_love_can_be_a_bond_between_two_subjects_while_its_origin_is_from_both:
  fixes father son spirit :: "'person"
    and loveBy :: "'person \<Rightarrow> 'person \<Rightarrow> 'person"
    and bond :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and fromSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "loveBy father son = spirit"
    "loveBy son father = spirit"
    "\<forall> p x y. loveBy x y = p \<longrightarrow> loveBy y x = p \<longrightarrow> bond p x y"
    "fromSource spirit father \<and> fromSource spirit son"
  shows "(bond spirit father son \<and> fromSource spirit father \<and> fromSource spirit son) \<and> \<not> (\<forall> x y z. bond x y z \<longrightarrow> \<not> fromSource x y)"
  using the_same_personal_love_can_ground_the_concord_of_father_and_son[where father=father and son=son and spirit=spirit and loveBy=loveBy and isBond=bond, OF assms(1-3)] assms(4) by blast

lemma the_spirit_loves_by_the_common_nature_without_originating_another_personal_love:
  fixes father spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and loves :: "'kind \<Rightarrow> bool"
    and spirates :: "'person \<Rightarrow> bool"
  assumes "nature father = nature spirit"
    "loves (nature father)"
    "spirates father"
    "\<not> spirates spirit"
  shows "(loves (nature spirit) \<and> \<not> spirates spirit) \<and> \<not> (\<forall> p. loves (nature p) \<longrightarrow> spirates p)"
  using the_son_is_intelligent_by_the_common_nature_without_begetting_a_further_word[where father=father and son=spirit and nature=nature and knows=loves and produces=spirates, OF assms] assms(4) by blast

end
