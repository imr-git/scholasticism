theory Aquinas_TheAblativeOfLoveAndTheTreeInFlower
  imports Aquinas_TheActOfLovingAndTheLoveWhichProceeds
begin

lemma the_objection_by_analogy_requires_equal_causal_readings_for_begotten_wisdom_and_proceeding_love:
  fixes wisdom being generated made love :: "bool"
  assumes "wisdom \<longrightarrow> being"
    "being \<longrightarrow> generated \<or> made"
    "\<not> generated"
    "\<not> made"
    "love \<longrightarrow> wisdom"
  shows "\<not> wisdom \<and> \<not> love"
  using wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode[OF assms(1-4)] assms(5) by blast

lemma eliminating_both_readings_of_to_love_requires_a_different_parallel_for_each:
  fixes essential notional love knowsBySon spiratesBySpirit :: "bool"
  assumes "love \<longrightarrow> essential \<or> notional"
    "essential \<longrightarrow> knowsBySon"
    "notional \<longrightarrow> spiratesBySpirit"
    "\<not> knowsBySon \<and> \<not> spiratesBySpirit"
  shows "\<not> love"
  using assms by blast

lemma identifying_the_beloved_with_the_product_of_the_notional_act_would_forbid_divine_self_love_in_that_sense:
  fixes father son :: "'person"
    and lovesBy produces :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "lovesBy father son \<longrightarrow> lovesBy father father"
    "\<forall> p q. lovesBy p q \<longrightarrow> produces p q"
    "\<not> produces father father"
  shows "\<not> lovesBy father father \<and> \<not> lovesBy father son"
  using assms by blast

lemma classifying_every_reference_to_a_creature_as_exclusively_essential_would_exclude_a_personal_love_of_creatures:
  fixes love :: "'kind"
    and reachesCreature essential personal :: "'kind \<Rightarrow> bool"
  assumes "reachesCreature love"
    "\<forall> x. reachesCreature x \<longrightarrow> essential x"
    "\<forall> x. essential x \<longrightarrow> \<not> personal x"
  shows "essential love \<and> \<not> personal love"
  using assms by blast

lemma augustines_two_directions_of_loving_have_one_personal_bond_distinct_from_either_lover:
  fixes father son spirit :: "'person"
    and loveBy :: "'person \<Rightarrow> 'person \<Rightarrow> 'person"
    and bond :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "loveBy father son = spirit"
    "loveBy son father = spirit"
    "\<forall> p x y. loveBy x y = p \<longrightarrow> loveBy y x = p \<longrightarrow> bond p x y"
    "spirit \<noteq> father \<and> spirit \<noteq> son"
  shows "bond spirit father son \<and> (loveBy father son \<noteq> father \<and> loveBy son father \<noteq> son)"
  using the_same_personal_love_can_ground_the_concord_of_father_and_son[where father=father and son=son and spirit=spirit and loveBy=loveBy and isBond=bond, OF assms(1-3)] assms by metis

lemma rejecting_an_exclusively_causal_ablative_does_not_discharge_lombards_open_question_about_the_qualified_claim:
  fixes earlier fuller :: "'kind"
    and intrinsic throughSpirit onlySpirit explains :: "'kind \<Rightarrow> bool"
  assumes "intrinsic earlier"
    "throughSpirit earlier"
    "\<forall> x. onlySpirit x \<longrightarrow> \<not> intrinsic x"
    "\<not> explains earlier"
    "\<forall> x. explains x \<longrightarrow> throughSpirit x"
    "explains fuller"
  shows "(throughSpirit earlier \<and> \<not> onlySpirit earlier) \<and> earlier \<noteq> fuller \<and> throughSpirit fuller"
  using excluding_exclusive_dependence_on_the_spirit_does_not_complete_every_part_of_the_explanation[where present=earlier and fuller=fuller and ownsLove=intrinsic and lovesThroughSpirit=throughSpirit and onlyThroughSpirit=onlySpirit and complete=explains, OF assms] assms(6) by metis

lemma the_retraction_of_an_exclusively_causal_reading_of_wisdom_is_insufficient_to_retract_every_use_of_love:
  fixes essential notional :: "'kind"
    and entailsBorrowing condemned :: "'kind \<Rightarrow> bool"
  assumes "entailsBorrowing essential"
    "\<not> entailsBorrowing notional"
    "\<forall> x. condemned x \<longleftrightarrow> entailsBorrowing x"
  shows "(condemned essential \<and> \<not> condemned notional) \<and> essential \<noteq> notional"
  using assms by metis

lemma a_sign_of_mutual_love_and_an_intrinsic_form_which_causes_the_loving_have_different_directions_of_dependence:
  fixes spirit act :: "'kind"
    and comesFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and signifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "comesFrom spirit act"
    "\<forall> x y. comesFrom x y \<longrightarrow> signifies x y"
    "\<not> comesFrom act spirit"
  shows "signifies spirit act \<and> \<not> (\<forall> x y. signifies x y \<longrightarrow> comesFrom y x)"
  using assms by blast

lemma the_wearers_garment_supplies_a_denomination_without_being_an_intrinsic_form_of_the_wearer:
  fixes cloth :: "'kind"
    and wearer :: "'person"
    and wears denominates intrinsicForm :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "wears cloth wearer"
    "\<forall> x p. wears x p \<longrightarrow> denominates x p"
    "\<not> intrinsicForm cloth wearer"
  shows "denominates cloth wearer \<and> \<not> (\<forall> x p. denominates x p \<longrightarrow> intrinsicForm x p)"
  using assms by blast

lemma flowers_can_denominate_a_flowering_tree_although_they_proceed_from_it_and_do_not_make_it_a_tree:
  fixes tree :: "'person"
    and flower :: "'kind"
    and produces :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and specifiedTerm denominates intrinsic :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "produces tree flower"
    "specifiedTerm flower tree"
    "\<forall> e p. produces p e \<longrightarrow> specifiedTerm e p \<longrightarrow> denominates e p"
    "\<not> intrinsic flower tree"
  shows "(denominates flower tree \<and> produces tree flower) \<and> \<not> (\<forall> x p. denominates x p \<longrightarrow> intrinsic x p)"
  using assms by blast

lemma the_produced_person_can_supply_the_ablative_of_notional_loving_without_giving_the_lovers_their_essential_love:
  fixes source :: "'person"
    and spirit :: "'kind"
    and produces :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and specifiedTerm denominates causesAct :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "produces source spirit"
    "specifiedTerm spirit source"
    "\<forall> e p. produces p e \<longrightarrow> specifiedTerm e p \<longrightarrow> denominates e p"
    "\<not> causesAct spirit source"
  shows "denominates spirit source \<and> \<not> causesAct spirit source \<and> produces source spirit"
  using flowers_can_denominate_a_flowering_tree_although_they_proceed_from_it_and_do_not_make_it_a_tree[where tree=source and flower=spirit and produces=produces and specifiedTerm=specifiedTerm and denominates=denominates and intrinsic=causesAct, OF assms] assms(4) by blast

lemma a_second_notional_use_of_loving_blocks_the_unrestricted_analogy_with_being_wise:
  fixes essential notional :: "'kind"
    and wisdom loving :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. wisdom x \<longleftrightarrow> x = essential"
    "loving notional"
    "notional \<noteq> essential"
  shows "\<not> wisdom notional \<and> \<not> (\<forall> x. loving x \<longrightarrow> wisdom x)"
  using assms by blast

lemma the_terms_flowering_and_producing_differ_in_whether_the_particular_product_enters_the_verb:
  fixes flower produce :: "'kind"
    and specifies admitsTerm marksAction :: "'kind \<Rightarrow> bool"
  assumes "specifies flower \<and> \<not> specifies produce"
    "\<forall> v. admitsTerm v \<longleftrightarrow> specifies v"
    "marksAction flower \<and> marksAction produce"
  shows "(admitsTerm flower \<and> \<not> admitsTerm produce) \<and> \<not> (\<forall> v. marksAction v \<longrightarrow> admitsTerm v)"
  using assms by blast

lemma the_fathers_loving_himself_by_proceeding_love_requires_no_origination_of_the_father:
  fixes father spirit :: "'person"
    and produces refers :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "produces father spirit"
    "refers spirit father"
    "\<not> produces father father"
  shows "(\<exists> p. produces father p \<and> refers p father) \<and> \<not> (\<forall> p x. produces father p \<longrightarrow> refers p x \<longrightarrow> produces father x)"
  using assms by blast

lemma love_of_first_goodness_can_extend_to_creatures_without_making_them_a_source_of_the_proceeding_person:
  fixes spirit creature :: "'person"
    and participates refers originates :: "'person \<Rightarrow> bool"
  assumes "participates creature"
    "\<forall> p. participates p \<longrightarrow> refers p"
    "\<not> originates creature"
    "originates spirit"
  shows "(refers creature \<and> spirit \<noteq> creature) \<and> \<not> (\<forall> p. refers p \<longrightarrow> originates p)"
  using assms by metis

end
