theory What_A_Principle_Causes_And_What_Its_Defect_Explains
  imports Aquinas_DefectsOfIntegrityAndDefectsInVoluntaryAction Lombard_Object_Motive_And_Voluntariness_Arguments The_Four_Causes_And_The_Middle_Fault_In_Gregory
begin

lemma the_tree_in_the_gospel_can_be_the_proximate_source_of_the_fruit_while_its_nature_is_common_to_opposed_acts_of_will:
  fixes early late :: "'t"
    and persecuting preaching :: "'a"
    and natureAt :: "'t \<Rightarrow> 'n"
    and goodWill :: "'t \<Rightarrow> bool"
    and issued :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and goodFruit :: "'a \<Rightarrow> bool"
    and supports :: "'n \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "natureAt early = natureAt late"
    "\<not> goodWill early \<and> goodWill late"
    "issued persecuting early \<and> issued preaching late"
    "\<forall> w t. issued w t \<longrightarrow> goodWill t \<longrightarrow> goodFruit w"
    "\<forall> w t. issued w t \<longrightarrow> \<not> goodWill t \<longrightarrow> \<not> goodFruit w"
    "\<forall> a t. issued a t \<longrightarrow> supports (natureAt t) a"
  shows "(supports (natureAt early) persecuting \<and> supports (natureAt early) preaching) \<and> (\<not> goodFruit persecuting \<and> goodFruit preaching) \<and> \<not> (\<exists> classify. \<forall> t. goodWill t \<longleftrightarrow> classify (natureAt t))"
proof -
 note h = the_gospel_tree_can_change_with_the_will_while_the_nature_bearing_both_acts_remains_the_same[where earlier=early and later=late and persecuting=persecuting and preaching=preaching and natureAt=natureAt and goodWill=goodWill and issuedFrom=issued and goodFruit=goodFruit, OF assms(1-5)]
 from h assms(1,3,6) show ?thesis by metis
qed

lemma the_spiced_meal_can_explain_thirst_in_both_cases_without_making_the_whole_accidental_sequence_necessary:
  fixes meeting apart :: "'c"
    and eats thirsts goes coincides outcome :: "'c \<Rightarrow> bool"
  assumes "eats meeting \<and> eats apart"
    "\<forall> c. eats c \<longrightarrow> thirsts c"
    "\<forall> c. thirsts c \<longrightarrow> goes c"
    "coincides meeting \<and> \<not> coincides apart"
    "\<forall> c. goes c \<longrightarrow> (outcome c \<longleftrightarrow> coincides c)"
  shows "(thirsts meeting \<and> thirsts apart \<and> goes meeting \<and> goes apart) \<and> (outcome meeting \<and> \<not> outcome apart) \<and> \<not> (\<forall> c. eats c \<longrightarrow> outcome c)"
  using assms by blast

lemma excluding_the_soil_as_the_source_of_trouble_is_compatible_with_either_answer_about_a_cause_for_every_earthly_event:
  fixes trouble other :: "'e"
    and soil occasion :: "'c"
    and occurs :: "'e \<Rightarrow> bool"
    and limited universal :: "'e \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "occurs trouble \<and> occurs other"
    "\<not> limited trouble soil \<and> \<not> universal trouble soil"
    "limited trouble occasion \<and> (\<forall> c. \<not> limited other c)"
    "\<forall> e. occurs e \<longrightarrow> universal e occasion"
  shows "(\<not> limited trouble soil \<and> \<not> universal trouble soil) \<and> \<not> (\<forall> e. occurs e \<longrightarrow> (\<exists> c. limited e c)) \<and> (\<forall> e. occurs e \<longrightarrow> (\<exists> c. universal e c)) \<and> trouble \<noteq> other"
  using assms by blast

lemma a_further_explanation_of_the_will_either_contains_a_volition_or_fails_to_supply_the_prior_sin_demanded_by_the_regress:
  fixes first alternative :: "'c"
    and willing fault explains :: "'c \<Rightarrow> bool"
  assumes "willing first \<and> fault first"
    "explains alternative"
    "\<not> willing alternative"
    "\<forall> c. fault c \<longrightarrow> willing c"
  shows "(explains alternative \<and> \<not> fault alternative) \<and> first \<noteq> alternative \<and> \<not> (\<forall> c. explains c \<longrightarrow> fault c) \<and> (\<forall> c. explains c \<longrightarrow> fault c \<longrightarrow> willing c)"
  using assms by blast

lemma the_same_creaturely_nature_can_be_created_good_and_subject_to_a_later_deviation_under_a_free_choice:
  fixes origin departure :: "'t"
    and natureAt :: "'t \<Rightarrow> 'n"
    and createdGood :: "'n \<Rightarrow> bool"
    and deviates remainsProper :: "'t \<Rightarrow> bool"
  assumes "natureAt origin = natureAt departure"
    "createdGood (natureAt origin) \<and> remainsProper origin"
    "deviates departure"
    "\<forall> t. deviates t \<longrightarrow> \<not> remainsProper t"
  shows "(createdGood (natureAt departure) \<and> deviates departure) \<and> origin \<noteq> departure \<and> \<not> (\<exists> essential. \<forall> t. deviates t \<longleftrightarrow> essential (natureAt t))"
using assms by metis

lemma the_reference_to_balaams_counsel_in_numbers_adds_an_earlier_agent_to_the_inducement_without_replacing_israels_own_breach:
  fixes adviser intermediary people :: "'p"
    and advises induces :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and transgresses :: "'p \<Rightarrow> bool"
    and advice externalBreach :: "bool"
  assumes "advises adviser intermediary"
    "induces intermediary people \<and> transgresses people"
    "(\<forall> a b. advises a b \<longrightarrow> advice) \<and> (\<forall> a b. induces a b \<longrightarrow> transgresses b \<longrightarrow> externalBreach)"
    "intermediary \<noteq> people"
  shows "(advice \<and> externalBreach) \<and> (\<exists> a b. advises a b \<and> induces b people) \<and> (\<exists> a. a \<noteq> people \<and> induces a people \<and> transgresses people)"
  using assms by blast

lemma culpable_incitement_and_a_voluntary_refusal_can_coexist_even_if_another_hearer_assents_to_the_same_proposal:
  fixes tempter resistant yielding :: "'p"
    and incites suggested consents guiltyOfAssent guiltyOfIncitement :: "'p \<Rightarrow> bool"
  assumes "incites tempter \<and> suggested resistant"
    "\<forall> p. incites p \<longrightarrow> guiltyOfIncitement p"
    "\<not> consents resistant"
    "\<forall> p. guiltyOfAssent p \<longrightarrow> consents p"
    "suggested yielding \<and> consents yielding"
    "\<forall> p. suggested p \<longrightarrow> consents p \<longrightarrow> guiltyOfAssent p"
  shows "guiltyOfIncitement tempter \<and> (suggested resistant \<and> \<not> guiltyOfAssent resistant) \<and> (suggested yielding \<and> guiltyOfAssent yielding) \<and> resistant \<noteq> yielding"
proof -
 note h = incitement_as_the_tempters_fault_does_not_transfer_that_fault_to_a_hearer_who_resists[where tempter=tempter and hearer=resistant and incites=incites and suggested=suggested and consents=consents and guiltyOfAssent=guiltyOfAssent and guiltyOfIncitement=guiltyOfIncitement, OF assms(1-4)]
 from h assms(1,3,5,6) show ?thesis by blast
qed

lemma gregorys_sequence_supplies_two_forward_relations_and_a_penal_middle_term_without_a_return_cause_from_the_last_to_the_middle:
  fixes desire theft oath :: "'f"
    and time :: "'f \<Rightarrow> nat"
    and leads penaltyOf refersBack :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "leads desire theft \<and> leads theft oath"
    "\<forall> x y. leads x y \<longrightarrow> time x < time y"
    "\<forall> x y. leads x y \<longrightarrow> penaltyOf y x"
    "refersBack oath theft"
  shows "(leads desire theft \<and> penaltyOf theft desire \<and> leads theft oath) \<and> (refersBack oath theft \<and> \<not> leads oath theft) \<and> time desire < time oath"
proof -
 note h = the_middle_fault_in_gregorys_example_answers_different_questions_about_its_antecedent_and_its_concealment[where desire=desire and theft=theft and perjury=oath and time=time and leads=leads and penaltyOf=penaltyOf and conceals=refersBack, OF assms(1-4)]
 from h assms(1,2) show ?thesis using less_trans by blast
qed

lemma a_movement_before_the_first_fault_and_a_later_consequence_are_distinct_from_the_fault_in_both_readings_of_the_leonine_pronoun:
  fixes inclination first consequent :: "'e"
    and time :: "'e \<Rightarrow> nat"
    and fault :: "'e \<Rightarrow> bool"
  assumes "time inclination < time first"
    "time first < time consequent"
    "fault first"
    "\<forall> e. fault e \<longrightarrow> \<not> (time e < time first)"
  shows "(\<not> fault inclination \<and> fault first) \<and> inclination \<noteq> first \<and> first \<noteq> consequent \<and> inclination \<noteq> consequent"
using assms by (metis less_irrefl less_trans)

lemma the_grant_of_time_for_repentance_can_precede_further_fault_without_making_the_grantor_the_agent_of_the_later_fault:
  fixes giver recipient :: "'p"
    and interval abuse :: "'e"
    and gives performs :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and uses :: "'p \<Rightarrow> 'e \<Rightarrow> 'e \<Rightarrow> bool"
    and aimOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and amendment :: "'e"
  assumes "gives giver interval"
    "uses recipient interval abuse"
    "\<forall> p t x. uses p t x \<longrightarrow> performs p x"
    "\<not> performs giver abuse"
    "aimOf interval amendment"
    "\<not> aimOf interval abuse"
  shows "(aimOf interval amendment \<and> amendment \<noteq> abuse) \<and> (performs recipient abuse \<and> \<not> performs giver abuse \<and> giver \<noteq> recipient) \<and> \<not> (\<forall> p q t x. gives p t \<longrightarrow> uses q t x \<longrightarrow> performs p x)"
proof -
 note h = time_granted_for_repentance_can_be_used_to_accumulate_faults_without_making_the_giver_the_agent_of_their_misuse[where giver=giver and recipient=recipient and interval=interval and abuse=abuse and gives=gives and performs=performs and uses=uses, OF assms(1-4)]
 from h assms(4-6) show ?thesis by blast
qed

lemma the_perfection_of_a_ripe_seed_is_relative_to_producing_a_similar_plant_and_does_not_give_a_test_for_the_rectitude_of_a_choice:
  fixes seed deed :: "'e"
    and naturallyComplete effective morallyRight morallyDefective :: "'e \<Rightarrow> bool"
  assumes "naturallyComplete seed"
    "\<forall> e. naturallyComplete e \<longrightarrow> effective e"
    "naturallyComplete deed \<and> morallyDefective deed"
    "\<forall> e. morallyDefective e \<longrightarrow> \<not> morallyRight e"
  shows "effective seed \<and> (effective deed \<and> \<not> morallyRight deed) \<and> \<not> (\<forall> e. effective e \<longrightarrow> morallyRight e)"
  using assms by blast

end
