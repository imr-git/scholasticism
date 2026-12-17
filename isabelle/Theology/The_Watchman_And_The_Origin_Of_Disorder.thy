theory The_Watchman_And_The_Origin_Of_Disorder
  imports Aquinas_ProvidenceAndTheDifferentRespectsInACalamity Moral_Divine_Causality The_Three_Grounds_For_Comparing_Malice_And_Passion
begin

lemma the_roman_handing_over_would_imply_authorship_of_fault_if_it_meant_producing_the_disordered_disposition:
  fixes person :: "'p"
    and handed actsWrong producesDisposition causesFault :: "'p \<Rightarrow> bool"
  assumes "handed person \<and> actsWrong person"
    "\<forall> p. handed p \<longrightarrow> producesDisposition p"
    "\<forall> p. producesDisposition p \<longrightarrow> actsWrong p \<longrightarrow> causesFault p"
  shows "causesFault person"
  using assms by blast

lemma a_person_can_follow_an_already_disordered_judgment_when_left_to_it_without_the_judgment_being_first_produced_by_the_handing_over:
  fixes person :: "'p"
    and earlier later :: "'t"
    and hasDisorder handed :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and firstAcquired :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and precedes :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "hasDisorder person earlier \<and> precedes earlier later"
    "handed person later"
    "\<forall> p t. firstAcquired p t \<longrightarrow> \<not> (\<exists> s. precedes s t \<and> hasDisorder p s)"
  shows "(handed person later \<and> \<not> firstAcquired person later) \<and> \<not> (\<forall> p t. handed p t \<longrightarrow> firstAcquired p t)"
  using assms by blast

lemma the_wisdom_text_about_a_snare_would_ascribe_provocation_to_the_creator_if_a_result_of_misuse_were_the_purpose_of_creation:
  fixes thing :: "'c"
    and created becomesSnare madeToProvoke provocation :: "'c \<Rightarrow> bool"
  assumes "created thing \<and> becomesSnare thing"
    "\<forall> x. created x \<longrightarrow> becomesSnare x \<longrightarrow> madeToProvoke x"
    "\<forall> x. madeToProvoke x \<longrightarrow> provocation x"
  shows "provocation thing"
  using assms by blast

lemma the_use_of_a_creature_as_a_snare_can_be_a_consequence_of_foolish_use_without_describing_its_creators_purpose:
  fixes thing :: "'c"
    and due misuse :: "'e"
    and intended usedFor :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and trapped :: "'c \<Rightarrow> bool"
  assumes "intended thing due"
    "usedFor thing misuse"
    "due \<noteq> misuse"
    "\<forall> x e. intended x e \<longrightarrow> e = due"
    "\<forall> x. usedFor x misuse \<longrightarrow> trapped x"
  shows "(trapped thing \<and> intended thing due \<and> \<not> intended thing misuse) \<and> \<not> (\<forall> x. trapped x \<longrightarrow> intended x misuse)"
  using assms by metis

lemma the_unrestricted_transfer_of_secondary_effects_would_carry_even_the_defective_effect_of_free_choice_to_its_first_cause:
  fixes god :: "'k"
    and evil good :: "'k \<Rightarrow> bool"
    and originates produces :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "\<forall> e. evil e \<longrightarrow> (\<exists> g. good g \<and> produces g e)"
    "\<forall> g. good g \<longrightarrow> originates god g"
    "\<forall> x y z. originates x y \<longrightarrow> produces y z \<longrightarrow> produces x z"
  shows "\<forall> e. evil e \<longrightarrow> produces god e"
proof -
 note r = unrestricted_transfer_from_every_secondary_effect_to_the_first_cause_would_include_its_defective_character[where god=god and evil=evil and good=good and originates=originates and produces=produces, OF assms]
 from r show ?thesis by blast
qed

lemma a_servants_deed_contrary_to_the_masters_order_can_exercise_a_dependent_power_without_being_done_under_that_order:
  fixes order breach :: "'a"
    and powerReceived conforms attributed :: "'a \<Rightarrow> bool"
  assumes "(powerReceived order \<and> conforms order) \<and> (powerReceived breach \<and> \<not> conforms breach)"
    "\<forall> a. attributed a \<longleftrightarrow> powerReceived a \<and> conforms a"
  shows "(attributed order \<and> \<not> attributed breach) \<and> \<not> (\<forall> a. powerReceived a \<longrightarrow> attributed a)"
  using assms by blast

lemma amos_and_isaiah_support_the_attribution_of_a_calamity_called_evil_before_any_transfer_of_that_attribution_to_fault:
  fixes calamity fault :: "'k"
    and publicCalamity calledEvil attributed :: "'k \<Rightarrow> bool"
  assumes "publicCalamity calamity \<and> attributed calamity"
    "\<forall> e. publicCalamity e \<longrightarrow> calledEvil e"
    "calledEvil fault"
    "(\<exists> e. calledEvil e \<and> attributed e) \<longrightarrow> (\<forall> e. calledEvil e \<longrightarrow> attributed e)"
  shows "attributed fault"
proof -
 note p = the_prophetic_use_of_evil_for_a_calamity_can_support_divine_authorship_of_something_so_named[where disaster=calamity and publicCalamity=publicCalamity and calledEvil=calledEvil and attributed=attributed, OF assms(1,2)]
 from p assms(3,4) show ?thesis by blast
qed

lemma a_just_penalty_can_deprive_a_person_of_a_good_while_the_fault_it_judges_violates_the_order_of_divine_goodness:
  fixes penalty fault :: "'k"
    and justResponseTo :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and ordained disordered removesPrivateGood :: "'k \<Rightarrow> bool"
  assumes "justResponseTo penalty fault"
    "\<forall> p f. justResponseTo p f \<longrightarrow> ordained p"
    "disordered fault"
    "\<forall> f. disordered f \<longrightarrow> \<not> ordained f"
    "removesPrivateGood penalty"
  shows "(removesPrivateGood penalty \<and> ordained penalty \<and> \<not> ordained fault) \<and> penalty \<noteq> fault"
proof -
 note r = the_good_of_just_order_can_explain_the_penalty_without_entering_the_origin_of_the_fault_it_punishes[where penalty=penalty and fault=fault and justResponseTo=justResponseTo and ordained=ordained and disorderedAct=disordered, OF assms(1-4)]
 from r assms(5) show ?thesis by blast
qed

lemma wisdoms_denial_that_god_hates_what_he_makes_combines_with_its_condemnation_of_impiety_to_exclude_making_impiety:
  fixes impiety :: "'k"
    and made hated :: "'k \<Rightarrow> bool"
  assumes "\<forall> x. made x \<longrightarrow> \<not> hated x"
    "hated impiety"
  shows "\<not> made impiety \<and> \<not> (\<forall> x. hated x \<longrightarrow> made x)"
  using assms by blast

lemma the_order_to_the_last_end_and_the_condition_of_an_owed_intervention_exclude_two_distinct_accounts_of_divine_authorship:
  fixes act :: "'a"
    and direct aversion divineMotion aidDue imputableOmission justWithholding :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. direct a \<longrightarrow> divineMotion a \<and> aversion a"
    "\<forall> a. divineMotion a \<longrightarrow> \<not> aversion a"
    "justWithholding act"
    "\<forall> a. justWithholding a \<longrightarrow> \<not> aidDue a"
    "\<forall> a. imputableOmission a \<longrightarrow> aidDue a"
  shows "\<not> direct act \<and> \<not> imputableOmission act"
proof -
 note n = an_omission_is_imputable_only_if_aid_was_due[where aidDue=aidDue and imputableOmission=imputableOmission and justWithholding=justWithholding and caseAtHand=act, OF assms(3-5)]
 from n assms(1,2) show ?thesis by blast
qed

end
