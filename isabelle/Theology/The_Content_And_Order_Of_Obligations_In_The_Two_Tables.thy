theory The_Content_And_Order_Of_Obligations_In_The_Two_Tables
  imports Charity_And_Its_Objects The_Numbering_Of_The_Ten_Words_And_The_Images_Of_The_Sanctuary
begin

lemma the_three_objects_of_fault_expose_an_omission_only_if_every_fault_requires_an_explicit_command_in_the_elementary_list:
  fixes selfFault :: "'f"
    and disordered expresslyExcluded :: "'f \<Rightarrow> bool"
  assumes "disordered selfFault"
    "\<not> expresslyExcluded selfFault"
  shows "\<not> (\<forall> f. disordered f \<longrightarrow> expresslyExcluded f)"
  using assms by blast

lemma immediate_recognition_of_interpersonal_debt_and_the_teaching_needed_for_self_regarding_debt_explain_different_places_in_the_law:
  fixes neighbor inward :: "'a"
    and owed recognizedImmediately inTen instructed :: "'a \<Rightarrow> bool"
  assumes "owed neighbor \<and> owed inward"
    "recognizedImmediately neighbor"
    "instructed inward \<and> \<not> recognizedImmediately inward"
    "\<forall> a. inTen a \<longrightarrow> recognizedImmediately a"
  shows "(owed inward \<and> instructed inward \<and> \<not> inTen inward) \<and> neighbor \<noteq> inward \<and> \<not> (\<forall> a. owed a \<longrightarrow> inTen a)"
  using assms by metis

lemma placing_every_rite_of_worship_in_the_ten_words_requires_a_generalization_from_the_sabbath_to_the_other_solemnities:
  fixes sabbath sacrifice :: "'p"
    and forWorship inTen :: "'p \<Rightarrow> bool"
  assumes "forWorship sabbath \<and> inTen sabbath"
    "forWorship sacrifice"
    "\<forall> p q. forWorship p \<longrightarrow> inTen p \<longrightarrow> forWorship q \<longrightarrow> inTen q"
  shows "inTen sacrifice"
  using assms by blast

lemma the_passover_can_figure_an_event_leading_to_the_rest_which_the_sabbath_figures_as_an_end:
  fixes sabbath passover :: "'r"
    and creation rest deliverance passion :: "'g"
    and remembers prefigures :: "'r \<Rightarrow> 'g \<Rightarrow> bool"
    and leadsTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "remembers sabbath creation \<and> prefigures sabbath rest"
    "remembers passover deliverance \<and> prefigures passover passion"
    "leadsTo passion rest"
    "passion \<noteq> rest"
  shows "(\<exists> g. prefigures passover g \<and> leadsTo g rest \<and> g \<noteq> rest) \<and> (prefigures sabbath rest \<and> remembers sabbath creation \<and> remembers passover deliverance)"
  using assms by blast

lemma common_opposition_to_god_would_require_an_express_separate_prohibition_for_false_teaching_if_it_did_so_for_every_such_offense:
  fixes perjury blasphemy falseTeaching :: "'f"
    and againstGod explicitRule :: "'f \<Rightarrow> bool"
  assumes "againstGod perjury \<and> againstGod blasphemy \<and> againstGod falseTeaching"
    "explicitRule perjury"
    "\<forall> x y. againstGod x \<longrightarrow> explicitRule x \<longrightarrow> againstGod y \<longrightarrow> explicitRule y"
  shows "explicitRule blasphemy \<and> explicitRule falseTeaching"
  using assms by blast

lemma a_command_addressing_the_common_use_of_oaths_can_also_be_read_as_excluding_the_specific_error_about_the_son:
  fixes perjury callsChristCreated :: "'f"
    and commonFault withinCommand :: "'f \<Rightarrow> bool"
  assumes "commonFault perjury \<and> \<not> commonFault callsChristCreated"
    "withinCommand perjury"
    "withinCommand callsChristCreated"
  shows "(withinCommand perjury \<and> withinCommand callsChristCreated) \<and> perjury \<noteq> callsChristCreated \<and> \<not> (\<forall> f. withinCommand f \<longrightarrow> commonFault f)"
  using assms by metis

lemma the_extension_of_charity_to_all_neighbors_yields_an_express_positive_command_to_each_only_if_the_end_exhausts_the_form_of_the_law:
  fixes parent child :: "'p"
    and loved positiveRule :: "'p \<Rightarrow> bool"
  assumes "loved parent \<and> loved child"
    "positiveRule parent"
    "\<forall> x y. loved x \<longrightarrow> positiveRule x \<longrightarrow> loved y \<longrightarrow> positiveRule y"
  shows "positiveRule child"
  using assms by blast

lemma the_origins_of_life_and_upbringing_explain_an_antecedent_filial_debt_which_is_not_required_for_the_universal_prohibition_of_injury:
  fixes parent child :: "'p"
    and givesOrigin nurtures owesReturn mustAvoidInjuring :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "givesOrigin parent child"
    "nurtures parent child"
    "\<forall> x y. givesOrigin x y \<longrightarrow> nurtures x y \<longrightarrow> owesReturn y x"
    "\<not> owesReturn parent child"
    "\<forall> x y. mustAvoidInjuring x y"
  shows "(owesReturn child parent \<and> \<not> owesReturn parent child) \<and> (mustAvoidInjuring parent child \<and> mustAvoidInjuring child parent) \<and> \<not> (\<forall> x y. mustAvoidInjuring x y \<longrightarrow> owesReturn x y)"
  using assms by blast

lemma extending_the_separate_mention_of_desire_from_theft_to_false_witness_requires_equal_treatment_of_every_inward_and_outward_pair:
  fixes theft witness :: "'f"
    and inwardPossible outwardNamed desireNamed :: "'f \<Rightarrow> bool"
  assumes "inwardPossible theft \<and> outwardNamed theft \<and> desireNamed theft"
    "inwardPossible witness \<and> outwardNamed witness"
    "\<forall> a b. inwardPossible a \<longrightarrow> outwardNamed a \<longrightarrow> desireNamed a \<longrightarrow> inwardPossible b \<longrightarrow> outwardNamed b \<longrightarrow> desireNamed b"
  shows "desireNamed witness"
  using assms by blast

lemma a_good_under_the_aspect_of_use_or_pleasure_and_an_evil_desired_for_some_further_end_call_for_different_treatment_of_desire:
  fixes wealth falsehood :: "'o"
    and desiredUnderOwnAspect desiredForAnother desired :: "'o \<Rightarrow> bool"
  assumes "desiredUnderOwnAspect wealth"
    "\<not> desiredUnderOwnAspect falsehood"
    "desiredForAnother falsehood"
    "\<forall> x. desiredForAnother x \<longrightarrow> desired x"
  shows "(desired falsehood \<and> \<not> desiredUnderOwnAspect falsehood) \<and> wealth \<noteq> falsehood \<and> \<not> (\<forall> x. desired x \<longrightarrow> desiredUnderOwnAspect x)"
  using assms by metis

lemma the_two_appetites_can_both_give_occasion_for_fault_while_the_analogy_to_an_express_prohibition_needs_an_additional_premise:
  fixes desire anger :: "'f"
    and disorderedPossible named :: "'f \<Rightarrow> bool"
  assumes "disorderedPossible desire \<and> disorderedPossible anger"
    "named desire"
    "\<forall> x y. disorderedPossible x \<longrightarrow> named x \<longrightarrow> disorderedPossible y \<longrightarrow> named y"
  shows "named anger"
  using assms by blast

lemma the_elementary_treatment_of_desire_can_address_the_root_of_a_derivative_passion_without_listing_that_passion_separately:
  fixes rootPassion derivative :: "'p"
    and proceedsFrom :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and namedElementary :: "'p \<Rightarrow> bool"
  assumes "proceedsFrom derivative rootPassion"
    "namedElementary rootPassion"
    "\<forall> p r. proceedsFrom p r \<longrightarrow> namedElementary r \<longrightarrow> \<not> namedElementary p"
  shows "(\<exists> r. proceedsFrom derivative r \<and> namedElementary r) \<and> \<not> namedElementary derivative \<and> derivative \<noteq> rootPassion"
  using assms by metis

lemma deuteronomy_relates_the_covenant_words_to_the_two_written_tables_and_the_obligation_to_act:
  fixes covenantWord inscribed disclosed commanded mustKeep :: "'w \<Rightarrow> bool"
    and word :: "'w"
  assumes "covenantWord word"
    "\<forall> w. covenantWord w \<longrightarrow> inscribed w \<and> disclosed w"
    "\<forall> w. covenantWord w \<longrightarrow> commanded w"
    "\<forall> w. commanded w \<longrightarrow> mustKeep w"
  shows "\<exists> w. inscribed w \<and> disclosed w \<and> mustKeep w"
  using assms by blast

lemma the_two_relations_constituting_a_community_under_god_explain_why_personal_debts_and_the_prohibition_of_harm_both_belong_to_the_second_table:
  fixes member parent stranger :: "'p"
    and fellow owes returnsBenefit avoidsHarm :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and rightlyOrdered :: "'p \<Rightarrow> bool"
  assumes "rightlyOrdered member"
    "fellow member parent \<and> fellow member stranger"
    "owes member parent \<and> \<not> owes member stranger"
    "\<forall> x y. rightlyOrdered x \<longrightarrow> fellow x y \<longrightarrow> owes x y \<longrightarrow> returnsBenefit x y"
    "\<forall> x y. rightlyOrdered x \<longrightarrow> fellow x y \<longrightarrow> avoidsHarm x y"
  shows "(returnsBenefit member parent \<and> avoidsHarm member parent) \<and> (avoidsHarm member stranger \<and> \<not> owes member stranger) \<and> \<not> (\<forall> y. avoidsHarm member y \<longrightarrow> owes member y)"
  using assms by blast

lemma the_visible_brother_comes_first_in_the_list_only_if_the_order_of_familiarity_determines_the_order_of_the_commandments:
  fixes brother god :: "'p"
    and betterKnown prior :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "betterKnown brother god"
    "\<forall> x y. betterKnown x y \<longrightarrow> prior x y"
    "\<forall> x y. prior x y \<longrightarrow> \<not> prior y x"
  shows "prior brother god \<and> \<not> prior god brother"
  using assms by blast

lemma the_visible_neighbors_sensory_priority_can_coexist_with_the_divine_ground_of_both_acts_of_charity:
  fixes divineLove neighborLove :: "'a"
    and ground :: "'a \<Rightarrow> 'r"
    and kind :: "'a \<Rightarrow> 'k"
    and seenObject :: "'a \<Rightarrow> bool"
  assumes "seenObject neighborLove \<and> \<not> seenObject divineLove"
    "ground neighborLove = ground divineLove"
    "\<forall> a b. ground a = ground b \<longrightarrow> kind a = kind b"
  shows "(kind neighborLove = kind divineLove \<and> neighborLove \<noteq> divineLove) \<and> \<not> (\<forall> a b. kind a = kind b \<longrightarrow> seenObject a \<longrightarrow> seenObject b)"
proof -
  note same = love_of_neighbor_can_have_the_same_formal_ground_as_love_of_god[where reason=ground and kind=kind and neighborLove=neighborLove and divineLove=divineLove, OF assms(2,3)]
  from same assms(1) show ?thesis by metis
qed

lemma the_practical_priority_of_removing_vice_over_planting_virtue_yields_a_negative_command_first_only_by_transfer_to_the_order_of_instructions:
  fixes removeVice cultivateVirtue :: "'a"
    and inPractice inInstruction :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "inPractice removeVice cultivateVirtue"
    "\<forall> x y. inPractice x y \<longrightarrow> inInstruction x y"
    "\<forall> x y. inInstruction x y \<longrightarrow> \<not> inInstruction y x"
  shows "inInstruction removeVice cultivateVirtue \<and> \<not> inInstruction cultivateVirtue removeVice"
  using assms by blast

lemma the_order_of_reform_and_the_order_of_discerning_a_fault_from_a_standard_can_run_in_opposite_directions:
  fixes right crooked :: "'a"
    and firstInReform firstInKnowledge :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "firstInReform crooked right"
    "firstInKnowledge right crooked"
    "\<forall> x y. firstInKnowledge x y \<longrightarrow> \<not> firstInKnowledge y x"
  shows "(firstInReform crooked right \<and> \<not> firstInKnowledge crooked right) \<and> \<not> (\<forall> x y. firstInReform x y \<longrightarrow> firstInKnowledge x y)"
  using assms by blast

lemma the_priority_of_inward_movement_in_execution_would_put_coveting_first_if_pedagogy_followed_the_order_of_performance:
  fixes heart speech deed :: "'a"
    and inExecution inTeaching :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "inExecution heart speech \<and> inExecution heart deed"
    "\<forall> x y. inExecution x y \<longrightarrow> inTeaching x y"
  shows "inTeaching heart speech \<and> inTeaching heart deed"
  using assms by blast

lemma an_inward_fault_can_initiate_an_outward_act_while_its_prohibition_is_recognized_only_after_the_outward_prohibition:
  fixes desire deed :: "'a"
    and causesEarlier recognizedEarlier :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "causesEarlier desire deed"
    "recognizedEarlier deed desire"
    "\<forall> x y. recognizedEarlier x y \<longrightarrow> \<not> recognizedEarlier y x"
  shows "(causesEarlier desire deed \<and> \<not> recognizedEarlier desire deed) \<and> \<not> (\<forall> x y. causesEarlier x y \<longrightarrow> recognizedEarlier x y)"
  using assms by blast

lemma the_appeal_to_romans_applies_a_principle_of_divine_order_to_precepts_taken_to_have_been_given_immediately:
  fixes word :: "'p"
    and immediate fromGod ordered :: "'p \<Rightarrow> bool"
  assumes "immediate word"
    "\<forall> p. immediate p \<longrightarrow> fromGod p"
    "\<forall> p. fromGod p \<longrightarrow> ordered p"
  shows "fromGod word \<and> ordered word"
  using assms by blast

lemma priority_of_the_common_end_and_the_special_debt_to_parents_generate_a_sequence_within_and_across_the_two_tables:
  fixes divine parents other :: "'r"
    and greaterBenefit greaterDebt earlier :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "earlier divine parents"
    "greaterBenefit parents other"
    "\<forall> x y. greaterBenefit x y \<longrightarrow> greaterDebt x y"
    "\<forall> x y. greaterDebt x y \<longrightarrow> earlier x y"
    "\<forall> x y z. earlier x y \<longrightarrow> earlier y z \<longrightarrow> earlier x z"
  shows "earlier parents other \<and> earlier divine other"
proof -
  note near = priority_of_benefaction_explains_the_place_of_parents[where greaterBenefaction=greaterBenefit and greaterDebt=greaterDebt and earlier=earlier and parents=parents and other=other, OF assms(2-4)]
  from near assms(1,5) show ?thesis by blast
qed

end
