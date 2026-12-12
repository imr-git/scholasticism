theory Why_An_Instituted_Sign_Can_Have_Historical_And_Figural_Reasons
  imports Moral_Ritual_Reasons Scriptural_Senses Lombard_Image_Soul_And_Paradise_Arguments The_Multiplicity_And_Offices_Of_Ceremonial_Precepts
begin

lemma the_supersession_of_an_older_form_by_rational_gospel_decrees_refutes_its_having_a_reason_only_if_all_rational_forms_must_last:
  fixes oldRite :: "'p"
    and rational stillBinds :: "'p \<Rightarrow> bool"
  assumes "\<not> stillBinds oldRite"
    "\<forall> p. rational p \<longrightarrow> stillBinds p"
  shows "\<not> rational oldRite"
  using assms by blast

lemma an_indifferent_combination_of_wool_and_linen_can_have_an_extrinsic_reason_when_its_prohibition_signifies_or_excludes_something_else:
  fixes woven love :: "'p"
    and intrinsicallyRational purposeful hasReason :: "'p \<Rightarrow> bool"
  assumes "\<not> intrinsicallyRational woven \<and> purposeful woven"
    "intrinsicallyRational love"
    "\<forall> p. purposeful p \<longrightarrow> hasReason p"
  shows "(hasReason woven \<and> \<not> intrinsicallyRational woven) \<and> love \<noteq> woven \<and> \<not> (\<forall> p. hasReason p \<longrightarrow> intrinsicallyRational p)"
  using assms by metis

lemma the_tree_named_in_the_objection_and_the_tree_subject_to_the_original_prohibition_belong_to_different_roles_in_augustines_genesis_reading:
  fixes life knowledge :: "'t"
    and namedInObjection grantedForBodilyLife originalProhibition :: "'t \<Rightarrow> bool"
  assumes "namedInObjection life"
    "grantedForBodilyLife life \<and> \<not> originalProhibition life"
    "originalProhibition knowledge"
  shows "(namedInObjection life \<and> grantedForBodilyLife life \<and> originalProhibition knowledge) \<and> life \<noteq> knowledge \<and> \<not> (\<forall> t. namedInObjection t \<longrightarrow> originalProhibition t)"
  using assms by metis

lemma lombards_distinction_of_three_grounds_of_harm_leaves_a_figural_reason_for_the_prohibition_of_the_tree_of_knowledge_without_treating_its_fruit_as_poison:
  fixes herb money fruit :: "'t"
    and harmsTaker harmsOwner prohibitedTaken guilty signifies furtherReason :: "'t \<Rightarrow> bool"
  assumes "harmsTaker herb"
    "\<not> harmsTaker money \<and> harmsOwner money"
    "\<not> harmsTaker fruit \<and> \<not> harmsOwner fruit"
    "prohibitedTaken fruit"
    "\<forall> t. prohibitedTaken t \<longrightarrow> guilty t"
    "signifies fruit"
    "\<forall> t. signifies t \<longrightarrow> furtherReason t"
  shows "(guilty fruit \<and> furtherReason fruit \<and> \<not> harmsTaker fruit) \<and> \<not> (\<forall> t. guilty t \<longrightarrow> harmsTaker t \<or> harmsOwner t)"
proof -
  note distinctions = the_poison_the_neighbors_money_and_the_forbidden_fruit_distinguish_three_grounds_of_harm[where herb=herb and money=money and fruit=fruit and harmsTaker=harmsTaker and harmsOwner=harmsOwner and prohibitedTaken=prohibitedTaken and guilty=guilty, OF assms(1-5)]
  from distinctions assms(3,6,7) show ?thesis by blast
qed

lemma the_rational_character_of_a_human_act_collapses_ceremonial_into_moral_law_only_if_rational_has_one_relevant_sense:
  fixes rite :: "'p"
    and hasReason moralInBroadSense moralInClassification :: "'p \<Rightarrow> bool"
  assumes "hasReason rite"
    "\<forall> p. hasReason p \<longrightarrow> moralInBroadSense p"
    "\<forall> p. moralInBroadSense p \<longrightarrow> moralInClassification p"
  shows "moralInClassification rite"
  using assms by blast

lemma the_prohibition_of_theft_and_an_instituted_rite_can_both_be_rational_under_different_grounds:
  fixes theft rite :: "'p"
    and intrinsic relative reasonable :: "'p \<Rightarrow> bool"
  assumes "intrinsic theft"
    "relative rite \<and> \<not> intrinsic rite"
    "\<forall> p. intrinsic p \<longrightarrow> reasonable p"
    "\<forall> p. relative p \<longrightarrow> reasonable p"
  shows "(reasonable theft \<and> reasonable rite) \<and> \<not> (\<forall> p. reasonable p \<longrightarrow> intrinsic p)"
  using assms by blast

lemma the_brightness_of_the_divine_command_in_the_psalm_is_applied_to_a_ceremonial_rule_through_its_ascription_to_god:
  fixes rite :: "'p"
    and fromGod illumines rational :: "'p \<Rightarrow> bool"
  assumes "fromGod rite"
    "\<forall> p. fromGod p \<longrightarrow> illumines p"
    "\<forall> p. illumines p \<longrightarrow> rational p"
  shows "illumines rite \<and> rational rite"
  using assms by blast

lemma the_covenant_sign_and_the_memorial_of_passover_exclude_literal_reasons_only_if_every_sign_functions_exclusively_as_a_future_figure:
  fixes circumcision passover :: "'r"
    and sign hasLiteralReason :: "'r \<Rightarrow> bool"
  assumes "sign circumcision"
    "sign passover"
    "\<forall> r. sign r \<longrightarrow> \<not> hasLiteralReason r"
  shows "\<not> hasLiteralReason circumcision \<and> \<not> hasLiteralReason passover"
  using assms by blast

lemma the_literal_meaning_of_an_intended_metaphor_explains_why_a_ritual_commemoration_of_the_exodus_can_be_a_sign_with_a_literal_reason:
  fixes passover circumcision :: "'r"
    and liberation covenant unrelated :: "'t"
    and intended :: "'r \<Rightarrow> 't"
    and literal :: "'r \<Rightarrow> 't \<Rightarrow> bool"
  assumes "intended passover = liberation"
    "\<forall> r t. literal r t \<longleftrightarrow> intended r = t"
    "liberation \<noteq> unrelated"
    "intended circumcision = covenant"
  shows "(literal passover liberation \<and> \<not> literal passover unrelated) \<and> literal circumcision covenant"
proof -
  note analogy = the_arm_signifies_operative_power_in_the_literal_sense[where arm=passover and power_to_act=liberation and limb=unrelated and intended=intended and literal_reading=literal, OF assms(1) assms(2)[rule_format] assms(3)]
  from analogy assms(2,4) show ?thesis by blast
qed

lemma the_proportion_of_effect_to_cause_excludes_a_literal_reason_only_if_figurative_effects_have_exclusively_figurative_causes:
  fixes rite :: "'r"
    and figurativeEffect onlyFiguralCause literalCause :: "'r \<Rightarrow> bool"
  assumes "figurativeEffect rite"
    "\<forall> r. figurativeEffect r \<longrightarrow> onlyFiguralCause r"
    "\<forall> r. onlyFiguralCause r \<longrightarrow> \<not> literalCause r"
  shows "\<not> literalCause rite"
  using assms by blast

lemma the_present_purpose_of_worship_supplies_the_second_reason_missing_from_the_argument_from_figurative_effects:
  fixes rite :: "'r"
    and serves signifies literal figurative :: "'r \<Rightarrow> bool"
  assumes "serves rite \<and> signifies rite"
    "\<forall> r. serves r \<longrightarrow> literal r"
    "\<forall> r. signifies r \<longrightarrow> figurative r"
  shows "(literal rite \<and> figurative rite) \<and> \<not> (\<forall> r. figurative r \<longrightarrow> \<not> literal r)"
proof -
  note both = a_rite_can_admit_literal_and_figurative_reasons[where servesWorship=serves and signifiesChrist=signifies and literalReason=literal and figurativeReason=figurative and rite=rite, OF assms]
  from both show ?thesis by blast
qed

lemma the_apparent_indifference_of_a_numerical_detail_would_refute_a_literal_reason_for_the_whole_rite_only_if_the_wholes_reason_fixed_every_detail:
  fixes rite :: "'r"
    and number :: "'d"
    and belongsTo :: "'d \<Rightarrow> 'r \<Rightarrow> bool"
    and hasLiteralReason :: "'r \<Rightarrow> bool"
    and fixedByReason :: "'d \<Rightarrow> bool"
  assumes "belongsTo number rite"
    "\<not> fixedByReason number"
    "\<forall> d r. belongsTo d r \<longrightarrow> hasLiteralReason r \<longrightarrow> fixedByReason d"
  shows "\<not> hasLiteralReason rite"
  using assms by blast

lemma a_general_literal_reason_for_institution_can_leave_a_particular_number_to_determination_and_figural_explanation:
  fixes rite :: "'r"
    and number :: "'d"
    and belongsTo :: "'d \<Rightarrow> 'r \<Rightarrow> bool"
    and literalPurpose :: "'r \<Rightarrow> bool"
    and fixedByPurpose figural :: "'d \<Rightarrow> bool"
  assumes "literalPurpose rite"
    "belongsTo number rite \<and> \<not> fixedByPurpose number"
    "figural number"
  shows "(literalPurpose rite \<and> figural number) \<and> \<not> (\<forall> d r. belongsTo d r \<longrightarrow> literalPurpose r \<longrightarrow> fixedByPurpose d)"
  using assms by blast

lemma pauls_typological_reading_of_events_presupposes_an_event_that_can_also_be_told_historically:
  fixes exodus :: "'e"
    and tookPlace figurative supportsHistory :: "'e \<Rightarrow> bool"
  assumes "tookPlace exodus"
    "figurative exodus"
    "\<forall> e. tookPlace e \<longrightarrow> supportsHistory e"
  shows "(figurative exodus \<and> supportsHistory exodus) \<and> \<not> (\<forall> e. figurative e \<longrightarrow> \<not> supportsHistory e)"
  using assms by blast

lemma the_call_from_egypt_in_jeromes_hosea_commentary_illustrates_one_history_that_can_have_a_later_christological_reading:
  fixes israel christ :: "'e"
    and calledFromEgypt :: "'e \<Rightarrow> bool"
    and figures :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and rebellionAttributed :: "'e \<Rightarrow> bool"
  assumes "calledFromEgypt israel"
    "calledFromEgypt christ"
    "figures israel christ"
    "rebellionAttributed israel \<and> \<not> rebellionAttributed christ"
  shows "(calledFromEgypt israel \<and> calledFromEgypt christ \<and> figures israel christ) \<and> israel \<noteq> christ \<and> \<not> (\<forall> x y. figures x y \<longrightarrow> rebellionAttributed x \<longrightarrow> rebellionAttributed y)"
  using assms by metis

end
