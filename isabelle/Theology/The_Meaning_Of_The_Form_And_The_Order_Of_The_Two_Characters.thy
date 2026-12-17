theory The_Meaning_Of_The_Form_And_The_Order_Of_The_Two_Characters
  imports The_Promised_Spirit_And_The_Consecration_Of_Chrism
begin

lemma silence_about_the_words_would_exclude_their_use_only_given_a_written_record_of_every_received_form:
  fixes words :: "'f"
    and fit used recorded :: "'f \<Rightarrow> bool"
  assumes "\<not> recorded words"
    "\<forall> w. fit w \<longrightarrow> used w"
    "\<forall> w. used w \<longrightarrow> recorded w"
  shows "\<not> fit words"
  using assms by blast

lemma pauls_deferral_to_a_personal_visit_leaves_room_for_an_unwritten_apostolic_prescription:
  fixes formula solemnity :: "'f"
    and essential traditional written :: "'f \<Rightarrow> bool"
  assumes "essential formula \<and> traditional formula"
    "\<not> written formula"
    "\<not> essential solemnity"
  shows "(traditional formula \<and> formula \<noteq> solemnity) \<and> \<not> (\<forall> r. essential r \<longrightarrow> written r)"
  by (rule oral_apostolic_transmission_and_later_solemnities_answer_distinct_parts_of_the_scriptural_objection[where essentialRite=formula and solemnity=solemnity and traditional=traditional and expresslyWritten=written and essential=essential, OF assms(1-3)])

lemma requiring_the_form_to_have_unique_wording_makes_the_two_reported_formulas_incompatible_as_admissible_forms:
  fixes salvation sanctification :: "'f"
    and admitted :: "'f \<Rightarrow> bool"
  assumes "salvation \<noteq> sanctification"
    "\<forall> x y. admitted x \<longrightarrow> admitted y \<longrightarrow> x = y"
  shows "\<not> (admitted salvation \<and> admitted sanctification)"
  using assms by blast

lemma holiness_named_as_the_cause_and_salvation_named_as_its_effect_can_express_the_same_sacramental_sense:
  fixes salvation sanctification :: "'w"
    and intended :: "'s"
    and means :: "'w \<Rightarrow> 's"
    and fits :: "'w \<Rightarrow> bool"
  assumes "salvation \<noteq> sanctification"
    "means salvation = intended"
    "means sanctification = intended"
    "\<forall> w. fits w \<longleftrightarrow> means w = intended"
  shows "(fits salvation \<and> fits sanctification) \<and> \<not> (\<exists> only. \<forall> w. fits w \<longrightarrow> w = only)"
  by (rule the_rubric_identifies_the_spoken_form_without_deciding_between_two_wordings_of_the_same_signification[where salvation=salvation and sanctification=sanctification and substantiallyFits=fits and formSense=intended and means=means, OF assms(1-4)])

lemma the_analogy_to_baptism_excludes_an_explicit_sign_only_if_perfecting_requires_identical_verbal_content:
  fixes washing sealing :: "'f"
    and namesCross appropriate :: "'f \<Rightarrow> bool"
  assumes "\<not> namesCross washing"
    "namesCross sealing"
    "\<forall> f. appropriate f \<longrightarrow> namesCross f \<longrightarrow> namesCross washing"
  shows "\<not> appropriate sealing"
  using assms by blast

lemma a_first_person_verb_can_indicate_the_minister_despite_omission_of_the_separate_pronoun:
  fixes formula :: "'f"
    and firstPerson identifies saysEgo :: "'f \<Rightarrow> bool"
  assumes "firstPerson formula"
    "\<forall> f. firstPerson f \<longrightarrow> identifies f"
    "\<not> saysEgo formula"
  shows "identifies formula \<and> \<not> (\<forall> f. identifies f \<longrightarrow> saysEgo f)"
  using assms by blast

lemma the_churchs_common_use_warrants_the_historical_form_under_the_authority_invoked_in_the_counterargument:
  fixes words :: "'f"
    and customary warranted :: "'f \<Rightarrow> bool"
  assumes "customary words"
    "\<forall> f. customary f \<longrightarrow> warranted f"
  shows "\<exists> f. customary f \<and> warranted f"
  using assms by blast

lemma a_universal_vocation_cannot_itself_distinguish_one_group_of_the_faithful_from_another:
  fixes newlyBaptized mature :: "'p"
    and faithful commonDuty marked :: "'p \<Rightarrow> bool"
  assumes "faithful newlyBaptized \<and> faithful mature"
    "\<forall> p. faithful p \<longrightarrow> commonDuty p"
    "\<forall> p. marked p \<longleftrightarrow> commonDuty p"
  shows "marked newlyBaptized \<and> marked mature"
  using assms by blast

lemma the_public_profession_asked_of_a_mature_believer_can_distinguish_two_believers_sharing_the_same_inward_duty:
  fixes mature infant :: "'p"
    and faithful inwardDuty publicOffice :: "'p \<Rightarrow> bool"
  assumes "faithful mature \<and> faithful infant"
    "\<forall> p. faithful p \<longrightarrow> inwardDuty p"
    "publicOffice mature \<and> \<not> publicOffice infant"
  shows "(inwardDuty mature \<and> inwardDuty infant) \<and> \<not> (\<forall> p. inwardDuty p \<longrightarrow> publicOffice p)"
  using assms by blast

lemma assigning_all_active_and_passive_power_exhaustively_to_orders_and_baptism_leaves_no_distinct_confirmation_power:
  fixes capacityHere :: "'p"
    and activePower passivePower ofOrders ofBaptism :: "'p \<Rightarrow> bool"
  assumes "activePower capacityHere \<or> passivePower capacityHere"
    "\<forall> p. activePower p \<longrightarrow> ofOrders p"
    "\<forall> p. passivePower p \<longrightarrow> ofBaptism p"
  shows "ofOrders capacityHere \<or> ofBaptism capacityHere"
  using assms by blast

lemma profession_by_receiving_and_profession_by_public_words_can_share_an_object_while_their_offices_differ:
  fixes receive speak :: "'a"
    and testifies publicSpeech :: "'a \<Rightarrow> bool"
  assumes "testifies receive \<and> \<not> publicSpeech receive"
    "testifies speak \<and> publicSpeech speak"
  shows "(testifies receive \<and> testifies speak) \<and> receive \<noteq> speak"
  using assms by metis

lemma the_case_of_circumcision_generalizes_against_confirmation_only_with_a_rule_excluding_both_marks_together:
  fixes circumcision confirmation :: "'r"
    and visible spiritual :: "'r \<Rightarrow> bool"
  assumes "visible circumcision \<and> \<not> spiritual circumcision"
    "visible confirmation"
    "\<forall> r. visible r \<longrightarrow> \<not> spiritual r"
  shows "(visible circumcision \<and> \<not> spiritual circumcision) \<and> \<not> spiritual confirmation"
  using assms by blast

lemma the_two_visible_marks_differ_in_their_attributed_inward_effect_under_the_distinction_of_laws:
  fixes circumcision confirmation :: "'r"
    and visible oldLaw newLaw spiritualCharacter :: "'r \<Rightarrow> bool"
  assumes "visible circumcision \<and> oldLaw circumcision"
    "visible confirmation \<and> newLaw confirmation"
    "\<forall> r. oldLaw r \<longrightarrow> \<not> spiritualCharacter r"
    "\<forall> r. newLaw r \<longrightarrow> visible r \<longrightarrow> spiritualCharacter r"
  shows "(visible circumcision \<and> \<not> spiritualCharacter circumcision) \<and> (visible confirmation \<and> spiritualCharacter confirmation)"
  using assms by blast

lemma the_once_conferred_consecration_supplies_the_nonrepetition_premise_for_the_argument_to_character:
  fixes baptism ordination confirmation :: "'r"
    and once repeatable character :: "'r \<Rightarrow> bool"
  assumes "once baptism"
    "once ordination"
    "once confirmation"
    "\<forall> r. once r \<longrightarrow> \<not> repeatable r"
    "\<forall> r. \<not> repeatable r \<longrightarrow> character r"
  shows "\<not> repeatable confirmation \<and> character confirmation"
proof -
  have noRepeat: "\<not> repeatable baptism \<and> \<not> repeatable ordination \<and> \<not> repeatable confirmation" by (rule the_nonrepetition_rule_extends_to_confirmation_under_the_same_consecratory_ground[where baptism=baptism and ordination=ordination and confirmation=confirmation and mayRepeat=repeatable and consecratesOnce=once, OF assms(1-4)])
  thus ?thesis using assms(5) by blast
qed

lemma public_profession_before_baptism_would_disprove_the_order_of_characters_if_profession_proved_confirmation:
  fixes witness :: "'p"
    and speaks baptized confirmed :: "'p \<Rightarrow> bool"
  assumes "speaks witness"
    "\<not> baptized witness"
    "\<forall> p. speaks p \<longrightarrow> confirmed p"
  shows "\<not> (\<forall> p. confirmed p \<longrightarrow> baptized p)"
  using assms by blast

lemma spiritual_strength_before_baptism_remains_compatible_with_the_desire_for_confirmation:
  fixes candidate :: "'p"
    and washed desiresBaptism united strong desiresConfirmation :: "'p \<Rightarrow> bool"
  assumes "\<not> washed candidate"
    "desiresBaptism candidate"
    "\<forall> p. desiresBaptism p \<longrightarrow> united p"
    "strong candidate"
    "\<forall> p. strong p \<longrightarrow> desiresConfirmation p"
  shows "(united candidate \<and> \<not> washed candidate) \<and> (strong candidate \<and> desiresConfirmation candidate)"
proof -
  have baptismal: "united candidate \<and> \<not> washed candidate" by (rule want_of_the_rite_is_compatible_with_a_desire_that_unites_to_christ[where catechumen=candidate and hasWashing=washed and unitedMentally=united and desiresInCharity=desiresBaptism, OF assms(1-3)])
  show ?thesis using baptismal assms(4,5) by blast
qed

lemma the_apostolic_case_would_refute_the_order_of_rites_only_if_silence_about_baptism_established_its_absence:
  fixes disciple :: "'p"
    and recorded baptized confirmed :: "'p \<Rightarrow> bool"
  assumes "\<not> recorded disciple"
    "\<forall> p. baptized p \<longrightarrow> recorded p"
    "confirmed disciple"
  shows "\<not> (\<forall> p. confirmed p \<longrightarrow> baptized p)"
  using assms by blast

lemma augustines_alternative_accounts_of_the_disciples_prior_baptism_both_support_the_shared_temporal_conclusion:
  fixes peter :: "'p"
    and johns christs washed :: "'p \<Rightarrow> bool"
  assumes "johns peter \<or> christs peter"
    "\<forall> p. johns p \<longrightarrow> washed p"
    "\<forall> p. christs p \<longrightarrow> washed p"
  shows "washed peter"
  using assms by blast

lemma the_gift_before_water_in_acts_ten_reverses_ordinary_sacramental_order_only_if_the_gift_is_the_rite:
  fixes hearer :: "'p"
    and gifted baptized confirmed :: "'p \<Rightarrow> bool"
  assumes "gifted hearer \<and> \<not> baptized hearer"
    "\<forall> p. gifted p \<longrightarrow> confirmed p"
  shows "confirmed hearer \<and> \<not> (\<forall> p. confirmed p \<longrightarrow> baptized p)"
  using assms by blast

lemma justification_and_spiritual_strength_can_be_present_before_water_while_the_ordinary_rite_still_presupposes_baptism:
  fixes hearer :: "'p"
    and strengthened justified confirmed baptized :: "'p \<Rightarrow> bool"
  assumes "strengthened hearer \<and> \<not> baptized hearer"
    "\<forall> p. strengthened p \<longrightarrow> justified p"
    "\<forall> p. confirmed p \<longrightarrow> baptized p"
  shows "(justified hearer \<and> strengthened hearer) \<and> \<not> confirmed hearer \<and> \<not> (\<forall> p. strengthened p \<longrightarrow> baptized p)"
  using assms by blast

lemma rabanuss_order_of_instruction_places_the_broadcast_of_faith_after_the_gift_received_in_baptism:
  fixes baptized neighbour :: "'p"
    and faith :: "'w"
    and received :: "'p \<Rightarrow> 'w \<Rightarrow> bool"
    and taught :: "'p \<Rightarrow> 'p \<Rightarrow> 'w \<Rightarrow> bool"
  assumes "received baptized faith"
    "taught baptized neighbour faith"
    "neighbour \<noteq> baptized"
  shows "\<exists> p. received baptized faith \<and> taught baptized p faith \<and> p \<noteq> baptized"
  using assms by blast

end
