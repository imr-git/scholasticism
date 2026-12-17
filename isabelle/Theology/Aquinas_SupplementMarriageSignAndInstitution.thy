theory Aquinas_SupplementMarriageSignAndInstitution
  imports Aquinas_SupplementReasonAndConjugalIntention
begin

lemma the_absence_of_an_essential_priestly_blessing_excludes_sacramental_form_only_if_that_blessing_is_its_only_candidate:
  fixes blessing :: "'e"
    and essentialForm :: "'e \<Rightarrow> bool"
    and sacrament :: "bool"
  assumes "\<not> essentialForm blessing"
      "(\<forall> x. essentialForm x \<longrightarrow> x = blessing)"
      "sacrament \<longrightarrow> (\<exists> x. essentialForm x)"
  shows "\<not> sacrament"
  using assms by blast

lemma hughs_material_element_requirement_would_exclude_marriage_if_it_always_meant_a_physical_element_distinct_from_the_agents_acts:
  fixes marriage :: "'e"
    and hasElement sacrament :: "'e \<Rightarrow> bool"
  assumes "\<not> hasElement marriage"
      "(\<forall> x. sacrament x \<longrightarrow> hasElement x)"
  shows "\<not> sacrament marriage"
  using assms by blast

lemma pleasure_would_block_connection_with_the_passion_only_if_conformity_were_confined_to_suffering:
  fixes marriage :: "'e"
    and painful conforms efficacious :: "'e \<Rightarrow> bool"
  assumes "\<not> painful marriage"
      "(\<forall> x. conforms x \<longrightarrow> painful x)"
      "(\<forall> x. efficacious x \<longrightarrow> conforms x)"
  shows "\<not> efficacious marriage"
  using assms by blast

lemma failure_to_cause_the_union_of_christ_and_the_church_would_exclude_marriage_only_if_every_signified_reality_were_caused:
  fixes marriage :: "'e"
    and christChurchUnion :: "'f"
    and signifies effects :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sacrament :: "'e \<Rightarrow> bool"
  assumes "signifies marriage christChurchUnion"
      "\<not> effects marriage christChurchUnion"
      "(\<forall> x y. sacrament x \<longrightarrow> signifies x y \<longrightarrow> effects x y)"
  shows "\<not> sacrament marriage"
  using assms by blast

lemma repeatability_excludes_the_intermediate_reality_only_if_it_must_be_an_indelible_character:
  fixes marriage :: "'e"
    and repeatable character intermediate :: "'e \<Rightarrow> bool"
  assumes "repeatable marriage"
      "(\<forall> x. character x \<longrightarrow> \<not> repeatable x)"
      "(\<forall> x. intermediate x \<longrightarrow> character x)"
  shows "\<not> intermediate marriage"
  using assms by blast

lemma the_epistle_names_marriage_a_sacrament_under_the_authors_reading_of_its_referent:
  fixes marriage referent :: "'e"
    and namedSacrament :: "'e \<Rightarrow> bool"
  assumes "namedSacrament referent"
      "referent = marriage"
  shows "namedSacrament marriage"
  using assms by blast

lemma the_sacred_sign_definition_and_the_spousal_figure_supply_the_minor_and_major_of_the_contrary:
  fixes marriage :: "'e"
    and union :: "'f"
    and sacred :: "'f \<Rightarrow> bool"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sacrament :: "'e \<Rightarrow> bool"
  assumes "signifies marriage union"
      "sacred union"
      "(\<forall> x. ((\<exists> y. signifies x y \<and> sacred y)) \<longrightarrow> sacrament x)"
  shows "sacrament marriage"
  using assms by blast

lemma consent_words_can_supply_essential_form_without_the_priestly_blessing_being_essential:
  fixes consentWords blessing :: "'e"
    and essentialForm sacramentalBlessing :: "'e \<Rightarrow> bool"
  assumes "essentialForm consentWords"
      "sacramentalBlessing blessing \<and> \<not> essentialForm blessing"
  shows "((\<exists> s. essentialForm s)) \<and> ((\<exists> s. sacramentalBlessing s \<and> \<not> essentialForm s))"
  using assms by blast

lemma the_participants_sensible_acts_can_supply_matter_in_both_penance_and_marriage:
  fixes penance marriage :: "'e"
    and penitentialAct consentAct :: "'f"
    and perceptible :: "'f \<Rightarrow> bool"
    and constitutive suppliesMatter :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "perceptible penitentialAct \<and> perceptible consentAct"
      "constitutive penitentialAct penance \<and> constitutive consentAct marriage"
      "(\<forall> act rite. perceptible act \<longrightarrow> constitutive act rite \<longrightarrow> suppliesMatter act rite)"
  shows "suppliesMatter penitentialAct penance \<and> suppliesMatter consentAct marriage"
  using assms by blast

lemma shared_charity_gives_one_respect_of_conformity_without_a_shared_penal_experience:
  fixes marriage passion :: "'e"
    and charity pain :: "'f"
    and exhibits :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "exhibits passion charity \<and> exhibits marriage charity"
      "exhibits passion pain \<and> \<not> exhibits marriage pain"
  shows "((\<exists> r. exhibits passion r \<and> exhibits marriage r)) \<and> \<not> ((\<forall> r. exhibits passion r \<longrightarrow> exhibits marriage r))"
  using assms by blast

lemma the_rule_for_effecting_contained_reality_does_not_imply_effecting_everything_figured:
  fixes grace spousalUnion :: "'e"
    and signified contained caused :: "'e \<Rightarrow> bool"
  assumes "signified grace \<and> contained grace"
      "signified spousalUnion \<and> \<not> caused spousalUnion"
      "(\<forall> x. signified x \<longrightarrow> contained x \<longrightarrow> caused x)"
  shows "caused grace \<and> \<not> ((\<forall> x. signified x \<longrightarrow> caused x)) \<and> \<not> contained spousalUnion"
  using assms by blast

lemma the_visible_acts_generate_a_bond_that_itself_signifies_and_has_a_further_effect:
  fixes consentActs bond grace spousalUnion :: "'e"
    and produces signifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and contained :: "'e \<Rightarrow> bool"
  assumes "produces consentActs bond"
      "signifies bond grace \<and> contained grace"
      "signifies bond spousalUnion \<and> \<not> contained spousalUnion"
  shows "((\<exists> x. produces consentActs x \<and> signifies x grace)) \<and> ((\<exists> x. signifies bond x \<and> contained x)) \<and> ((\<exists> x. signifies bond x \<and> \<not> contained x))"
  using assms by blast

lemma the_natural_law_argument_excludes_institution_only_if_every_specification_is_already_fixed_by_nature:
  fixes marriage :: "'e"
    and natural needsInstitution :: "'e \<Rightarrow> bool"
  assumes "natural marriage"
      "(\<forall> x. natural x \<longrightarrow> \<not> needsInstitution x)"
  shows "\<not> needsInstitution marriage"
  using assms by blast

lemma the_medicine_argument_excludes_a_pre_fall_institution_only_if_each_institution_is_an_answer_to_sin:
  fixes beforeFall :: "'e"
    and wound presentMarriage :: "'e \<Rightarrow> bool"
  assumes "\<not> wound beforeFall"
      "(\<forall> t. presentMarriage t \<longrightarrow> wound t)"
  shows "\<not> presentMarriage beforeFall"
  using assms by blast

lemma a_later_institution_rules_out_an_earlier_one_only_if_institution_is_unique_without_respect_to_end:
  fixes earlier laterTime :: "'e"
    and institution :: "'e \<Rightarrow> bool"
  assumes "earlier \<noteq> laterTime"
      "institution laterTime"
      "(\<forall> x y. institution x \<longrightarrow> institution y \<longrightarrow> x = y)"
  shows "\<not> institution earlier"
  using assms by blast

lemma adams_specific_words_and_a_command_also_given_to_animals_leave_no_divine_institution_under_a_restrictive_rule_of_evidence:
  fixes wordsOfAdam commonCommand :: "'e"
    and expresslyDivine specificallyMarital :: "'e \<Rightarrow> bool"
  assumes "\<not> expresslyDivine wordsOfAdam"
      "\<not> specificallyMarital commonCommand"
      "(\<forall> x. expresslyDivine x \<and> specificallyMarital x \<longrightarrow> x = wordsOfAdam \<or> x = commonCommand)"
  shows "\<not> ((\<exists> x. expresslyDivine x \<and> specificallyMarital x))"
  using assms by blast

lemma the_new_laws_beginning_excludes_an_earlier_origin_only_if_marriage_has_one_aspect_of_institution:
  fixes marriage :: "'e"
    and newLaw earlierInstitution :: "'e \<Rightarrow> bool"
  assumes "newLaw marriage"
      "(\<forall> x. newLaw x \<longrightarrow> \<not> earlierInstitution x)"
  shows "\<not> earlierInstitution marriage"
  using assms by blast

lemma matthews_appeal_to_creation_grounds_an_institution_at_the_beginning_under_the_spousal_reading:
  fixes beginning :: "'e"
    and originalPair divineInstitution :: "'e \<Rightarrow> bool"
  assumes "originalPair beginning"
      "(\<forall> t. originalPair t \<longrightarrow> divineInstitution t)"
  shows "divineInstitution beginning"
  using assms by blast

lemma the_original_need_for_procreation_supplies_a_reason_for_marriage_independent_of_sin:
  fixes innocence :: "'e"
    and needsProcreation hasReasonToInstitute :: "'e \<Rightarrow> bool"
  assumes "needsProcreation innocence"
      "(\<forall> t. needsProcreation t \<longrightarrow> hasReasonToInstitute t)"
  shows "hasReasonToInstitute innocence"
  using assms by blast

datatype marriage_institution_aspect = AspectProcreation | AspectRemedyForSin | AspectEligiblePersons | AspectChristAndChurch | AspectDomesticFriendship
datatype marriage_setting = SettingInnocence | SettingLawOfNatureAfterFall | SettingMosaicLaw | SettingNewLaw | SettingCivilLaw
fun marriage_institution_setting :: "marriage_institution_aspect \<Rightarrow> marriage_setting" where
  "marriage_institution_setting AspectProcreation = SettingInnocence" |
  "marriage_institution_setting AspectRemedyForSin = SettingLawOfNatureAfterFall" |
  "marriage_institution_setting AspectEligiblePersons = SettingMosaicLaw" |
  "marriage_institution_setting AspectChristAndChurch = SettingNewLaw" |
  "marriage_institution_setting AspectDomesticFriendship = SettingCivilLaw"
fun sacramental_institution_respect :: "marriage_institution_aspect \<Rightarrow> bool" where
  "sacramental_institution_respect AspectProcreation = False" |
  "sacramental_institution_respect AspectRemedyForSin = True" |
  "sacramental_institution_respect AspectEligiblePersons = True" |
  "sacramental_institution_respect AspectChristAndChurch = True" |
  "sacramental_institution_respect AspectDomesticFriendship = False"

lemma the_five_aspects_of_marriage_have_distinct_institutional_settings_and_the_middle_three_have_sacramental_respect:
  "(marriage_institution_setting a = marriage_institution_setting c \<longleftrightarrow> a = c) \<and>
   (sacramental_institution_respect a \<longleftrightarrow> a = AspectRemedyForSin \<or> a = AspectEligiblePersons \<or> a = AspectChristAndChurch)"
  by (cases a; cases c) simp_all

lemma a_general_natural_requirement_to_punish_wrongdoing_does_not_determine_one_sanction_for_all_offenses:
  fixes offenseA offenseB :: "'e"
    and sanction :: "'e \<Rightarrow> 'f"
    and punishable :: "'e \<Rightarrow> bool"
  assumes "punishable offenseA \<and> punishable offenseB"
      "sanction offenseA \<noteq> sanction offenseB"
  shows "\<not> ((\<forall> x y. punishable x \<longrightarrow> punishable y \<longrightarrow> sanction x = sanction y))"
  using assms by blast

lemma institution_for_procreation_in_innocence_is_compatible_with_the_absence_of_an_institution_as_remedy:
  fixes period :: "'e"
    and needsProcreation wounded institutionForNature institutionForRemedy :: "'e \<Rightarrow> bool"
  assumes "needsProcreation period \<and> \<not> wounded period"
      "(\<forall> t. needsProcreation t \<longrightarrow> institutionForNature t)"
      "(\<forall> t. institutionForRemedy t \<longrightarrow> wounded t)"
  shows "institutionForNature period \<and> \<not> institutionForRemedy period"
  using assms by blast

lemma two_institutions_at_distinct_times_are_compatible_with_uniqueness_at_a_fixed_aspect:
  fixes oldTime newTime :: "'e"
    and natureAspect sacramentalAspect :: "'f"
    and settles :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "settles oldTime natureAspect"
      "settles newTime sacramentalAspect"
      "oldTime \<noteq> newTime"
      "(\<forall> t s a. settles t a \<longrightarrow> settles s a \<longrightarrow> t = s)"
  shows "natureAspect \<noteq> sacramentalAspect"
  using assms by blast

lemma human_utterance_and_divine_institution_can_be_conjoined_through_inspiration_and_an_interpreted_deed:
  fixes adam :: "'e"
    and speaks marriageInspired :: "'e \<Rightarrow> bool"
    and formedAsHelper commandToMultiply :: "bool"
  assumes "speaks adam"
      "formedAsHelper \<and> commandToMultiply \<longrightarrow> marriageInspired adam"
      "formedAsHelper \<and> commandToMultiply"
  shows "speaks adam \<and> marriageInspired adam"
  using assms by blast

end
