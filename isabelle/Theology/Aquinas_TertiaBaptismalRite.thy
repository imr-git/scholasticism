theory Aquinas_TertiaBaptismalRite
  imports Aquinas_TertiaSacramentalMinistry Lombard_Baptismal_Form_And_Reception_Arguments
begin

lemma the_baptismal_character_is_both_signified_and_signifying:
  fixes washing character grace :: "'e"
    and signifies :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "signifies washing character"
      "signifies character grace"
  shows "(\<exists> middle. signifies washing middle \<and> signifies middle grace)"
  using assms by blast

lemma institution_of_a_rite_and_promulgation_of_its_obligation_can_occur_at_distinct_times:
  fixes jordan afterResurrection :: "'e"
    and confersInstitution promulgatesObligation :: "'e \<Rightarrow> bool"
  assumes "confersInstitution jordan"
      "promulgatesObligation afterResurrection"
      "jordan \<noteq> afterResurrection"
  shows "(\<exists> x y. confersInstitution x \<and> promulgatesObligation y \<and> x \<noteq> y)"
  using assms by blast

lemma the_material_of_a_generally_needed_rite_is_fitting_if_available_and_significative:
  fixes water :: "'e"
    and readilyAvailable cleanses fittingMatter :: "'e \<Rightarrow> bool"
  assumes "readilyAvailable water"
      "cleanses water"
      "(\<forall> x. readilyAvailable x \<longrightarrow> cleanses x \<longrightarrow> fittingMatter x)"
  shows "fittingMatter water"
  using assms by blast

lemma an_admixture_is_decisive_if_it_changes_the_kind_of_liquid:
  fixes mixture :: "'e"
    and retainsWaterKind materiallyEligible :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. materiallyEligible x \<longleftrightarrow> retainsWaterKind x)"
      "\<not> retainsWaterKind mixture"
  shows "\<not> materiallyEligible mixture"
  using assms by blast

lemma the_words_identify_both_the_instrumental_act_and_its_principal_source:
  fixes form :: "'e"
    and namesMinisterialWashing invokesTrinity expressesBaptism :: "'e \<Rightarrow> bool"
  assumes "namesMinisterialWashing form"
      "invokesTrinity form"
      "(\<forall> x. namesMinisterialWashing x \<longrightarrow> invokesTrinity x \<longrightarrow> expressesBaptism x)"
  shows "expressesBaptism form"
  using assms by blast

lemma an_exceptional_apostolic_command_does_not_supply_an_ordinary_permission_to_omit_the_trinitarian_form:
  fixes practice :: "'e"
    and exceptionallyCommissioned ordinaryPermission :: "'e \<Rightarrow> bool"
  assumes "exceptionallyCommissioned practice"
      "\<not> ordinaryPermission practice"
  shows "\<not> ((\<forall> x. exceptionallyCommissioned x \<longrightarrow> ordinaryPermission x))"
  using assms by blast

lemma a_valid_washing_without_immersion_refutes_the_claim_that_immersion_is_essential:
  fixes pouring :: "'e"
    and bodilyWashing immersed :: "'e \<Rightarrow> bool"
  assumes "bodilyWashing pouring"
      "\<not> immersed pouring"
  shows "\<not> ((\<forall> x. bodilyWashing x \<longrightarrow> immersed x))"
  using assms by blast

lemma one_and_three_immersions_can_differ_in_signification_while_effecting_washing:
  fixes one three :: "nat"
    and effectsWashing :: "nat \<Rightarrow> bool"
  assumes "one = 1 \<and> effectsWashing one"
      "three = 3 \<and> effectsWashing three"
  shows "effectsWashing one \<and> effectsWashing three \<and> one \<noteq> three"
  using assms by auto

lemma uniqueness_of_regeneration_excludes_two_distinct_valid_baptisms_of_one_person:
  fixes person :: "'e"
    and first second :: "'f"
    and regenerates :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x a b. regenerates a x \<longrightarrow> regenerates b x \<longrightarrow> a = b)"
      "regenerates first person"
      "regenerates second person"
  shows "first = second"
  using assms by blast

lemma essentials_of_the_rite_do_not_include_every_observance_of_solemnity:
  fixes incidental :: "'e"
    and solemn essential :: "'e \<Rightarrow> bool"
  assumes "solemn incidental"
      "\<not> essential incidental"
  shows "\<not> ((\<forall> x. solemn x \<longrightarrow> essential x))"
  using assms by blast

lemma the_principal_cause_can_give_an_effect_without_its_ordinary_instrument:
  fixes martyr :: "'e"
    and ordinaryWashing participatesInPassion obtainsBaptismalEffect :: "'e \<Rightarrow> bool"
  assumes "\<not> ordinaryWashing martyr"
      "participatesInPassion martyr"
      "(\<forall> x. participatesInPassion x \<longrightarrow> obtainsBaptismalEffect x)"
  shows "obtainsBaptismalEffect martyr \<and> \<not> ordinaryWashing martyr"
  using assms by blast

lemma blood_can_represent_the_sources_of_baptism_by_a_distinctive_kind_of_participation:
  fixes martyrdom :: "'e"
    and imitatesPassionInAct exercisesGreatLove exceptionalParticipation :: "'e \<Rightarrow> bool"
  assumes "imitatesPassionInAct martyrdom"
      "exercisesGreatLove martyrdom"
      "(\<forall> x. imitatesPassionInAct x \<longrightarrow> exercisesGreatLove x \<longrightarrow> exceptionalParticipation x)"
  shows "exceptionalParticipation martyrdom"
  using assms by blast

lemma a_ministers_preparatory_office_does_not_itself_designate_the_principal_ordinary_washing:
  fixes deacon :: "'e"
    and assistsInSacraments ordinarilyPrincipalMinister :: "'e \<Rightarrow> bool"
  assumes "assistsInSacraments deacon"
      "\<not> ordinarilyPrincipalMinister deacon"
  shows "\<not> ((\<forall> x. assistsInSacraments x \<longrightarrow> ordinarilyPrincipalMinister x))"
  using assms by blast

lemma responsibility_for_the_sacramental_whole_includes_disposition_of_its_members:
  fixes priest :: "'e"
    and ministersEucharist receivesMembers ordinaryBaptizer :: "'e \<Rightarrow> bool"
  assumes "ministersEucharist priest"
      "(\<forall> x. ministersEucharist x \<longrightarrow> receivesMembers x)"
      "(\<forall> x. receivesMembers x \<longrightarrow> ordinaryBaptizer x)"
  shows "ordinaryBaptizer priest"
  using assms by blast

lemma universal_availability_in_need_rules_out_an_absolute_ordained_minister_requirement:
  fixes layperson :: "'e"
    and ordained canBaptizeInNeed :: "'e \<Rightarrow> bool"
  assumes "\<not> ordained layperson"
      "canBaptizeInNeed layperson"
  shows "\<not> ((\<forall> x. canBaptizeInNeed x \<longrightarrow> ordained x))"
  using assms by blast

lemma the_principal_baptizer_remains_the_same_across_different_human_ministers:
  fixes woman man :: "'e"
    and christ :: "'f"
    and principal :: "'e \<Rightarrow> 'f"
  assumes "principal woman = christ"
      "principal man = christ"
  shows "principal woman = principal man"
  using assms by metis

lemma an_unbaptized_minister_can_act_with_the_churchs_intention_and_required_form:
  fixes minister :: "'e"
    and baptized intendsChurch formGiven valid :: "'e \<Rightarrow> bool"
  assumes "\<not> baptized minister"
      "intendsChurch minister"
      "formGiven minister"
      "(\<forall> x. intendsChurch x \<longrightarrow> formGiven x \<longrightarrow> valid x)"
  shows "valid minister \<and> \<not> baptized minister"
  using assms by blast

lemma two_external_ministers_need_not_imply_two_principal_baptizers:
  fixes first second :: "'e"
    and principal :: "'e \<Rightarrow> 'f"
    and christ :: "'f"
  assumes "first \<noteq> second"
      "principal first = christ"
      "principal second = christ"
  shows "first \<noteq> second \<and> principal first = principal second"
  using assms by metis

lemma spiritual_regeneration_introduces_a_need_for_teaching_after_the_washing:
  fixes child :: "'e"
    and newlyRegenerated needsInstruction requiresSponsor :: "'e \<Rightarrow> bool"
  assumes "newlyRegenerated child"
      "(\<forall> x. newlyRegenerated x \<longrightarrow> needsInstruction x)"
      "(\<forall> x. needsInstruction x \<longrightarrow> requiresSponsor x)"
  shows "requiresSponsor child"
  using assms by blast

lemma accepting_the_sponsors_office_entails_care_when_ordinary_instruction_fails:
  fixes sponsor :: "'e"
    and acceptedOffice instructionLacking mustIntervene :: "'e \<Rightarrow> bool"
  assumes "acceptedOffice sponsor"
      "instructionLacking sponsor"
      "(\<forall> x. acceptedOffice x \<longrightarrow> instructionLacking x \<longrightarrow> mustIntervene x)"
  shows "mustIntervene sponsor"
  using assms by blast

lemma the_argument_from_one_baptism_requires_an_unchanging_permission_for_the_same_invocation:
  fixes apostolic present :: "'time"
    and sameFaith sameBaptism :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
    and allowed :: "'time \<Rightarrow> bool"
  assumes acts: "allowed apostolic"
    and unity: "sameFaith apostolic present \<and> sameBaptism apostolic present"
    and extension: "\<forall>s t. sameFaith s t \<longrightarrow> sameBaptism s t \<longrightarrow> allowed s \<longrightarrow> allowed t"
  shows "allowed present \<and> allowed apostolic"
  using assms by blast

lemma ambroses_three_referents_reach_an_ordinary_permission_only_if_intelligible_invocation_is_sufficient:
  fixes son father spirit :: "'person"
    and spoken indicated anointed anointer instrument :: "'person \<Rightarrow> bool"
    and permitted :: "bool"
  assumes utterance: "\<forall>p. spoken p \<longleftrightarrow> p = son"
    and distinct: "father \<noteq> son \<and> spirit \<noteq> son"
    and subject: "anointed son"
    and agent: "anointer father"
    and unction: "instrument spirit"
    and subjectRule: "\<forall>x. anointed x \<longrightarrow> indicated x"
    and agentRule: "\<forall>x. anointer x \<longrightarrow> indicated x"
    and meansRule: "\<forall>x. instrument x \<longrightarrow> indicated x"
    and semanticCriterion: "indicated father \<and> indicated son \<and> indicated spirit \<longrightarrow> permitted"
  shows "permitted \<and> (indicated father \<and> \<not> spoken father)"
proof -
 note roles = naming_the_anointed_can_signify_each_person_without_pronouncing_each_personal_name[where son=son and father=father and spirit=spirit and spoken=spoken and indicated=indicated and anointed=anointed and anointer=anointer and instrument=instrument, OF utterance distinct subject agent unction subjectRule agentRule meansRule]
 show ?thesis using roles semanticCriterion by blast
qed

lemma the_nonrepetition_ruling_recognizes_the_rite_in_nicholass_case_without_a_separate_grant_for_every_case:
  fixes recipient :: "'person"
    and namedTrinity namedChrist received mayRepeat :: "'person \<Rightarrow> bool"
  assumes christName: "namedChrist recipient"
    and trinitarian: "\<forall>p. namedTrinity p \<longrightarrow> received p"
    and christForm: "\<forall>p. namedChrist p \<longrightarrow> received p"
    and once: "\<forall>p. received p \<longrightarrow> \<not> mayRepeat p"
    and ifMissing: "\<forall>p. \<not> received p \<longrightarrow> mayRepeat p"
  shows "(namedChrist recipient \<and> \<not> mayRepeat recipient) \<and> \<not> (\<not> received recipient)"
proof -
 have reported: "namedTrinity recipient \<or> namedChrist recipient" using christName by blast
 note ruling = accepting_either_baptismal_invocation_in_nicholass_case_excludes_a_second_baptism_on_either_ground[where recipient=recipient and namedTrinity=namedTrinity and namedChrist=namedChrist and received=received and mayRepeat=mayRepeat, OF reported trinitarian christForm once]
 show ?thesis using ruling christName ifMissing by blast
qed

lemma pelagiuss_ruling_and_didymuss_argument_agree_for_a_person_who_reports_only_the_lords_name:
  fixes convert :: "'case"
    and onlyLord omitsName complete administerTrinitarian :: "'case \<Rightarrow> bool"
  assumes report: "onlyLord convert"
    and decree: "\<forall>x. onlyLord x \<longrightarrow> administerTrinitarian x"
    and speech: "\<forall>x. onlyLord x \<longrightarrow> omitsName x"
    and didymus: "\<forall>x. omitsName x \<longrightarrow> \<not> complete x"
  shows "(administerTrinitarian convert \<and> \<not> complete convert) \<and> \<not> (\<forall>x. onlyLord x \<longrightarrow> complete x)"
  using assms by blast

lemma a_sensible_form_or_special_dispensation_is_needed_even_where_naming_christ_indicates_the_three_persons:
  fixes son father spirit :: "'person"
    and spoken indicated anointed anointer instrument :: "'person \<Rightarrow> bool"
    and rightFaith authorized valid :: "bool"
  assumes utterance: "\<forall>p. spoken p \<longleftrightarrow> p = son"
    and distinct: "father \<noteq> son \<and> spirit \<noteq> son"
    and subject: "anointed son"
    and agent: "anointer father"
    and unction: "instrument spirit"
    and subjectRule: "\<forall>x. anointed x \<longrightarrow> indicated x"
    and agentRule: "\<forall>x. anointer x \<longrightarrow> indicated x"
    and meansRule: "\<forall>x. instrument x \<longrightarrow> indicated x"
    and faith: "rightFaith"
    and ordinary: "\<not> authorized"
    and instituted: "valid \<longrightarrow> authorized \<or> (spoken father \<and> spoken son \<and> spoken spirit)"
  shows "((indicated father \<and> indicated son \<and> indicated spirit) \<and> rightFaith) \<and> \<not> valid \<and> \<not> ((indicated father \<and> indicated son \<and> indicated spirit) \<longrightarrow> rightFaith \<longrightarrow> valid)"
proof -
 note roles = naming_the_anointed_can_signify_each_person_without_pronouncing_each_personal_name[where son=son and father=father and spirit=spirit and spoken=spoken and indicated=indicated and anointed=anointed and anointer=anointer and instrument=instrument, OF utterance distinct subject agent unction subjectRule agentRule meansRule]
 show ?thesis using roles faith ordinary instituted by blast
qed

lemma at_christs_baptism_the_voice_humanity_and_dove_exhibit_three_distinct_sensible_signs:
  fixes father son spirit :: "'person"
    and voice flesh dove :: "'sign"
    and appears :: "'person \<Rightarrow> 'sign"
    and sensible :: "'sign \<Rightarrow> bool"
  assumes manifestations: "appears father = voice \<and> appears son = flesh \<and> appears spirit = dove"
    and signs: "sensible voice \<and> sensible flesh \<and> sensible dove"
    and distinctions: "voice \<noteq> flesh \<and> voice \<noteq> dove \<and> flesh \<noteq> dove"
  shows "(sensible (appears father) \<and> sensible (appears son) \<and> sensible (appears spirit)) \<and> (appears father \<noteq> appears son \<and> appears father \<noteq> appears spirit \<and> appears son \<noteq> appears spirit)"
  using assms by metis

lemma an_apostolic_invocation_can_honor_christs_name_without_establishing_an_ordinary_license:
  fixes apostolic :: "'case"
    and commissioned invokesChrist spiritGiven honorsName ordinaryPermission :: "'case \<Rightarrow> bool"
  assumes revelation: "commissioned apostolic"
    and invocation: "invokesChrist apostolic"
    and gift: "\<forall>x. commissioned x \<longrightarrow> invokesChrist x \<longrightarrow> spiritGiven x"
    and honor: "\<forall>x. invokesChrist x \<longrightarrow> spiritGiven x \<longrightarrow> honorsName x"
    and limit: "\<not> ordinaryPermission apostolic"
  shows "(spiritGiven apostolic \<and> honorsName apostolic) \<and> \<not> (\<forall>x. commissioned x \<longrightarrow> ordinaryPermission x)"
proof -
 note exceptionOnly = an_exceptional_apostolic_command_does_not_supply_an_ordinary_permission_to_omit_the_trinitarian_form[where practice=apostolic and exceptionallyCommissioned=commissioned and ordinaryPermission=ordinaryPermission, OF revelation limit]
 show ?thesis using exceptionOnly revelation invocation gift honor by blast
qed

lemma the_ambrosian_reading_preserves_intelligible_trinitarian_content_in_the_exceptional_invocation:
  fixes son father spirit :: "'person"
    and spoken indicated anointed anointer instrument :: "'person \<Rightarrow> bool"
    and commissioned fitting :: "bool"
  assumes utterance: "\<forall>p. spoken p \<longleftrightarrow> p = son"
    and distinct: "father \<noteq> son \<and> spirit \<noteq> son"
    and subject: "anointed son"
    and agent: "anointer father"
    and unction: "instrument spirit"
    and subjectRule: "\<forall>x. anointed x \<longrightarrow> indicated x"
    and agentRule: "\<forall>x. anointer x \<longrightarrow> indicated x"
    and meansRule: "\<forall>x. instrument x \<longrightarrow> indicated x"
    and dispensation: "commissioned"
    and reason: "commissioned \<longrightarrow> indicated father \<longrightarrow> indicated son \<longrightarrow> indicated spirit \<longrightarrow> fitting"
  shows "fitting \<and> (indicated father \<and> \<not> spoken father) \<and> (indicated spirit \<and> \<not> spoken spirit)"
proof -
 note roles = naming_the_anointed_can_signify_each_person_without_pronouncing_each_personal_name[where son=son and father=father and spirit=spirit and spoken=spoken and indicated=indicated and anointed=anointed and anointer=anointer and instrument=instrument, OF utterance distinct subject agent unction subjectRule agentRule meansRule]
 show ?thesis using roles dispensation reason by blast
qed

lemma nicholass_exclusion_of_repetition_is_answered_by_distinguishing_the_apostolic_case_from_ordinary_permission:
  fixes apostolic :: "'case"
    and commissioned invokesChrist signifiesTrinity valid mustRepeat ordinaryPermission :: "'case \<Rightarrow> bool"
  assumes first: "commissioned apostolic"
    and practice: "invokesChrist apostolic"
    and second: "\<forall>x. invokesChrist x \<longrightarrow> signifiesTrinity x"
    and authorized: "\<forall>x. commissioned x \<longrightarrow> signifiesTrinity x \<longrightarrow> valid x"
    and once: "\<forall>x. valid x \<longrightarrow> \<not> mustRepeat x"
    and scope: "\<not> ordinaryPermission apostolic"
  shows "(signifiesTrinity apostolic \<and> valid apostolic \<and> \<not> mustRepeat apostolic) \<and> \<not> (\<forall>x. commissioned x \<longrightarrow> ordinaryPermission x)"
proof -
 note limited = an_exceptional_apostolic_command_does_not_supply_an_ordinary_permission_to_omit_the_trinitarian_form[where practice=apostolic and exceptionallyCommissioned=commissioned and ordinaryPermission=ordinaryPermission, OF first scope]
 show ?thesis using limited first practice second authorized once by blast
qed

end
