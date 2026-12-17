theory Aquinas_SupplementTheSignOfAnointing
  imports Aquinas_SupplementSolemnAndPublicPenance Lombard_Forgiven_Sins_And_Anointing_Arguments
begin

lemma the_use_of_oil_in_a_nonsacramental_rite_excludes_anointing_only_if_matter_determines_the_kind_alone:
  fixes catechumenRite sickRite :: "'e"
    and usesOil sacrament :: "'e \<Rightarrow> bool"
  assumes "usesOil catechumenRite \<and> usesOil sickRite"
      "\<not> sacrament catechumenRite"
      "(\<forall> x y. usesOil x \<longrightarrow> usesOil y \<longrightarrow> (sacrament x \<longleftrightarrow> sacrament y))"
  shows "\<not> sacrament sickRite"
  using assms by blast

lemma absence_of_a_figure_in_the_earlier_law_would_exclude_the_rite_only_under_a_universal_typological_requirement:
  fixes rite :: "'e"
    and hasCorrespondingOldRite newSacrament :: "'e \<Rightarrow> bool"
  assumes "\<not> hasCorrespondingOldRite rite"
      "(\<forall> x. newSacrament x \<longrightarrow> hasCorrespondingOldRite x)"
  shows "\<not> newSacrament rite"
  using assms by blast

lemma exclusion_from_every_dionysian_function_would_rule_out_a_sacrament_if_the_division_is_exhaustive:
  fixes rite :: "'e"
    and purges illuminates perfects sacrament :: "'e \<Rightarrow> bool"
  assumes "\<not> purges rite \<and> \<not> illuminates rite \<and> \<not> perfects rite"
      "(\<forall> x. sacrament x \<longrightarrow> purges x \<or> illuminates x \<or> perfects x)"
  shows "\<not> sacrament rite"
  using assms by blast

lemma a_unique_rite_meeting_a_need_is_sacramental_if_some_sacrament_must_meet_that_need:
  fixes anointing :: "'e"
    and assistsDeparting sacrament :: "'e \<Rightarrow> bool"
  assumes "(\<exists> x. sacrament x \<and> assistsDeparting x)"
      "(\<forall> x. assistsDeparting x \<longrightarrow> x = anointing)"
  shows "sacrament anointing"
  using assms by metis

lemma anointings_healing_of_sin_places_it_in_the_class_of_spiritual_medicines_under_the_scriptural_reading:
  fixes rite :: "'e"
    and orderedToRemission spiritualMedicine sacrament :: "'e \<Rightarrow> bool"
  assumes "orderedToRemission rite"
      "(\<forall> x. orderedToRemission x \<longrightarrow> spiritualMedicine x)"
      "(\<forall> x. spiritualMedicine x \<longrightarrow> sacrament x)"
  shows "sacrament rite"
  using assms by blast

lemma a_rite_that_only_prepares_for_baptism_and_one_that_reaches_its_own_healing_end_can_share_oil:
  fixes catechumen sick :: "'e"
    and usesOil onlyPrepares :: "'e \<Rightarrow> bool"
  assumes "usesOil catechumen \<and> usesOil sick"
      "onlyPrepares catechumen \<and> \<not> onlyPrepares sick"
  shows "(\<exists> x y. usesOil x \<and> usesOil y \<and> onlyPrepares x \<and> \<not> onlyPrepares y)"
  using assms by blast

lemma an_earlier_healing_can_be_a_remote_figure_without_being_a_corresponding_sacrament:
  fixes earlierHealing :: "'e"
    and remotelyFigures correspondingSacrament :: "'e \<Rightarrow> bool"
  assumes "remotelyFigures earlierHealing"
      "\<not> correspondingSacrament earlierHealing"
  shows "\<not> ((\<forall> x. remotelyFigures x \<longrightarrow> correspondingSacrament x))"
  using assms by blast

lemma omission_from_a_treatise_on_hierarchy_does_not_exclude_the_purgative_and_illuminative_effects_of_a_rite:
  fixes rite :: "'e"
    and includedByDionysius purges illuminates :: "'e \<Rightarrow> bool"
  assumes "\<not> includedByDionysius rite"
      "purges rite \<and> illuminates rite"
  shows "\<not> ((\<forall> x. (purges x \<or> illuminates x) \<longrightarrow> includedByDionysius x))"
  using assms by blast

lemma two_repetitions_would_entail_two_sacraments_if_the_part_to_whole_assignment_were_injective:
  fixes first second :: "'e"
    and riteOf :: "'e \<Rightarrow> 'f"
  assumes "first \<noteq> second"
      "(\<forall> x y. riteOf x = riteOf y \<longrightarrow> x = y)"
  shows "riteOf first \<noteq> riteOf second"
  using assms by blast

lemma calling_the_action_anointing_does_not_resolve_whether_each_partial_action_is_a_complete_sacrament:
  fixes first second :: "'e"
    and whole :: "'f"
    and belongsTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "first \<noteq> second"
      "belongsTo first whole \<and> belongsTo second whole"
  shows "(\<exists> x y s. x \<noteq> y \<and> belongsTo x s \<and> belongsTo y s)"
  using assms by blast

lemma a_change_of_minister_would_divide_a_rite_only_if_every_single_rite_had_one_identical_minister_for_all_its_parts:
  fixes first second :: "'e"
    and oneRite :: "'f"
    and ministersPartOf :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "first \<noteq> second"
      "ministersPartOf first oneRite \<and> ministersPartOf second oneRite"
  shows "\<not> ((\<forall> x y r. ministersPartOf x r \<longrightarrow> ministersPartOf y r \<longrightarrow> x = y))"
  using assms by blast

lemma several_immersions_in_one_baptism_counter_a_rule_counting_sacraments_by_their_repeated_bodily_acts:
  fixes immersionOne immersionTwo :: "'e"
    and riteOf :: "'e \<Rightarrow> 'f"
  assumes "immersionOne \<noteq> immersionTwo"
      "riteOf immersionOne = riteOf immersionTwo"
  shows "\<not> ((\<forall> x y. riteOf x = riteOf y \<longrightarrow> x = y))"
  using assms by blast

lemma an_incomplete_first_application_cannot_itself_be_a_complete_distinct_sacrament:
  fixes first :: "'e"
    and complete independentSacrament :: "'e \<Rightarrow> bool"
  assumes "\<not> complete first"
      "(\<forall> x. independentSacrament x \<longrightarrow> complete x)"
  shows "\<not> independentSacrament first"
  using assms by blast

lemma parts_with_different_constitutions_can_belong_to_one_whole:
  fixes flesh bone :: "'e"
    and person :: "'f"
    and matterOf :: "'e \<Rightarrow> 'g"
    and partOf :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "partOf flesh person \<and> partOf bone person"
      "matterOf flesh \<noteq> matterOf bone"
  shows "(\<exists> x y w. matterOf x \<noteq> matterOf y \<and> partOf x w \<and> partOf y w)"
  using assms by blast

lemma different_applications_can_form_one_complete_act_by_referring_to_one_integral_sign:
  fixes first second :: "'e"
    and unitedAct :: "'f"
    and contributesTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "contributesTo first unitedAct \<and> contributesTo second unitedAct"
      "first \<noteq> second"
  shows "(\<exists> w. contributesTo first w \<and> contributesTo second w \<and> first \<noteq> second)"
  using assms by blast

lemma a_substitute_can_continue_an_unfinished_rite_without_duplicating_the_completed_application:
  fixes successor :: "'e"
    and earlier laterPart :: "'f"
    and alreadyDone continuesWith :: "'f \<Rightarrow> bool"
    and takesUp :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "alreadyDone earlier"
      "\<not> alreadyDone laterPart"
      "continuesWith laterPart \<and> takesUp successor laterPart"
  shows "earlier \<noteq> laterPart \<and> takesUp successor laterPart"
  using assms by metis

lemma lack_of_a_gospel_institution_narrative_entails_noninstitution_only_under_a_completeness_assumption:
  fixes anointing :: "'e"
    and narratedInstitution institutedByChrist :: "'e \<Rightarrow> bool"
  assumes "\<not> narratedInstitution anointing"
      "(\<forall> x. institutedByChrist x \<longrightarrow> narratedInstitution x)"
  shows "\<not> institutedByChrist anointing"
  using assms by blast

lemma lombards_apostolic_institution_statement_excludes_christs_institution_only_when_the_verbs_are_taken_in_the_same_sense:
  fixes anointing :: "'e"
    and apostlesInstituted christInstituted :: "'e \<Rightarrow> bool"
  assumes "apostlesInstituted anointing"
      "(\<forall> x. apostlesInstituted x \<longrightarrow> \<not> christInstituted x)"
  shows "\<not> christInstituted anointing"
  using assms by blast

lemma failure_to_administer_a_rite_personally_would_imply_noninstitution_only_if_institution_required_administration:
  fixes anointing :: "'e"
    and administeredByChrist institutedByChrist :: "'e \<Rightarrow> bool"
  assumes "\<not> administeredByChrist anointing"
      "(\<forall> x. institutedByChrist x \<longrightarrow> administeredByChrist x)"
  shows "\<not> institutedByChrist anointing"
  using assms by blast

lemma the_a_fortiori_case_for_divine_institution_uses_the_greater_dignity_of_the_new_order:
  fixes oldRites newRites :: "'e"
    and greaterDignity :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and divinelyInstituted :: "'e \<Rightarrow> bool"
  assumes "divinelyInstituted oldRites"
      "greaterDignity newRites oldRites"
      "(\<forall> x y. greaterDignity x y \<longrightarrow> divinelyInstituted y \<longrightarrow> divinelyInstituted x)"
  shows "divinelyInstituted newRites"
  using assms by blast

lemma the_inability_of_successors_to_abolish_a_sacrament_counts_against_an_institution_by_apostolic_office_alone:
  fixes rite :: "'e"
    and institutedByApostolicOffice abolishableBySuccessors :: "'e \<Rightarrow> bool"
  assumes "\<not> abolishableBySuccessors rite"
      "(\<forall> x. institutedByApostolicOffice x \<longrightarrow> abolishableBySuccessors x)"
  shows "\<not> institutedByApostolicOffice rite"
  using assms by blast

lemma an_apostolic_anointing_in_mark_can_be_narrated_without_a_narrative_of_institution:
  fixes rite :: "'e"
    and apostolicUseRecorded institutionNarrated :: "'e \<Rightarrow> bool"
  assumes "apostolicUseRecorded rite"
      "\<not> institutionNarrated rite"
  shows "\<not> ((\<forall> x. apostolicUseRecorded x \<longrightarrow> institutionNarrated x))"
  using assms by blast

lemma apostolic_promulgation_of_christs_institution_is_compatible_with_lombards_attribution_under_the_proposed_reading:
  fixes christ apostles :: "'e"
    and rite :: "'f"
    and promulgates institutes :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sacrament :: "'f \<Rightarrow> bool"
  assumes "promulgates apostles rite"
      "sacrament rite"
      "(\<forall> s. sacrament s \<longrightarrow> institutes christ s)"
  shows "promulgates apostles rite \<and> institutes christ rite"
  using assms apostolic_promulgation_is_consistent_with_institution_by_christ by metis

lemma an_administration_limited_to_rites_christ_received_as_examples_excludes_anointing_without_excluding_its_institution:
  fixes rite :: "'e"
    and fittingForChrist receivedAsExample administered :: "'e \<Rightarrow> bool"
  assumes "\<not> fittingForChrist rite"
      "(\<forall> x. receivedAsExample x \<longrightarrow> fittingForChrist x)"
      "(\<forall> x. administered x \<longrightarrow> receivedAsExample x)"
  shows "\<not> administered rite"
  using assms by blast

lemma the_two_uses_of_oil_in_the_masters_list_leave_the_preparation_for_baptism_distinct_from_the_principal_healing:
  fixes baptismal sick :: "'rite" and reception healing :: "'endstate"
    and endOf :: "'rite \<Rightarrow> 'endstate" and usesOil onlyPrepares :: "'rite \<Rightarrow> bool"
  assumes shared: "usesOil baptismal \<and> usesOil sick"
    and first: "endOf baptismal = reception" and second: "endOf sick = healing" and different: "reception \<noteq> healing"
    and preparation: "\<forall>r. endOf r = reception \<longrightarrow> onlyPrepares r"
    and principal: "\<forall>r. endOf r = healing \<longrightarrow> \<not> onlyPrepares r"
  shows "baptismal \<noteq> sick \<and> (\<exists>x y. usesOil x \<and> usesOil y \<and> onlyPrepares x \<and> \<not> onlyPrepares y)"
proof -
  have different_uses: "(usesOil baptismal \<and> usesOil sick) \<and> baptismal \<noteq> sick"
    using anointing_at_baptism_and_anointing_the_sick_are_distinguishable_even_where_both_employ_oil[OF shared first second different] by blast
  have ends: "onlyPrepares baptismal \<and> \<not> onlyPrepares sick" using preparation principal first second by blast
  have examples: "\<exists>x y. usesOil x \<and> usesOil y \<and> onlyPrepares x \<and> \<not> onlyPrepares y"
    by (rule a_rite_that_only_prepares_for_baptism_and_one_that_reaches_its_own_healing_end_can_share_oil[OF shared ends])
  show ?thesis using different_uses examples by blast
qed

lemma james_instruction_supports_the_masters_attribution_while_the_instituting_lawgiver_and_the_apostolic_teachers_remain_distinct:
  fixes james :: "'witness" and christ apostles :: "'agent" and rite :: "'rite"
    and apostolic :: "'witness \<Rightarrow> bool" and prayer oil :: "'witness \<Rightarrow> 'rite \<Rightarrow> bool"
    and taught masterAttributes sacrament :: "'rite \<Rightarrow> bool"
    and promulgates institutes :: "'agent \<Rightarrow> 'rite \<Rightarrow> bool"
  assumes apostle: "apostolic james" and prays: "prayer james rite" and anoints: "oil james rite"
    and testimony: "\<forall>w r. apostolic w \<longrightarrow> prayer w r \<longrightarrow> oil w r \<longrightarrow> taught r"
    and master: "\<forall>r. taught r \<longrightarrow> masterAttributes r"
    and communication: "\<forall>r. taught r \<longrightarrow> promulgates apostles r"
    and status: "sacrament rite" and lawgiver: "\<forall>r. sacrament r \<longrightarrow> institutes christ r"
    and distinctAgents: "christ \<noteq> apostles"
  shows "(masterAttributes rite \<and> promulgates apostles rite \<and> institutes christ rite) \<and>
    \<not> (\<forall>x y r. promulgates x r \<longrightarrow> institutes y r \<longrightarrow> x = y)"
proof -
  have citation: "taught rite \<and> masterAttributes rite"
    using james_prescription_of_prayer_and_anointing_is_the_apostolic_testimony_on_which_lombard_assigns_the_rite_to_the_apostles[OF apostle prays anoints testimony master] by blast
  have publication: "promulgates apostles rite" using communication citation by blast
  have roles: "promulgates apostles rite \<and> institutes christ rite"
    by (rule apostolic_promulgation_of_christs_institution_is_compatible_with_lombards_attribution_under_the_proposed_reading[where christ=christ and apostles=apostles and rite=rite and promulgates=promulgates and institutes=institutes and sacrament=sacrament, OF publication status lawgiver])
  show ?thesis using citation roles distinctAgents by metis
qed

end
