theory Solemnity_And_The_Causes_Of_The_Baptismal_Effect
  imports One_Washing_Its_Modes_And_Its_Nonrepetition
begin

lemma the_epiphany_anniversary_would_determine_solemn_celebration_if_the_date_of_material_consecration_alone_fixed_its_date:
  fixes epiphany :: "'d"
    and marksJordan solemnDay :: "'d \<Rightarrow> bool"
  assumes "marksJordan epiphany"
    "\<forall> d. marksJordan d \<longrightarrow> solemnDay d"
  shows "solemnDay epiphany"
  using assms by blast

lemma the_paschal_and_pentecostal_vigils_can_both_fit_from_the_two_sources_of_baptismal_efficacy:
  fixes pascha pentecost :: "'d"
    and marksPassion marksSpirit fitting :: "'d \<Rightarrow> bool"
  assumes "marksPassion pascha"
    "marksSpirit pentecost"
    "\<forall> d. marksPassion d \<or> marksSpirit d \<longrightarrow> fitting d"
  shows "fitting pascha \<and> fitting pentecost"
  using assms by blast

lemma anointing_would_introduce_a_second_constitutive_material_if_every_substance_used_in_a_solemn_rite_were_essential:
  fixes water oil :: "'m"
    and used constitutive :: "'m \<Rightarrow> bool"
  assumes "used water \<and> used oil"
    "\<forall> m. used m \<longrightarrow> constitutive m"
    "water \<noteq> oil"
  shows "constitutive water \<and> constitutive oil \<and> water \<noteq> oil"
  using assms by blast

lemma oil_can_signify_an_effect_or_disposition_without_being_a_second_essential_material:
  fixes water oil :: "'m"
    and signifies essential :: "'m \<Rightarrow> bool"
  assumes "essential water"
    "signifies oil \<and> \<not> essential oil"
  shows "water \<noteq> oil \<and> \<not> (\<forall> x. signifies x \<longrightarrow> essential x)"
  using assms by blast

lemma equality_in_christ_would_exclude_the_white_garment_only_if_its_role_were_to_confer_an_unequal_standing:
  fixes garment :: "'m"
    and establishesRank appropriate :: "'m \<Rightarrow> bool"
  assumes "\<not> establishesRank garment"
    "\<forall> g. appropriate g \<longrightarrow> establishesRank g"
  shows "\<not> appropriate garment"
  using assms by blast

lemma the_white_garment_can_signify_a_common_hope_and_duty_without_restricting_what_a_baptized_person_may_wear:
  fixes recipient :: "'p"
    and receivesGarment permitsOther calledToNewLife :: "'p \<Rightarrow> bool"
  assumes "receivesGarment recipient \<and> permitsOther recipient"
    "\<forall> p. receivesGarment p \<longrightarrow> calledToNewLife p"
  shows "calledToNewLife recipient \<and> \<not> (\<forall> p. receivesGarment p \<longrightarrow> \<not> permitsOther p)"
  using assms by blast

lemma being_dispensable_for_validity_would_imply_a_superfluous_observance_only_if_solemnity_had_no_other_end:
  fixes custom :: "'r"
    and essential superfluous :: "'r \<Rightarrow> bool"
  assumes "\<not> essential custom"
    "\<forall> x. essential x \<or> superfluous x"
  shows "superfluous custom"
  using assms by blast

lemma a_solemnity_that_teaches_can_aid_the_good_celebration_of_the_rite_without_being_required_for_its_validity:
  fixes custom :: "'r"
    and instructive essential superfluous :: "'r \<Rightarrow> bool"
  assumes "instructive custom \<and> \<not> essential custom"
    "\<forall> x. instructive x \<longrightarrow> \<not> superfluous x"
  shows "(\<not> essential custom \<and> \<not> superfluous custom) \<and> \<not> (\<forall> x. \<not> essential x \<longrightarrow> superfluous x)"
  using assms by blast

lemma the_contrary_argument_infers_order_in_the_received_observance_from_the_churchs_direction_by_the_spirit:
  fixes practice :: "'r"
    and governedBySpirit disordered :: "'r \<Rightarrow> bool"
  assumes "governedBySpirit practice"
    "\<forall> r. governedBySpirit r \<longrightarrow> \<not> disordered r"
  shows "\<not> disordered practice"
  using assms by blast

lemma the_unity_of_baptism_excludes_three_only_if_all_three_are_counted_as_distinct_sacramental_signs:
  fixes water spirit :: "'m"
    and calledBaptism sacramentalSign :: "'m \<Rightarrow> bool"
  assumes "calledBaptism water \<and> calledBaptism spirit"
    "\<forall> x y. sacramentalSign x \<longrightarrow> sacramentalSign y \<longrightarrow> x = y"
    "\<forall> x. calledBaptism x \<longrightarrow> sacramentalSign x"
  shows "water = spirit"
  using assms by blast

lemma the_one_water_rite_can_depend_on_two_sources_without_becoming_two_rites:
  fixes water :: "'r"
    and passion spirit :: "'c"
    and fromSource :: "'r \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "fromSource water passion \<and> fromSource water spirit"
    "passion \<noteq> spirit"
  shows "\<not> (\<forall> r x y. fromSource r x \<longrightarrow> fromSource r y \<longrightarrow> x = y)"
  using assms by blast

lemma restricting_baptism_to_sacraments_in_the_proper_sense_excludes_a_broader_use_of_the_name_by_effect:
  fixes desire :: "'m"
    and sacrament bearsName :: "'m \<Rightarrow> bool"
  assumes "\<not> sacrament desire"
    "\<forall> x. bearsName x \<longrightarrow> sacrament x"
  shows "\<not> bearsName desire"
  using assms by blast

lemma sharing_the_effect_of_water_baptism_can_ground_the_name_without_conferring_the_status_of_a_sacrament:
  fixes desire :: "'m"
    and sharesEffect outwardSign sacrament :: "'m \<Rightarrow> bool"
  assumes "sharesEffect desire \<and> \<not> outwardSign desire"
    "\<forall> x. sacrament x \<longrightarrow> outwardSign x"
  shows "\<not> sacrament desire \<and> \<not> (\<forall> x. sharesEffect x \<longrightarrow> sacrament x)"
  using assms by blast

lemma the_longer_damascene_list_would_invalidate_the_threefold_division_only_if_both_lists_classified_the_same_things:
  fixes flood :: "'m"
    and calledBaptism withinDivision listed :: "'m \<Rightarrow> bool"
  assumes "calledBaptism flood"
    "\<not> listed flood"
    "\<forall> x. calledBaptism x \<longrightarrow> withinDivision x"
  shows "\<not> (\<forall> x. withinDivision x \<longrightarrow> listed x)"
  using assms by blast

lemma a_figure_of_baptism_can_bear_its_name_even_when_it_falls_outside_the_division_of_modes_that_give_its_effect:
  fixes flood :: "'m"
    and prefigures bearsName givesEffect :: "'m \<Rightarrow> bool"
  assumes "prefigures flood \<and> \<not> givesEffect flood"
    "\<forall> m. prefigures m \<longrightarrow> bearsName m"
  shows "bearsName flood \<and> \<not> (\<forall> m. bearsName m \<longrightarrow> givesEffect m)"
  using assms by blast

lemma the_gloss_on_the_plural_in_hebrews_six_names_three_without_asserting_three_distinct_outward_signs:
  fixes water penance blood :: "'m"
    and glossNames :: "'m \<Rightarrow> bool"
  assumes "glossNames water \<and> glossNames penance \<and> glossNames blood"
    "water \<noteq> blood"
  shows "\<exists> x y. glossNames x \<and> glossNames y \<and> x \<noteq> y"
  using assms by blast

lemma augustines_case_of_conversion_under_necessity_allows_the_effect_of_the_instituted_means_to_be_received_without_water:
  fixes catechumen :: "'p"
    and water willing unable grace :: "'p \<Rightarrow> bool"
    and instituted :: "bool"
  assumes "instituted"
    "willing catechumen"
    "unable catechumen"
    "\<forall> p. willing p \<longrightarrow> unable p \<longrightarrow> grace p"
    "\<forall> p. unable p \<longrightarrow> \<not> water p"
  shows "instituted \<and> \<not> (\<forall> p. grace p \<longrightarrow> water p)"
  by (rule necessity_and_the_desire_for_baptism_instantiate_the_freedom_of_the_giver[where catechumen=catechumen and water=water and willing=willing and unable=unable and grace=grace and instituted=instituted, OF assms(1-5)])

lemma superiority_of_water_baptism_in_imprinting_character_would_decide_every_comparison_only_if_character_were_the_sole_criterion:
  fixes water blood :: "'m"
    and imprints :: "'m \<Rightarrow> bool"
    and superiorByMark :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "imprints water \<and> \<not> imprints blood"
    "\<forall> x y. imprints x \<longrightarrow> \<not> imprints y \<longrightarrow> superiorByMark x y"
  shows "superiorByMark water blood"
  using assms by blast

lemma a_priority_under_the_aspect_of_sacramental_character_does_not_reverse_a_priority_under_the_aspect_of_effect:
  fixes water blood :: "'m"
    and superiorInMark superiorInEffect :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "superiorInMark water blood"
    "superiorInEffect blood water"
    "\<forall> x y. superiorInEffect x y \<longrightarrow> \<not> superiorInEffect y x"
  shows "superiorInMark water blood \<and> \<not> superiorInEffect water blood"
  using assms by blast

lemma the_need_for_charity_and_the_possibility_of_salvation_without_martyrdom_give_a_one_way_condition:
  fixes witness :: "'p"
    and blood charity :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. blood p \<longrightarrow> charity p"
    "charity witness \<and> \<not> blood witness"
  shows "(\<forall> p. blood p \<longrightarrow> charity p) \<and> \<not> (\<forall> p. charity p \<longrightarrow> blood p)"
  using assms by blast

lemma on_aquinass_definition_suffering_without_charity_is_outside_the_class_being_ranked:
  fixes caseGiven :: "'p"
    and suffers charity baptismOfBlood :: "'p \<Rightarrow> bool"
  assumes "suffers caseGiven \<and> \<not> charity caseGiven"
    "\<forall> p. baptismOfBlood p \<longrightarrow> charity p"
  shows "(suffers caseGiven \<and> \<not> baptismOfBlood caseGiven) \<and> \<not> (\<forall> p. suffers p \<longrightarrow> baptismOfBlood p)"
  using assms by blast

lemma the_priority_of_the_spirit_would_rank_the_two_modes_by_exclusive_sources_only_if_each_were_assigned_just_one_source:
  fixes spirit passion :: "'c"
    and desire blood :: "'m"
    and higherCause :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and exclusiveSource :: "'m \<Rightarrow> 'c \<Rightarrow> bool"
    and higherMode :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "higherCause spirit passion"
    "exclusiveSource desire spirit \<and> exclusiveSource blood passion"
    "\<forall> x y a b. exclusiveSource x a \<longrightarrow> exclusiveSource y b \<longrightarrow> higherCause a b \<longrightarrow> higherMode x y"
  shows "higherMode desire blood"
  using assms by blast

lemma the_action_of_both_the_spirit_and_the_passion_in_the_same_mode_blocks_an_exclusive_allocation_of_sources:
  fixes spirit passion :: "'c"
    and blood :: "'m"
    and actsIn :: "'c \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "actsIn spirit blood \<and> actsIn passion blood"
    "spirit \<noteq> passion"
  shows "\<not> (\<forall> c. actsIn c blood \<longrightarrow> c = passion)"
  using assms by blast

lemma gennadiuss_parallel_of_candidate_and_martyr_distinguishes_the_setting_of_profession_while_preserving_its_object:
  fixes candidate martyr :: "'p"
    and priest persecutor :: "'a"
    and professesBefore :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and interlocutor :: "'p \<Rightarrow> 'a"
  assumes "professesBefore candidate priest \<and> professesBefore martyr persecutor"
    "interlocutor candidate = priest \<and> interlocutor martyr = persecutor"
    "priest \<noteq> persecutor"
  shows "(professesBefore candidate priest \<and> professesBefore martyr persecutor) \<and> interlocutor candidate \<noteq> interlocutor martyr"
  using assms by blast

end
