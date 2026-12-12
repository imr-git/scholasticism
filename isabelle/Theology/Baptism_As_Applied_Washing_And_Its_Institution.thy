theory Baptism_As_Applied_Washing_And_Its_Institution
  imports Aquinas_TertiaBaptismalRite The_Number_Of_Rites_And_The_Differences_Among_Their_Ends
begin

lemma identifying_the_outward_washing_with_a_permanent_effect_conflicts_with_their_different_durations:
  fixes washing sealGiven :: "'e"
    and persists :: "'e \<Rightarrow> bool"
  assumes "\<not> persists washing"
    "persists sealGiven"
  shows "washing \<noteq> sealGiven"
  using assms by blast

lemma the_two_interior_realities_named_by_damascene_differ_in_their_mode_of_persistence:
  fixes mark gift :: "'e"
    and priesthood subjectPersists indelible :: "'e \<Rightarrow> bool"
  assumes "priesthood mark"
    "subjectPersists mark"
    "\<forall> x. priesthood x \<longrightarrow> subjectPersists x \<longrightarrow> indelible x"
    "\<not> indelible gift"
  shows "indelible mark \<and> mark \<noteq> gift"
  by (rule the_characters_derivation_from_the_eternal_priesthood_assigns_persistence_by_a_different_rule_from_grace[where mark=mark and gift=gift and fromEternalPriesthood=priesthood and subjectPersists=subjectPersists and indelible=indelible, OF assms(1-4)])

lemma hugh_appears_to_exclude_the_washing_if_his_material_definition_is_read_as_strict_identity:
  fixes baptism water washing :: "'e"
  assumes "baptism = water"
    "water \<noteq> washing"
  shows "baptism \<noteq> washing"
  using assms by blast

lemma denomination_from_a_material_cause_permits_hughs_expression_without_identifying_an_act_with_its_matter:
  fixes water washing :: "'e"
    and matterOf givesNameTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "matterOf water washing"
    "\<forall> x y. matterOf x y \<longrightarrow> givesNameTo x y"
    "water \<noteq> washing"
  shows "givesNameTo water washing \<and> \<not> (\<forall> x y. givesNameTo x y \<longrightarrow> x = y)"
  using assms by blast

lemma augustines_word_joined_to_an_element_identifies_the_water_as_the_rite_only_with_a_further_assumption_about_its_subject:
  fixes water :: "'e"
    and namedElement completedIn :: "'e \<Rightarrow> bool"
  assumes "namedElement water"
    "\<forall> x. namedElement x \<longrightarrow> completedIn x"
  shows "completedIn water"
  using assms by blast

lemma the_second_person_in_the_baptismal_words_identifies_the_recipient_to_whom_the_water_is_applied:
  fixes water recipient :: "'e"
    and addressed subjectOfEffect :: "'e \<Rightarrow> bool"
  assumes "addressed recipient"
    "\<forall> x. addressed x \<longrightarrow> subjectOfEffect x"
    "\<not> subjectOfEffect water"
  shows "subjectOfEffect recipient \<and> water \<noteq> recipient"
  using assms by blast

lemma the_parallel_expressions_in_sirach_thirty_four_allow_baptizing_to_designate_a_washing:
  fixes described wash :: "'e"
    and calledBaptized calledWashing :: "'e \<Rightarrow> bool"
  assumes "calledBaptized described"
    "calledWashing wash"
    "described = wash"
  shows "\<exists> e. calledBaptized e \<and> calledWashing e"
  using assms by blast

lemma holding_the_water_fixed_while_the_prescribed_words_vary_locates_the_rite_in_the_application_to_the_person:
  fixes spoken silent :: "'e"
    and liquid :: "'e \<Rightarrow> 'w"
    and washed words sacrament :: "'e \<Rightarrow> bool"
    and appliedToPerson :: "'e \<Rightarrow> bool"
  assumes "liquid spoken = liquid silent"
    "washed spoken \<and> washed silent"
    "words spoken \<and> \<not> words silent"
    "\<forall> x. sacrament x \<longleftrightarrow> washed x \<and> words x"
    "\<forall> x. washed x \<longrightarrow> appliedToPerson x"
  shows "(sacrament spoken \<and> appliedToPerson spoken) \<and> \<not> (\<forall> x y. liquid x = liquid y \<longrightarrow> washed x \<longrightarrow> washed y \<longrightarrow> (sacrament x \<longleftrightarrow> sacrament y))"
proof -
  note pair = the_same_water_can_be_used_in_a_sacramental_washing_and_in_one_without_the_prescribed_words[where spoken=spoken and silent=silent and liquid=liquid and washed=washed and words=words and sacrament=sacrament, OF assms(1-4)]
  from pair assms(2,5) show ?thesis by blast
qed

lemma the_priority_of_the_passion_would_rule_out_earlier_baptism_if_every_sacramental_effect_required_the_passion_to_have_already_occurred:
  fixes jordan :: "'t"
    and operative passionPast :: "'t \<Rightarrow> bool"
  assumes "\<not> passionPast jordan"
    "\<forall> t. operative t \<longrightarrow> passionPast t"
  shows "\<not> operative jordan"
  using assms by blast

lemma a_figure_of_the_passion_can_already_be_efficacious_where_christ_is_the_present_source_of_its_power:
  fixes baptism earlier :: "'r"
    and prefigures receivesPowerFromChrist justifies :: "'r \<Rightarrow> bool"
  assumes "prefigures baptism \<and> receivesPowerFromChrist baptism"
    "\<forall> r. receivesPowerFromChrist r \<longrightarrow> justifies r"
    "prefigures earlier \<and> \<not> justifies earlier"
  shows "(prefigures baptism \<and> justifies baptism) \<and> \<not> (\<forall> r. prefigures r \<longrightarrow> justifies r)"
  using assms by blast

lemma identifying_the_date_of_efficacy_with_the_date_of_the_universal_command_yields_a_post_resurrection_institution:
  fixes jordan commission :: "'t"
    and instituted :: "'t \<Rightarrow> bool"
  assumes "jordan \<noteq> commission"
    "\<forall> t. instituted t \<longrightarrow> t = commission"
  shows "\<not> instituted jordan"
  using assms by blast

lemma early_practice_and_the_later_precept_for_all_nations_can_be_true_of_one_rite:
  fixes before after :: "'t"
    and practiced globallyBinding :: "'t \<Rightarrow> bool"
  assumes "practiced before"
    "\<not> globallyBinding before"
    "globallyBinding after"
  shows "(practiced before \<and> globallyBinding after) \<and> \<not> (\<forall> t. practiced t \<longrightarrow> globallyBinding t)"
  using assms by blast

lemma the_continued_force_of_circumcision_excludes_prior_institution_only_if_institution_immediately_obliges:
  fixes before :: "'t"
    and instituted binds :: "'t \<Rightarrow> bool"
  assumes "\<not> binds before"
    "\<forall> t. instituted t \<longrightarrow> binds t"
  shows "\<not> instituted before"
  using assms by blast

lemma the_future_reference_of_the_words_to_nicodemus_allows_a_present_announcement_of_a_later_obligation:
  fixes conversation future :: "'t"
    and announcedAt bindsAt :: "'t \<Rightarrow> bool"
  assumes "announcedAt conversation"
    "\<not> bindsAt conversation"
    "bindsAt future"
  shows "announcedAt conversation \<and> bindsAt future \<and> conversation \<noteq> future"
  using assms by blast

lemma the_epiphany_sermon_dates_an_effect_of_the_waters_before_the_passion_and_therefore_excludes_an_exclusively_later_institution:
  fixes jordan :: "'t"
    and cleansing instituted afterPassion :: "'t \<Rightarrow> bool"
  assumes "cleansing jordan"
    "\<forall> t. cleansing t \<longrightarrow> instituted t"
    "\<not> afterPassion jordan"
  shows "instituted jordan \<and> \<not> (\<forall> t. instituted t \<longrightarrow> afterPassion t)"
  using assms by blast

lemma the_disciples_earlier_practice_rules_out_a_first_institution_at_the_later_universal_commission:
  fixes judea commission :: "'t"
    and operative instituted binds :: "'t \<Rightarrow> bool"
    and firstAtCommission :: "bool"
  assumes "operative judea"
    "\<forall> t. operative t \<longrightarrow> instituted t"
    "firstAtCommission \<longrightarrow> \<not> instituted judea"
    "\<not> binds judea"
    "binds commission"
  shows "(instituted judea \<and> \<not> firstAtCommission) \<and> (binds commission \<and> \<not> binds judea)"
proof -
  have dating: "instituted judea \<and> \<not> firstAtCommission" by (rule apostolic_baptism_before_the_passion_excludes_first_institution_after_the_resurrection[where judea=judea and operative=operative and instituted=instituted and firstAtCommission=firstAtCommission, OF assms(1-3)])
  from dating assms(4,5) show ?thesis by blast
qed

lemma the_preference_for_fire_depends_on_assigning_active_illumination_to_the_person_being_baptized:
  fixes fire :: "'r"
    and givesLight suitableForActiveIllumination :: "'r \<Rightarrow> bool"
  assumes "givesLight fire"
    "\<forall> x. givesLight x \<longrightarrow> suitableForActiveIllumination x"
  shows "suitableForActiveIllumination fire"
  using assms by blast

lemma receiving_the_light_of_faith_fits_a_transparent_medium_even_when_fire_supplies_light_actively:
  fixes water fire :: "'m"
    and receivesLight activelyGivesLight signifiesReception :: "'m \<Rightarrow> bool"
  assumes "receivesLight water \<and> \<not> activelyGivesLight water"
    "activelyGivesLight fire"
    "\<forall> m. receivesLight m \<longrightarrow> signifiesReception m"
  shows "signifiesReception water \<and> water \<noteq> fire"
  using assms by blast

lemma other_materials_that_can_cleanse_count_against_exclusivity_only_if_cleansing_alone_suffices_for_sacramental_matter:
  fixes oil water :: "'m"
    and cleanses eligible :: "'m \<Rightarrow> bool"
  assumes "cleanses oil"
    "oil \<noteq> water"
    "\<forall> x. cleanses x \<longrightarrow> eligible x"
  shows "\<not> (\<forall> x. eligible x \<longrightarrow> x = water)"
  using assms by blast

lemma local_availability_serves_a_common_need_in_a_way_that_other_cleansing_substances_may_fail_to_serve:
  fixes place :: "'p"
    and water wine :: "'m"
    and available :: "'p \<Rightarrow> 'm \<Rightarrow> bool"
    and validMatter :: "'m \<Rightarrow> bool"
  assumes "available place water"
    "\<not> available place wine"
    "validMatter water"
    "\<forall> x. validMatter x \<longrightarrow> x = water"
  shows "(\<exists> x. available place x \<and> validMatter x) \<and> water \<noteq> wine \<and> \<not> validMatter wine"
  by (rule the_choice_of_a_common_baptismal_matter_can_avoid_a_barrier_at_a_particular_place[where place=place and water=water and wine=wine and available=available and validMatter=validMatter, OF assms(1-4)])

lemma the_common_origin_at_christs_side_would_make_blood_baptismal_matter_if_origin_alone_determined_its_ritual_use:
  fixes water blood :: "'m"
    and fromSide baptismalMatter :: "'m \<Rightarrow> bool"
  assumes "fromSide water \<and> fromSide blood"
    "baptismalMatter water"
    "\<forall> x y. fromSide x \<longrightarrow> fromSide y \<longrightarrow> baptismalMatter x \<longrightarrow> baptismalMatter y"
  shows "baptismalMatter blood"
  using assms by blast

lemma a_common_source_of_redemption_allows_different_visible_signs_for_washing_and_nourishment:
  fixes water blood :: "'m"
    and derivesPowerFrom :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and signifiesWashing :: "'m \<Rightarrow> bool"
  assumes "derivesPowerFrom water blood"
    "signifiesWashing water"
    "water \<noteq> blood"
  shows "(signifiesWashing water \<and> derivesPowerFrom water blood) \<and> \<not> (\<forall> x y. derivesPowerFrom x y \<longrightarrow> x = y)"
  using assms by blast

lemma the_contiguity_hypothesis_would_exclude_a_font_physically_separate_from_the_jordan:
  fixes font :: "'m"
    and contiguous eligible :: "'m \<Rightarrow> bool"
  assumes "\<not> contiguous font"
    "\<forall> w. eligible w \<longrightarrow> contiguous w"
  shows "\<not> eligible font"
  using assms by blast

lemma common_membership_in_the_kind_water_reaches_a_separate_font_without_requiring_local_continuity_with_the_jordan:
  fixes font :: "'m"
    and waterKind connected eligible :: "'m \<Rightarrow> bool"
  assumes "waterKind font \<and> \<not> connected font"
    "\<forall> m. waterKind m \<longrightarrow> eligible m"
  shows "eligible font \<and> \<not> (\<forall> m. eligible m \<longrightarrow> connected m)"
  using assms by blast

lemma a_customary_blessing_entails_a_restriction_on_matter_only_if_every_feature_of_solemn_celebration_is_required_for_validity:
  fixes solemn blessed valid :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. solemn r \<longrightarrow> blessed r"
    "\<forall> r. valid r \<longrightarrow> solemn r"
  shows "\<forall> r. valid r \<longrightarrow> blessed r"
  using assms by blast

lemma the_possibility_of_baptism_without_a_solemn_blessing_separates_material_fitness_from_ceremonial_ornament:
  fixes plain :: "'r"
    and water words valid blessed :: "'r \<Rightarrow> bool"
  assumes "water plain"
    "words plain"
    "\<not> blessed plain"
    "\<forall> r. water r \<longrightarrow> words r \<longrightarrow> valid r"
  shows "valid plain \<and> \<not> (\<forall> r. valid r \<longrightarrow> blessed r)"
  by (rule the_absence_of_baptismal_ornament_does_not_entail_the_absence_of_baptism[where plain=plain and water=water and words=words and valid=valid and ornament=blessed, OF assms(1-4)])

lemma john_three_names_water_and_the_spirit_together_in_the_account_of_birth_from_above:
  fixes enters rebornOfWaterAndSpirit :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<forall> p. enters p \<longrightarrow> rebornOfWaterAndSpirit p"
    "\<not> rebornOfWaterAndSpirit person"
  shows "\<not> enters person"
  using assms by blast

end
