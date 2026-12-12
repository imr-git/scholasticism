theory The_Institutor_The_Minister_And_The_Two_Modes_Of_Christs_Power
  imports Lombard_Fraction_Sacrifice_And_Minister_Arguments Aquinas_Baptismal_Causality The_Subject_Persistence_And_Extent_Of_Character
begin

lemma the_objection_identifies_the_dionysian_office_of_cleansing_with_causing_the_interior_effect:
  fixes minister :: "'p"
    and calledPurifying infuses :: "'p \<Rightarrow> bool"
  assumes "calledPurifying minister"
    "\<forall> x. calledPurifying x \<longrightarrow> infuses x"
  shows "infuses minister"
  using assms by blast

lemma preparation_for_reception_and_administration_of_a_sign_assign_real_acts_to_a_deacon_and_priest:
  fixes deacon priest :: "'p"
    and prepares administers purifies illuminates :: "'p \<Rightarrow> bool"
  assumes "prepares deacon"
    "administers priest"
    "\<forall> p. prepares p \<longrightarrow> purifies p"
    "\<forall> p. administers p \<longrightarrow> illuminates p"
  shows "purifies deacon \<and> illuminates priest"
  using assms by blast

lemma a_difference_in_the_acceptability_of_two_personal_prayers_would_affect_the_rite_if_it_wholly_measured_its_effect:
  fixes first second :: "'r"
    and merit :: "'r \<Rightarrow> 'm"
    and effect :: "'r \<Rightarrow> 'e"
  assumes "merit first \<noteq> merit second"
    "\<forall> x y. effect x = effect y \<longrightarrow> merit x = merit y"
  shows "effect first \<noteq> effect second"
  using assms by blast

lemma equal_sacramental_effects_can_accompany_unequal_merit_of_the_ministers_whose_prayers_are_offered:
  fixes a b :: "'a"
    and spirit :: "'p"
    and source minister :: "'a \<Rightarrow> 'p"
    and merit :: "'p \<Rightarrow> 'm"
    and sanctity :: "'a \<Rightarrow> 'q"
    and sacredPower :: "'p \<Rightarrow> 'q"
  assumes "source a = spirit"
    "source b = spirit"
    "\<forall> x. sanctity x = sacredPower (source x)"
    "merit (minister a) \<noteq> merit (minister b)"
  shows "sanctity a = sanctity b \<and> \<not> (\<forall> x y. sanctity x = sanctity y \<longrightarrow> merit (minister x) = merit (minister y))"
  by (rule unequal_ministerial_merit_cannot_measure_the_sanctity_of_each_rite_whose_principal_is_the_same_spirit[where a=a and b=b and spirit=spirit and source=source and minister=minister and merit=merit and sanctity=sanctity and sacredPower=sacredPower, OF assms(1-4)])

lemma greater_dignity_would_transfer_a_role_in_the_effect_if_that_role_were_monotone_in_dignity:
  fixes water minister :: "'e"
    and ranksAbove :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and contributes :: "'e \<Rightarrow> bool"
  assumes "contributes water"
    "ranksAbove minister water"
    "\<forall> x y. ranksAbove x y \<longrightarrow> contributes y \<longrightarrow> contributes x"
  shows "contributes minister"
  using assms by blast

lemma the_personal_minister_and_the_inanimate_sign_can_share_one_principal_without_becoming_one_instrument:
  fixes minister rite :: "'i"
    and god :: "'p"
    and actsThrough :: "'p \<Rightarrow> 'i \<Rightarrow> bool"
    and instrumentOf :: "'i \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "actsThrough god minister"
    "actsThrough god rite"
    "\<forall> a i. actsThrough a i \<longrightarrow> instrumentOf i a"
    "minister \<noteq> rite"
  shows "(instrumentOf minister god \<and> instrumentOf rite god) \<and> \<not> (\<forall> i j. instrumentOf i god \<longrightarrow> instrumentOf j god \<longrightarrow> i = j)"
  by (rule different_ministerial_instruments_can_depend_on_one_principal_authority[where minister=minister and rite=rite and god=god and actsThrough=actsThrough and instrumentOf=instrumentOf, OF assms(1-4)])

lemma pauls_identification_of_the_justifier_excludes_a_created_principal_under_the_premise_that_grace_exceeds_created_power:
  fixes god minister :: "'p"
    and created sufficient principal :: "'p \<Rightarrow> bool"
  assumes "\<forall> a. a = god \<or> created a"
    "\<forall> a. principal a \<longrightarrow> sufficient a"
    "\<forall> a. created a \<longrightarrow> \<not> sufficient a"
    "minister \<noteq> god"
  shows "\<not> principal minister"
proof
  assume claim: "principal minister"
  have same: "minister = god"
  proof (rule principal_cause_of_grace_is_god[where god=god and created=created and within_own_power=sufficient and principal=principal])
    show "\<And>a. a = god \<or> created a" using assms(1) by blast
    show "\<And>a. principal a \<Longrightarrow> sufficient a" using assms(2) by blast
    show "\<And>a. created a \<Longrightarrow> \<not> sufficient a" using assms(3) by blast
    show "principal minister" by (rule claim)
  qed
  from assms(4) same show False by contradiction
qed

lemma identifying_divine_institution_with_explicit_scriptural_mention_would_exclude_an_unrecorded_practice:
  fixes practice :: "'r"
    and explicitInScripture instituted :: "'r \<Rightarrow> bool"
  assumes "\<not> explicitInScripture practice"
    "\<forall> r. instituted r \<longrightarrow> explicitInScripture r"
  shows "\<not> instituted practice"
  using assms by blast

lemma oral_apostolic_transmission_and_later_solemnities_answer_distinct_parts_of_the_scriptural_objection:
  fixes essentialRite solemnity :: "'r"
    and essential traditional expresslyWritten :: "'r \<Rightarrow> bool"
  assumes "essential essentialRite \<and> traditional essentialRite"
    "\<not> expresslyWritten essentialRite"
    "\<not> essential solemnity"
  shows "(traditional essentialRite \<and> essentialRite \<noteq> solemnity) \<and> \<not> (\<forall> r. essential r \<longrightarrow> expresslyWritten r)"
  using assms by metis

lemma the_general_goodness_of_created_signs_would_obviate_institution_only_if_approval_fixed_the_same_use_for_all:
  fixes first second :: "'e"
    and approved appointed :: "'e \<Rightarrow> bool"
  assumes "approved first \<and> approved second"
    "appointed first"
    "\<forall> x y. approved x \<longrightarrow> approved y \<longrightarrow> (appointed x \<longleftrightarrow> appointed y)"
  shows "appointed second"
  using assms by blast

lemma an_aptitude_to_signify_is_compatible_with_a_particular_divine_choice_among_suitable_materials:
  fixes chosen other :: "'e"
    and suitable appointed :: "'e \<Rightarrow> bool"
  assumes "suitable chosen \<and> suitable other"
    "appointed chosen \<and> \<not> appointed other"
  shows "appointed chosen \<and> \<not> (\<forall> e. suitable e \<longrightarrow> appointed e)"
  using assms by blast

lemma acting_in_christs_person_would_imply_instituting_a_new_rite_only_if_the_delegation_extended_to_that_act:
  fixes apostle :: "'p"
    and forgivesAsDeputy mayInstitute :: "'p \<Rightarrow> bool"
  assumes "forgivesAsDeputy apostle"
    "\<forall> p. forgivesAsDeputy p \<longrightarrow> mayInstitute p"
  shows "mayInstitute apostle"
  using assms by blast

lemma governance_of_a_founded_church_does_not_itself_entail_authority_to_replace_one_of_its_foundations:
  fixes apostle :: "'p"
    and governs mayReplaceFaith mayInstituteRite :: "'p \<Rightarrow> bool"
  assumes "governs apostle"
    "\<not> mayReplaceFaith apostle"
    "\<forall> p. mayInstituteRite p \<longrightarrow> mayReplaceFaith p"
  shows "governs apostle \<and> \<not> mayInstituteRite apostle"
  using assms by blast

lemma the_author_of_the_power_provides_the_criterion_for_institution_of_an_efficacious_sign:
  fixes god alleged :: "'e"
    and institutes givesPower :: "'e \<Rightarrow> bool"
  assumes "alleged \<noteq> god"
    "\<forall> x. institutes x \<longrightarrow> givesPower x"
    "\<forall> x. givesPower x \<longrightarrow> x = god"
  shows "\<not> institutes alleged"
proof
  assume claim: "institutes alleged"
  have same: "alleged = god" by (rule the_institutor_of_an_efficacious_sign_must_supply_its_instrumental_power[where god=god and alleged=alleged and institutesSacrament=institutes and sourceOfItsPower=givesPower, OF claim assms(2,3)])
  from same assms(1) show False by contradiction
qed

lemma johns_visible_descent_identifies_one_person_as_the_giver_of_the_spirit_without_deciding_by_which_nature_he_gives:
  fixes christ :: "'p"
    and receivesVisibleSpirit baptizesInSpirit :: "'p \<Rightarrow> bool"
  assumes "receivesVisibleSpirit christ"
    "\<forall> p. receivesVisibleSpirit p \<longrightarrow> baptizesInSpirit p"
  shows "\<exists> p. receivesVisibleSpirit p \<and> baptizesInSpirit p"
  using assms by blast

lemma the_son_of_mans_forgiveness_falls_within_the_class_of_interior_sacramental_effects:
  fixes christ :: "'p"
    and remission :: "'e"
    and accomplishes :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and inward :: "'e \<Rightarrow> bool"
  assumes "accomplishes christ remission"
    "inward remission"
  shows "\<exists> e. inward e \<and> accomplishes christ e"
  using assms by blast

lemma identifying_the_institutor_as_principal_locates_authority_in_the_one_person_who_institutes:
  fixes christ :: "'p"
    and institutes principalSubject :: "'p \<Rightarrow> bool"
  assumes "institutes christ"
    "\<forall> p. institutes p \<longrightarrow> principalSubject p"
  shows "principalSubject christ"
  using assms by blast

lemma the_remission_in_luke_seven_exhibits_a_sacramental_effect_given_without_the_exterior_rite:
  fixes woman :: "'p"
    and remitted receivedRite :: "'p \<Rightarrow> bool"
  assumes "remitted woman"
    "\<not> receivedRite woman"
  shows "\<not> (\<forall> p. remitted p \<longrightarrow> receivedRite p)"
  using assms by blast

lemma pauls_questions_rule_out_the_apostles_name_and_cross_as_sources_of_the_baptism_he_ministers:
  fixes paul :: "'p"
    and administers crucifiedFor inWhoseName :: "'p \<Rightarrow> bool"
  assumes "administers paul"
    "\<not> crucifiedFor paul \<and> \<not> inWhoseName paul"
  shows "administers paul \<and> \<not> (crucifiedFor paul \<or> inWhoseName paul)"
  using assms by blast

lemma the_divine_power_named_in_the_counterauthority_specifies_principal_agency_while_leaving_the_human_instrumental_attribution_open:
  fixes human :: "'n"
    and divineNature hasDivinePower :: "'n \<Rightarrow> bool"
  assumes "\<not> divineNature human"
    "\<forall> n. hasDivinePower n \<longrightarrow> divineNature n"
  shows "\<not> hasDivinePower human"
  using assms by blast

lemma the_single_reply_accepts_both_lines_of_argument_by_qualifying_the_modes_of_action:
  fixes christ :: "'p"
    and humanity divinity :: "'n"
    and principallyActs instrumentallyActs :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "principallyActs christ divinity"
    "instrumentallyActs christ humanity"
  shows "\<exists> p. principallyActs p divinity \<and> instrumentallyActs p humanity"
  by (rule the_same_person_has_principal_authority_and_instrumental_efficacy_in_different_respects[where christ=christ and humanity=humanity and divinity=divinity and principallyActs=principallyActs and instrumentallyActs=instrumentallyActs, OF assms(1,2)])

end
