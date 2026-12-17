theory The_Need_For_Sacramental_Signs_In_Different_Human_States
  imports Institution_Words_And_The_Integrity_Of_The_Sacramental_Sign
begin

lemma the_restriction_of_pauline_bodily_exercise_would_apply_if_the_rite_were_purely_bodily:
  fixes rite :: "'e"
    and merelyBodily necessary :: "'e \<Rightarrow> bool"
  assumes "merelyBodily rite"
    "\<forall> e. merelyBodily e \<longrightarrow> \<not> necessary e"
  shows "\<not> necessary rite"
  using assms by blast

lemma the_rites_spiritual_signification_and_effect_exclude_classifying_its_exercise_as_purely_bodily:
  fixes rite :: "'e"
    and bodily signifiesSpiritual merelyBodily :: "'e \<Rightarrow> bool"
  assumes "bodily rite"
    "signifiesSpiritual rite"
    "\<forall> e. merelyBodily e \<longrightarrow> \<not> signifiesSpiritual e"
  shows "bodily rite \<and> \<not> merelyBodily rite"
  using assms by blast

lemma the_sufficiency_of_grace_would_exclude_sacramental_means_only_if_they_were_independent_supplements_to_grace:
  fixes rite :: "'m"
    and independent necessary :: "'m \<Rightarrow> bool"
  assumes "\<forall> m. independent m \<longrightarrow> \<not> necessary m"
    "independent rite"
  shows "\<not> necessary rite"
  using assms by blast

lemma grace_given_in_a_manner_suited_to_the_recipient_remains_the_cause_of_the_recipients_salvation:
  fixes recipient :: "'p"
    and receivesThroughRite hasGrace saved :: "'p \<Rightarrow> bool"
  assumes "receivesThroughRite recipient"
    "\<forall> p. receivesThroughRite p \<longrightarrow> hasGrace p"
    "\<forall> p. hasGrace p \<longrightarrow> saved p"
  shows "hasGrace recipient \<and> saved recipient"
  using assms by blast

lemma a_cause_sufficient_for_all_would_exclude_a_means_of_application_only_if_every_benefit_were_already_individually_applied:
  fixes available received :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. available p"
    "\<forall> p. available p \<longrightarrow> received p"
  shows "\<forall> p. received p"
  using assms by blast

lemma the_common_sufficiency_of_the_passion_can_be_preserved_in_its_personal_application_by_a_sacrament:
  fixes one other :: "'p"
    and available applied pardoned :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. available p"
    "applied one"
    "\<not> applied other"
    "\<forall> p. available p \<longrightarrow> applied p \<longrightarrow> pardoned p"
    "\<forall> p. pardoned p \<longrightarrow> applied p"
  shows "(pardoned one \<and> available other) \<and> \<not> pardoned other"
  by (rule one_common_origin_can_supply_each_sacramental_application_without_every_person_having_already_received_it[where one=one and other=other and available=available and applied=applied and pardoned=pardoned, OF assms(1-5)])

lemma augustines_account_of_visible_signs_in_a_religious_community_yields_a_condition_on_membership:
  fixes inCommunity joinedBySigns savedInOrder :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. savedInOrder p \<longrightarrow> inCommunity p"
    "\<forall> p. inCommunity p \<longrightarrow> joinedBySigns p"
  shows "\<forall> p. savedInOrder p \<longrightarrow> joinedBySigns p"
  using assms by blast

lemma the_use_of_a_wholesome_sensible_exercise_may_displace_a_harmful_occupation_while_other_bodily_exercises_do_not:
  fixes rite harmful :: "'e"
    and occupies wholesome diverts injures :: "'e \<Rightarrow> bool"
  assumes "occupies rite \<and> wholesome rite"
    "\<forall> e. occupies e \<longrightarrow> wholesome e \<longrightarrow> diverts e"
    "occupies harmful \<and> injures harmful"
    "\<forall> e. injures e \<longrightarrow> \<not> wholesome e"
  shows "(diverts rite \<and> \<not> wholesome harmful) \<and> \<not> (\<forall> e. occupies e \<longrightarrow> wholesome e)"
  by (rule being_occupied_in_a_helpful_work_can_reduce_an_occasion_of_temptation_without_making_every_occupation_helpful[where rite=rite and destructive=harmful and occupies=occupies and wholesome=wholesome and divertsFromEvil=diverts and subverts=injures, OF assms(1-4)])

lemma the_need_of_grace_in_innocence_requires_a_sacrament_only_if_every_reception_of_grace_requires_the_same_means:
  fixes innocence :: "'s"
    and needsGrace needsSign :: "'s \<Rightarrow> bool"
  assumes "needsGrace innocence"
    "\<forall> s. needsGrace s \<longrightarrow> needsSign s"
  shows "needsSign innocence"
  using assms by blast

lemma an_invisible_reception_of_grace_in_innocence_prevents_an_inference_from_every_need_of_grace_to_a_sensible_sign:
  fixes innocence :: "'s"
    and needsGrace needsSensibleSign :: "'s \<Rightarrow> bool"
  assumes "needsGrace innocence"
    "\<not> needsSensibleSign innocence"
  shows "\<not> (\<forall> s. needsGrace s \<longrightarrow> needsSensibleSign s)"
  using assms by blast

lemma the_identity_of_human_nature_before_and_after_the_fall_would_settle_the_need_for_a_sign_if_nature_alone_fixed_that_need:
  fixes before after :: "'s"
    and nature :: "'s \<Rightarrow> 'n"
    and needsSign :: "'s \<Rightarrow> bool"
  assumes "nature before = nature after"
    "needsSign after"
    "\<forall> a b. nature a = nature b \<longrightarrow> (needsSign a \<longleftrightarrow> needsSign b)"
  shows "needsSign before"
  using assms by blast

lemma one_nature_can_be_considered_in_two_states_with_different_dependence_on_outward_signs:
  fixes before after :: "'s"
    and nature :: "'s \<Rightarrow> 'n"
    and depends :: "'s \<Rightarrow> bool"
  assumes "nature before = nature after"
    "\<not> depends before"
    "depends after"
  shows "\<not> (\<forall> a b. nature a = nature b \<longrightarrow> (depends a \<longleftrightarrow> depends b))"
  using assms by blast

lemma the_institution_of_marriage_in_genesis_would_establish_sacramental_necessity_in_innocence_if_its_instituted_aspect_were_unchanging:
  fixes innocence :: "'s"
    and marriage needsSacrament :: "'s \<Rightarrow> bool"
  assumes "marriage innocence"
    "\<forall> s. marriage s \<longrightarrow> needsSacrament s"
  shows "needsSacrament innocence"
  using assms by blast

lemma the_natural_office_of_marriage_in_innocence_and_its_later_remedial_function_need_not_have_the_same_institutional_ground:
  fixes innocence fallen :: "'s"
    and office remedy corruption figures :: "'s \<Rightarrow> bool"
  assumes "office innocence"
    "\<not> corruption innocence"
    "\<forall> s. remedy s \<longrightarrow> corruption s"
    "remedy fallen"
    "figures innocence"
  shows "(office innocence \<and> \<not> remedy innocence \<and> remedy fallen) \<and> figures innocence"
proof -
  have distinction: "office innocence \<and> \<not> remedy innocence \<and> remedy fallen" by (rule an_institution_can_acquire_a_remedial_end_after_its_original_office[where innocence=innocence and fallen=fallen and office=office and remedy=remedy and corruption=corruption, OF assms(1-4)])
  from distinction assms(5) show ?thesis by blast
qed

lemma the_gospel_principle_on_the_physician_excludes_remedial_need_in_an_unwounded_state:
  fixes innocence :: "'s"
    and injured needsRemedy :: "'s \<Rightarrow> bool"
  assumes "\<not> injured innocence"
    "\<forall> s. needsRemedy s \<longrightarrow> injured s"
  shows "\<not> needsRemedy innocence"
  by (rule an_orderly_state_without_an_injury_has_no_need_of_a_remedy_as_remedy[where innocence=innocence and injured=injured and needsHealingSacrament=needsRemedy, OF assms(1,2)])

lemma an_effect_of_the_passion_cannot_precede_it_under_an_exclusively_temporal_model_of_the_cause:
  fixes rite passion :: "'e"
    and earlier efficientEffectOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "earlier rite passion"
    "\<forall> e c. efficientEffectOf e c \<longrightarrow> \<not> earlier e c"
  shows "\<not> efficientEffectOf rite passion"
  using assms by blast

lemma the_passion_can_be_the_future_end_intended_in_the_establishment_of_an_earlier_sign:
  fixes rite passion :: "'e"
    and precedesInTime intendedEnd :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "precedesInTime rite passion"
    "intendedEnd rite passion"
    "\<forall> x y. precedesInTime x y \<longrightarrow> \<not> precedesInTime y x"
  shows "intendedEnd rite passion \<and> \<not> precedesInTime passion rite"
  using assms by blast

lemma uniformity_of_all_relevant_human_conditions_would_make_a_change_in_the_rites_inappropriate_under_a_uniform_fittingness_rule:
  fixes beforeMoses mosaic :: "'s"
    and sameCondition sameRites :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "sameCondition beforeMoses mosaic"
    "\<forall> x y. sameCondition x y \<longrightarrow> sameRites x y"
  shows "sameRites beforeMoses mosaic"
  using assms by blast

lemma a_common_faith_in_the_future_christ_can_accompany_a_change_in_how_explicitly_it_is_professed:
  fixes earlier mosaic :: "'s"
    and objectOfFaith :: "'s \<Rightarrow> 'f"
    and fixedForms :: "'s \<Rightarrow> bool"
  assumes "objectOfFaith earlier = objectOfFaith mosaic"
    "\<not> fixedForms earlier"
    "fixedForms mosaic"
  shows "objectOfFaith earlier = objectOfFaith mosaic \<and> \<not> (\<forall> x y. objectOfFaith x = objectOfFaith y \<longrightarrow> (fixedForms x \<longleftrightarrow> fixedForms y))"
  using assms by blast

lemma melchizedeks_earlier_bread_and_wine_challenge_a_single_scale_of_similarity_to_the_eucharist:
  fixes offering lamb :: "'e"
    and earlier moreLikeInMatter :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "earlier offering lamb"
    "moreLikeInMatter offering lamb"
    "\<forall> a b. moreLikeInMatter a b \<longrightarrow> \<not> moreLikeInMatter b a"
  shows "\<not> (\<forall> a b. earlier a b \<longrightarrow> moreLikeInMatter b a)"
  using assms by blast

lemma melchizedek_can_be_prior_in_the_material_figure_while_the_mosaic_lamb_more_closely_represents_the_passion:
  fixes offering lamb :: "'e"
    and date :: "'e \<Rightarrow> nat"
    and foreshadows mosaic resemblesPassion :: "'e \<Rightarrow> bool"
  assumes "foreshadows offering"
    "mosaic lamb"
    "date offering < date lamb"
    "resemblesPassion lamb"
  shows "(\<exists> r s. foreshadows r \<and> mosaic s \<and> date r < date s) \<and> resemblesPassion lamb"
proof -
  have priority: "\<exists> r s. foreshadows r \<and> mosaic s \<and> date r < date s" by (rule conjunct1[OF the_earlier_figure_of_bread_and_wine_establishes_priority_in_figure[where offering=offering and mosaic=lamb and date=date and foreshadowsEucharist=foreshadows and belongsToMosaicOrder=mosaic, OF assms(1-3)]])
  from priority assms(4) show ?thesis by blast
qed

lemma augustines_prospective_signs_can_give_a_sensible_profession_of_faith_in_christs_future_advent:
  fixes fathers :: "'p"
    and advent :: "'referent"
    and trusts professes :: "'p \<Rightarrow> 'referent \<Rightarrow> bool"
  assumes "trusts fathers advent"
    "\<forall> p referent. trusts p referent \<longrightarrow> professes p referent"
  shows "\<exists> x. trusts fathers x \<and> professes fathers x"
  by (rule faith_in_a_future_savior_can_be_expressed_through_a_prospective_sign[where fathers=fathers and promise=advent and trustsFuture=trusts and signifiesFaithBy=professes, OF assms(1,2)])

lemma if_every_sign_had_only_an_anticipatory_function_its_use_would_cease_with_the_coming_of_its_referent:
  fixes commemorative :: "'r"
    and pertainsAfter stillAType :: "'r \<Rightarrow> bool"
  assumes "pertainsAfter commemorative"
    "\<forall> r. pertainsAfter r \<longrightarrow> \<not> stillAType r"
  shows "\<not> stillAType commemorative"
  using assms by blast

lemma fulfillment_of_an_older_figure_does_not_equate_present_knowledge_through_signs_with_the_final_vision:
  fixes present glory :: "'s"
    and seesThroughSigns seesDirectly :: "'s \<Rightarrow> bool"
  assumes "seesThroughSigns present"
    "\<not> seesDirectly present"
    "seesDirectly glory"
  shows "(seesThroughSigns present \<and> \<not> seesDirectly present) \<and> present \<noteq> glory"
  using assms by metis

lemma pauls_objection_to_servitude_under_elements_would_exclude_new_rites_if_using_an_element_always_implied_such_servitude:
  fixes baptism :: "'r"
    and usesElement servitude :: "'r \<Rightarrow> bool"
  assumes "\<not> servitude baptism"
    "\<forall> r. usesElement r \<longrightarrow> servitude r"
  shows "\<not> usesElement baptism"
  using assms by blast

lemma the_same_presence_of_sensible_matter_does_not_make_the_earlier_and_later_rites_equal_in_efficacy:
  fixes earlier later :: "'r"
    and material givesGrace :: "'r \<Rightarrow> bool"
  assumes "material earlier"
    "material later"
    "\<not> givesGrace earlier"
    "givesGrace later"
  shows "(material earlier \<and> material later) \<and> \<not> (\<forall> x y. material x \<longrightarrow> material y \<longrightarrow> (givesGrace x \<longleftrightarrow> givesGrace y))"
  using assms by blast

lemma different_commanded_rites_would_imply_a_change_of_will_if_the_will_were_identical_to_one_time_independent_command:
  fixes earlier later :: "'s"
    and samePrescription sameWill :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "sameWill earlier later"
    "\<forall> x y. sameWill x y \<longrightarrow> samePrescription x y"
  shows "samePrescription earlier later"
  using assms by blast

lemma a_constant_plan_can_prescribe_different_actions_for_winter_and_summer:
  fixes winter summer :: "'s"
    and first second :: "'a"
    and schedule :: "'s \<Rightarrow> 'a"
  assumes "schedule winter = first"
    "schedule summer = second"
    "first \<noteq> second"
  shows "schedule winter \<noteq> schedule summer \<and> winter \<noteq> summer"
  using assms by metis

lemma augustines_account_of_fulfillment_and_replacement_preserves_the_existence_of_sacraments_after_christ:
  fixes newRite :: "'r"
    and afterChrist instituted :: "'r \<Rightarrow> bool"
  assumes "afterChrist newRite \<and> instituted newRite"
  shows "\<not> (\<forall> r. afterChrist r \<longrightarrow> \<not> instituted r)"
  using assms by blast

end
