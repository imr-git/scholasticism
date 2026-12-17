theory Aquinas_SupplementAnointing
  imports Aquinas_SupplementCommunion
begin

lemma a_public_example_can_encourage_repentance_after_a_public_fault:
  fixes penance :: "'e"
    and publiclyRecognized offersExample encouragesHope :: "'e \<Rightarrow> bool"
  assumes "publiclyRecognized penance"
      "(\<forall> p. publiclyRecognized p \<longrightarrow> offersExample p)"
      "(\<forall> p. offersExample p \<longrightarrow> encouragesHope p)"
  shows "encouragesHope penance"
  using assms by blast

lemma nonrepetition_of_a_profession_leaves_renewed_repentance_possible:
  fixes relapsed :: "'e"
    and onceProfessed mayRepeatSolemn mayRepent :: "'e \<Rightarrow> bool"
  assumes "onceProfessed relapsed"
      "(\<forall> x. onceProfessed x \<longrightarrow> \<not> mayRepeatSolemn x)"
      "mayRepent relapsed"
  shows "mayRepent relapsed \<and> \<not> mayRepeatSolemn relapsed"
  using assms by blast

lemma a_public_pilgrimage_tests_the_converse_of_the_solemnity_rule:
  fixes pilgrimage :: "'e"
    and publicRite solemn :: "'e \<Rightarrow> bool"
  assumes "publicRite pilgrimage"
      "\<not> solemn pilgrimage"
      "(\<forall> x. solemn x \<longrightarrow> publicRite x)"
  shows "((\<forall> x. solemn x \<longrightarrow> publicRite x)) \<and> \<not> ((\<forall> x. publicRite x \<longrightarrow> solemn x))"
  using assms by blast

lemma a_rite_directed_to_the_principal_healing_is_classed_as_a_sacrament:
  fixes anointing :: "'e"
    and reachesHealing ancillary sacrament :: "'e \<Rightarrow> bool"
  assumes "reachesHealing anointing"
      "\<not> ancillary anointing"
      "(\<forall> r. reachesHealing r \<longrightarrow> \<not> ancillary r \<longrightarrow> sacrament r)"
  shows "sacrament anointing"
  using assms by blast

lemma plural_anointings_can_complete_one_sacramental_sign:
  fixes first second :: "'e"
    and rite :: "'f"
    and belongsTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and distinctAction :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and completesTogether :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "belongsTo first rite \<and> belongsTo second rite"
      "distinctAction first second"
      "(\<forall> x y r. belongsTo x r \<longrightarrow> belongsTo y r \<longrightarrow> distinctAction x y \<longrightarrow> completesTogether x y r)"
  shows "completesTogether first second rite"
  using assms by blast

lemma apostolic_promulgation_is_consistent_with_institution_by_christ:
  fixes christ apostles :: "'e"
    and oilRite :: "'f"
    and promulgates institutes :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sacrament :: "'f \<Rightarrow> bool"
  assumes "promulgates apostles oilRite"
      "sacrament oilRite"
      "(\<forall> s. sacrament s \<longrightarrow> institutes christ s)"
  shows "institutes christ oilRite \<and> promulgates apostles oilRite"
  using assms by blast

lemma the_properties_of_oil_fit_the_sign_of_consoling_spiritual_healing:
  fixes oil :: "'e"
    and soothing penetrating suitablySignifies :: "'e \<Rightarrow> bool"
  assumes "soothing oil"
      "penetrating oil"
      "(\<forall> x. soothing x \<longrightarrow> penetrating x \<longrightarrow> suitablySignifies x)"
  shows "suitablySignifies oil"
  using assms by blast

lemma the_natural_property_of_oil_does_not_itself_confer_the_sacramental_effect:
  fixes oil :: "'e"
    and ordinaryOil naturalSuffices needsSanctification therapeuticSign :: "'e \<Rightarrow> bool"
  assumes "ordinaryOil oil"
      "therapeuticSign oil"
      "(\<forall> x. ordinaryOil x \<longrightarrow> \<not> naturalSuffices x)"
      "(\<forall> x. therapeuticSign x \<longrightarrow> \<not> naturalSuffices x \<longrightarrow> needsSanctification x)"
  shows "needsSanctification oil"
  using assms by blast

lemma consecrating_the_matter_and_administering_the_rite_can_be_distinct_offices:
  fixes bishop priest :: "'e"
    and oil :: "'f"
    and consecrates administers :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and higherOrdinaryMinister :: "'e \<Rightarrow> bool"
  assumes "consecrates bishop oil"
      "administers priest oil"
      "(\<forall> x f. consecrates x f \<longrightarrow> higherOrdinaryMinister x)"
      "\<not> higherOrdinaryMinister priest"
  shows "consecrates bishop oil \<and> administers priest oil \<and> \<not> consecrates priest oil"
  using assms by blast

lemma an_underdetermined_material_sign_requires_a_determining_form:
  fixes oil :: "'e"
    and openToManyMeanings definiteSign hasWords :: "'e \<Rightarrow> bool"
  assumes "openToManyMeanings oil"
      "definiteSign oil"
      "(\<forall> x. openToManyMeanings x \<longrightarrow> definiteSign x \<longrightarrow> hasWords x)"
  shows "hasWords oil"
  using assms by blast

lemma a_petition_can_be_fitting_when_no_unconditional_result_is_pronounced:
  fixes anointing :: "'e"
    and entrustedToGod petitions unconditionalResult indicativeForm :: "'e \<Rightarrow> bool"
  assumes "entrustedToGod anointing"
      "(\<forall> r. entrustedToGod r \<longrightarrow> petitions r)"
      "\<not> unconditionalResult anointing"
      "(\<forall> r. indicativeForm r \<longrightarrow> unconditionalResult r)"
  shows "petitions anointing \<and> \<not> indicativeForm anointing"
  using assms by blast

lemma the_prayer_names_the_sign_source_and_effect:
  fixes prayer :: "'e"
    and oil mercy remission :: "'f"
    and mentions :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and adequate :: "'e \<Rightarrow> bool"
  assumes "mentions prayer oil"
      "mentions prayer mercy"
      "mentions prayer remission"
      "(\<forall> p. mentions p oil \<longrightarrow> mentions p mercy \<longrightarrow> mentions p remission \<longrightarrow> adequate p)"
  shows "adequate prayer"
  using assms by blast

lemma the_principal_effect_of_a_medicinal_sign_is_healing_of_weakness:
  fixes anointing :: "'e"
    and signifiesRemedy targetsWeakness addressesRemnants :: "'e \<Rightarrow> bool"
  assumes "signifiesRemedy anointing"
      "(\<forall> r. signifiesRemedy r \<longrightarrow> targetsWeakness r)"
      "(\<forall> r. targetsWeakness r \<longrightarrow> addressesRemnants r)"
  shows "addressesRemnants anointing"
  using assms by blast

lemma a_secondary_bodily_effect_is_conditioned_by_the_principal_spiritual_end:
  fixes patient :: "'e"
    and restoredBodily furthersSpiritualEnd :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. restoredBodily x \<longrightarrow> furthersSpiritualEnd x)"
      "\<not> furthersSpiritualEnd patient"
  shows "\<not> restoredBodily patient"
  using assms by blast

lemma a_purely_remedial_rite_does_not_imprint_a_character:
  fixes anointing :: "'e"
    and deputesToOffice imprintsCharacter :: "'e \<Rightarrow> bool"
  assumes "\<not> deputesToOffice anointing"
      "(\<forall> r. imprintsCharacter r \<longrightarrow> deputesToOffice r)"
  shows "\<not> imprintsCharacter anointing"
  using assms by blast

lemma an_exception_for_baptism_does_not_create_a_general_lay_ministry:
  fixes person :: "'e"
    and lay mayBaptizeInNecessity ordinaryAnointingMinister :: "'e \<Rightarrow> bool"
  assumes "lay person \<and> mayBaptizeInNecessity person"
      "(\<forall> x. ordinaryAnointingMinister x \<longrightarrow> \<not> lay x)"
  shows "mayBaptizeInNecessity person \<and> \<not> ordinaryAnointingMinister person"
  using assms by blast

lemma the_dionysian_deacon_has_no_ordinary_illuminative_ministry:
  fixes deacon :: "'e"
    and confersAnointing illuminative purgativeOnly :: "'e \<Rightarrow> bool"
  assumes "purgativeOnly deacon"
      "(\<forall> x. purgativeOnly x \<longrightarrow> \<not> illuminative x)"
      "(\<forall> x. confersAnointing x \<longrightarrow> illuminative x)"
  shows "\<not> confersAnointing deacon"
  using assms by blast

lemma anointing_does_not_introduce_a_higher_state_reserved_to_bishops:
  fixes rite :: "'e"
    and introducesRank reservedToBishop deliverableByPriest :: "'e \<Rightarrow> bool"
  assumes "\<not> introducesRank rite"
      "(\<forall> r. reservedToBishop r \<longrightarrow> introducesRank r)"
      "(\<forall> r. \<not> reservedToBishop r \<longrightarrow> deliverableByPriest r)"
  shows "deliverableByPriest rite"
  using assms by blast

lemma the_sign_of_cure_calls_for_a_recipient_to_whom_a_remedy_applies:
  fixes healthyPerson :: "'e"
    and needsBodilyRemedy properRecipient :: "'e \<Rightarrow> bool"
  assumes "\<not> needsBodilyRemedy healthyPerson"
      "(\<forall> x. properRecipient x \<longrightarrow> needsBodilyRemedy x)"
  shows "\<not> properRecipient healthyPerson"
  using assms by blast

lemma the_historical_final_remedy_is_ordered_to_a_particular_stage_of_illness:
  fixes person :: "'e"
    and ill inDanger atDeparture applicable :: "'e \<Rightarrow> bool"
  assumes "ill person"
      "\<not> inDanger person"
      "(\<forall> x. applicable x \<longrightarrow> atDeparture x)"
      "(\<forall> x. atDeparture x \<longrightarrow> inDanger x)"
  shows "ill person \<and> \<not> applicable person"
  using assms by blast

lemma a_lucid_interval_changes_the_capacity_to_receive_devoutly:
  fixes person :: "'e"
    and interval :: "'f"
    and recognizes devoutlyReceives eligible :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "recognizes person interval"
      "devoutlyReceives person interval"
      "(\<forall> x t. recognizes x t \<longrightarrow> devoutlyReceives x t \<longrightarrow> eligible x t)"
  shows "eligible person interval"
  using assms by blast

lemma the_articles_requirement_of_actual_devotion_limits_its_case_of_childhood:
  fixes child :: "'e"
    and currentlyDevout eligible :: "'e \<Rightarrow> bool"
  assumes "\<not> currentlyDevout child"
      "(\<forall> x. eligible x \<longrightarrow> currentlyDevout x)"
  shows "\<not> eligible child"
  using assms by blast

lemma a_localized_root_of_the_disorder_does_not_require_whole_body_application:
  fixes affected unrelated :: "'e"
    and rootSite requiresAnointing :: "'e \<Rightarrow> bool"
  assumes "rootSite affected"
      "\<not> rootSite unrelated"
      "(\<forall> p. requiresAnointing p \<longleftrightarrow> rootSite p)"
  shows "requiresAnointing affected \<and> \<not> requiresAnointing unrelated"
  using assms by blast

lemma the_senses_have_a_prior_role_among_the_principles_of_action:
  fixes sensory motive :: "'e"
    and cognitiveRoot secondaryPrinciple universallyAnointed :: "'e \<Rightarrow> bool"
  assumes "cognitiveRoot sensory"
      "secondaryPrinciple motive"
      "(\<forall> p. cognitiveRoot p \<longrightarrow> universallyAnointed p)"
  shows "universallyAnointed sensory \<and> secondaryPrinciple motive"
  using assms by blast

lemma loss_of_a_member_does_not_remove_the_entire_inward_capacity:
  fixes patient :: "'e"
    and hasMember retainsPowerInRoot inwardActPossible :: "'e \<Rightarrow> bool"
  assumes "\<not> hasMember patient"
      "retainsPowerInRoot patient"
      "(\<forall> x. retainsPowerInRoot x \<longrightarrow> inwardActPossible x)"
  shows "\<not> hasMember patient \<and> inwardActPossible patient"
  using assms by blast

lemma a_recoverable_lost_effect_allows_repetition_without_denial_of_first_efficacy:
  fixes anointing :: "'e"
    and onceEffective effectCanBeLost repeatable :: "'e \<Rightarrow> bool"
  assumes "onceEffective anointing"
      "effectCanBeLost anointing"
      "(\<forall> r. onceEffective r \<longrightarrow> effectCanBeLost r \<longrightarrow> repeatable r)"
  shows "onceEffective anointing \<and> repeatable anointing"
  using assms by blast

lemma one_long_illness_can_contain_a_further_episode_of_danger:
  fixes first later :: "'e"
    and illnessAt :: "'e \<Rightarrow> 'f"
    and dangerEpisode :: "'e \<Rightarrow> 'e"
    and repeatableAt :: "'e \<Rightarrow> bool"
  assumes "illnessAt first = illnessAt later"
      "dangerEpisode first \<noteq> dangerEpisode later"
      "(\<forall> t. illnessAt first = illnessAt t \<longrightarrow> dangerEpisode first \<noteq> dangerEpisode t \<longrightarrow> repeatableAt t)"
  shows "illnessAt first = illnessAt later \<and> repeatableAt later"
  using assms by blast

end
