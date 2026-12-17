theory Aquinas_SpiritualMinistry
  imports Aquinas_AngelicGovernance
begin

lemma particular_bodily_powers_fall_under_a_more_universal_order:
  fixes bodilyPower spiritualPower :: "'e"
    and moreUniversal directs :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and tiedToMatter :: "'e \<Rightarrow> bool"
  assumes "tiedToMatter bodilyPower"
      "(\<forall> x. tiedToMatter x \<longrightarrow> moreUniversal spiritualPower x)"
      "(\<forall> x y. moreUniversal x y \<longrightarrow> directs x y)"
  shows "directs spiritualPower bodilyPower"
  using assms by blast

lemma an_angel_cannot_immediately_impress_a_substantial_bodily_form:
  fixes angel god :: "'e"
    and bodilyAgent directlyForms :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. directlyForms x \<longrightarrow> x = god \<or> bodilyAgent x)"
      "angel \<noteq> god"
      "\<not> bodilyAgent angel"
  shows "\<not> directlyForms angel"
  using assms by blast

lemma local_motion_changes_an_extrinsic_term_without_a_new_substantial_form:
  fixes relocation :: "'e"
    and changesPlace requiresIntrinsicForm admissibleToSpirit :: "'e \<Rightarrow> bool"
  assumes "changesPlace relocation"
      "(\<forall> m. changesPlace m \<longrightarrow> \<not> requiresIntrinsicForm m)"
      "(\<forall> m. changesPlace m \<longrightarrow> \<not> requiresIntrinsicForm m \<longrightarrow> admissibleToSpirit m)"
  shows "admissibleToSpirit relocation"
  using assms by blast

lemma what_a_creature_does_by_its_own_power_is_within_created_nature:
  fixes angel :: "'e"
    and wonder :: "'f"
    and performsByOwnPower :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and creature :: "'e \<Rightarrow> bool"
    and withinCreatedOrder strictMiracle :: "'f \<Rightarrow> bool"
  assumes "creature angel"
      "performsByOwnPower angel wonder"
      "(\<forall> x e. creature x \<longrightarrow> performsByOwnPower x e \<longrightarrow> withinCreatedOrder e)"
      "(\<forall> e. strictMiracle e \<longrightarrow> \<not> withinCreatedOrder e)"
  shows "\<not> strictMiracle wonder"
  using assms by blast

lemma human_illumination_requires_a_mode_proportioned_to_human_reception:
  fixes human :: "'e"
    and mystery :: "'f"
    and strengthened :: "'e \<Rightarrow> bool"
    and offeredInSensibleLikeness receives :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "strengthened human"
      "offeredInSensibleLikeness human mystery"
      "(\<forall> x f. strengthened x \<longrightarrow> offeredInSensibleLikeness x f \<longrightarrow> receives x f)"
  shows "receives human mystery"
  using assms by blast

lemma a_stirred_passion_can_be_resisted_by_the_human_will:
  fixes impulse :: "'e"
    and stirred resists obeys :: "'e \<Rightarrow> bool"
  assumes "stirred impulse"
      "resists impulse"
      "(\<forall> p. resists p \<longrightarrow> \<not> obeys p)"
  shows "stirred impulse \<and> \<not> obeys impulse"
  using assms by blast

lemma the_angelic_account_of_imagination_works_through_bodily_movement:
  fixes angel :: "'e"
    and image :: "'f"
    and canMoveMedium canActivateImage :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and dependsOnBodilyMotion :: "'f \<Rightarrow> bool"
  assumes "dependsOnBodilyMotion image"
      "canMoveMedium angel image"
      "(\<forall> x f. dependsOnBodilyMotion f \<longrightarrow> canMoveMedium x f \<longrightarrow> canActivateImage x f)"
  shows "canActivateImage angel image"
  using assms by blast

lemma sense_can_be_affected_by_an_object_or_by_the_organs_condition:
  fixes external internal :: "'e"
    and presentsObject changesOrgan altersSense :: "'e \<Rightarrow> bool"
  assumes "presentsObject external"
      "changesOrgan internal"
      "(\<forall> x. presentsObject x \<longrightarrow> altersSense x)"
      "(\<forall> x. changesOrgan x \<longrightarrow> altersSense x)"
  shows "altersSense external \<and> altersSense internal"
  using assms by blast

lemma the_minister_acts_under_another_and_for_anothers_end:
  fixes angel god :: "'e"
    and charge :: "'f"
    and authorizedBy orderedTo :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and performs :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and ministry :: "'f \<Rightarrow> bool"
  assumes "performs angel charge"
      "authorizedBy charge god"
      "orderedTo charge god"
      "(\<forall> x c. performs x c \<longrightarrow> authorizedBy c god \<longrightarrow> orderedTo c god \<longrightarrow> ministry c)"
  shows "ministry charge"
  using assms by blast

lemma the_highest_ministry_need_not_require_an_angel_of_the_highest_order:
  fixes gabriel :: "'e"
    and annunciation :: "'f"
    and performs :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and archangel highestOrder :: "'e \<Rightarrow> bool"
  assumes "performs gabriel annunciation"
      "archangel gabriel"
      "(\<forall> x. archangel x \<longrightarrow> \<not> highestOrder x)"
  shows "(\<exists> x. performs x annunciation \<and> \<not> highestOrder x)"
  using assms by blast

lemma the_messengers_continuing_vision_is_compatible_with_external_service:
  fixes messenger :: "'e"
    and sent seesGod directlyReceivesSecrets :: "'e \<Rightarrow> bool"
    and ofFirstHierarchy :: "'e \<Rightarrow> bool"
  assumes "sent messenger"
      "(\<forall> x. sent x \<longrightarrow> seesGod x)"
      "\<not> ofFirstHierarchy messenger"
      "(\<forall> x. directlyReceivesSecrets x \<longrightarrow> ofFirstHierarchy x)"
  shows "seesGod messenger \<and> \<not> directlyReceivesSecrets messenger"
  using assms by blast

lemma directing_execution_and_being_sent_to_execute_differ:
  fixes dominion messenger :: "'e"
    and givesOrders executes sentOut :: "'e \<Rightarrow> bool"
  assumes "givesOrders dominion"
      "\<not> executes dominion"
      "executes messenger"
      "(\<forall> x. sentOut x \<longleftrightarrow> executes x)"
  shows "givesOrders dominion \<and> \<not> sentOut dominion \<and> sentOut messenger"
  using assms by blast

lemma variable_practical_judgment_can_call_for_stable_guidance:
  fixes pilgrim :: "'e"
    and liableToErr needsDirection receivesGuard :: "'e \<Rightarrow> bool"
  assumes "liableToErr pilgrim"
      "(\<forall> x. liableToErr x \<longrightarrow> needsDirection x)"
      "(\<forall> x. needsDirection x \<longrightarrow> receivesGuard x)"
  shows "receivesGuard pilgrim"
  using assms by blast

lemma distinct_personal_charges_require_distinct_guardians_on_the_proposed_assignment:
  fixes first second :: "'e"
    and guardianOf :: "'e \<Rightarrow> 'f"
    and personalCharge :: "'f \<Rightarrow> 'e"
  assumes "first \<noteq> second"
      "(\<forall> x. personalCharge (guardianOf x) = x)"
  shows "guardianOf first \<noteq> guardianOf second"
  using assms by metis

lemma guardianship_of_one_person_and_of_a_people_have_different_scope:
  fixes guardian prince :: "'e"
    and individual community :: "'f"
    and charge :: "'e \<Rightarrow> 'f"
  assumes "charge guardian = individual"
      "charge prince = community"
      "individual \<noteq> community"
  shows "guardian \<noteq> prince"
  using assms by metis

lemma the_guardians_office_is_ordered_to_the_wayfarers_journey:
  fixes pilgrim arrived :: "'e"
    and inDanger onWay hasWayfaringGuard :: "'e \<Rightarrow> bool"
  assumes "onWay pilgrim"
      "(\<forall> x. onWay x \<longrightarrow> inDanger x)"
      "(\<forall> x. onWay x \<longrightarrow> inDanger x \<longrightarrow> hasWayfaringGuard x)"
      "\<not> onWay arrived"
      "(\<forall> x. hasWayfaringGuard x \<longrightarrow> onWay x)"
  shows "hasWayfaringGuard pilgrim \<and> \<not> hasWayfaringGuard arrived"
  using assms by blast

lemma a_benefit_attached_to_rational_nature_begins_with_birth:
  fixes newborn :: "'e"
    and rational baptized guarded :: "'e \<Rightarrow> bool"
  assumes "rational newborn"
      "\<not> baptized newborn"
      "(\<forall> x. rational x \<longrightarrow> guarded x)"
  shows "guarded newborn \<and> \<not> baptized newborn"
  using assms by blast

lemma permitting_one_tribulation_is_compatible_with_continuing_guardianship:
  fixes person :: "'e"
    and trial :: "'f"
    and remainsUnderProvidence guarded :: "'e \<Rightarrow> bool"
    and permits blocks :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "remainsUnderProvidence person"
      "(\<forall> x. remainsUnderProvidence x \<longrightarrow> guarded x)"
      "permits person trial"
      "(\<forall> x e. permits x e \<longrightarrow> \<not> blocks x e)"
  shows "guarded person \<and> \<not> blocks person trial"
  using assms by blast

lemma sorrow_would_require_an_event_contrary_to_the_guardians_settled_will:
  fixes permitted :: "'e"
    and contraryToFinalWill mourns underJustice :: "'e \<Rightarrow> bool"
  assumes "underJustice permitted"
      "(\<forall> e. underJustice e \<longrightarrow> \<not> contraryToFinalWill e)"
      "(\<forall> e. mourns e \<longrightarrow> contraryToFinalWill e)"
  shows "\<not> mourns permitted"
  using assms by blast

lemma opposed_petitions_can_share_the_same_ultimate_object_of_will:
  fixes first second :: "'e"
    and ends petition :: "'e \<Rightarrow> 'f"
    and divineJudgment :: "'f"
  assumes "ends first = divineJudgment \<and> ends second = divineJudgment"
      "petition first \<noteq> petition second"
  shows "ends first = ends second \<and> petition first \<noteq> petition second"
  using assms by metis

lemma malice_in_the_assailant_differs_from_the_order_of_permission:
  fixes devil god :: "'e"
    and trial :: "'f"
    and intendsHarm ordersToGood :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and malicious provident :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "intendsHarm devil trial"
      "ordersToGood god trial"
      "(\<forall> x e. intendsHarm x e \<longrightarrow> malicious x e)"
      "(\<forall> x e. ordersToGood x e \<longrightarrow> provident x e)"
  shows "malicious devil trial \<and> provident god trial"
  using assms by blast

lemma a_test_can_disclose_fidelity_to_others_without_new_divine_knowledge:
  fixes god witness :: "'e"
    and fidelity :: "'f"
    and alreadyKnows learns :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and revealsTo :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "alreadyKnows god fidelity"
      "revealsTo god witness fidelity"
      "(\<forall> x y f. revealsTo x y f \<longrightarrow> learns y f)"
      "(\<forall> x f. alreadyKnows x f \<longrightarrow> \<not> learns x f)"
  shows "learns witness fidelity \<and> \<not> learns god fidelity"
  using assms by blast

lemma a_failure_of_free_restraint_can_occur_without_a_fresh_demonic_suggestion:
  fixes episode :: "'e"
    and urgedByDevil disorderedAppetite unrestrained sinful :: "'e \<Rightarrow> bool"
  assumes "disorderedAppetite episode"
      "unrestrained episode"
      "(\<forall> e. disorderedAppetite e \<longrightarrow> unrestrained e \<longrightarrow> sinful e)"
      "\<not> urgedByDevil episode"
  shows "(\<exists> e. sinful e \<and> \<not> urgedByDevil e)"
  using assms by blast

lemma a_real_effect_of_a_demon_can_fall_short_of_miracle:
  fixes demon :: "'e"
    and effect :: "'f"
    and enacts :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and withinCreatedOrder genuine miracle :: "'f \<Rightarrow> bool"
  assumes "enacts demon effect"
      "(\<forall> e. enacts demon e \<longrightarrow> withinCreatedOrder e)"
      "genuine effect"
      "(\<forall> e. miracle e \<longrightarrow> \<not> withinCreatedOrder e)"
  shows "genuine effect \<and> \<not> miracle effect"
  using assms by blast

lemma a_temporary_withdrawal_does_not_rule_out_a_later_return:
  fixes pause returnTime :: "'e"
    and tempts :: "'e \<Rightarrow> bool"
  assumes "\<not> tempts pause"
      "tempts returnTime"
  shows "pause \<noteq> returnTime \<and> \<not> ((\<forall> t. \<not> tempts t))"
  using assms by metis

end
