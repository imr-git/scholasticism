theory Lombard_Repentance_And_Undivided_Conversion_Arguments
  imports Lombard_Fraction_Sacrifice_And_Minister_Arguments
begin

lemma true_repentance_excludes_deliberately_willing_a_grave_fault_at_the_time_of_repenting:
  fixes person :: "'person"
    and repents rejects wills :: "'person \<Rightarrow> 'fault \<Rightarrow> bool"
  assumes purpose: "\<forall>p f. repents p f \<longrightarrow> rejects p f"
    and opposition: "\<forall>p f. rejects p f \<longrightarrow> \<not> wills p f"
  shows "\<forall>f. repents person f \<longrightarrow> \<not> wills person f"
  using assms by metis

lemma a_later_fall_can_interrupt_the_fruit_of_earlier_repentance_without_denoting_initial_pretense:
  fixes conversion relapse :: "'stage"
    and rightPurpose genuine falls fruitfulToEnd :: "'stage \<Rightarrow> bool"
  assumes resolution: "rightPurpose conversion"
    and criterion: "\<forall>t. rightPurpose t \<longrightarrow> genuine t"
    and later: "falls relapse"
    and loss: "\<forall>t. falls t \<longrightarrow> \<not> fruitfulToEnd t"
  shows "genuine conversion \<and> \<not> fruitfulToEnd relapse"
  using assms by metis

lemma two_distinct_pardons_of_david_disprove_an_unqualified_limit_of_one_postbaptismal_pardon:
  fixes earlier later :: "'occasion"
    and pardoned :: "'occasion \<Rightarrow> bool"
  assumes two: "earlier \<noteq> later"
    and firstPardon: "pardoned earlier"
    and secondPardon: "pardoned later"
  shows "\<not> (\<forall>x y. pardoned x \<longrightarrow> pardoned y \<longrightarrow> x = y)"
  using assms by metis

lemma temporal_affliction_is_not_a_universal_bar_to_a_later_judgment:
  fixes hardened :: "'person"
    and afflicted persists stillLiable :: "'person \<Rightarrow> bool"
  assumes presentPain: "afflicted hardened"
    and resistance: "persists hardened"
    and consequence: "\<forall>p. persists p \<longrightarrow> stillLiable p"
  shows "\<not> (\<forall>p. afflicted p \<longrightarrow> \<not> stillLiable p)"
  using assms by metis

lemma voluntary_retention_of_a_grave_fault_precludes_the_integral_repentance_needed_for_pardon:
  fixes person :: "'person"
    and reserved :: "'fault"
    and repents rejects wills :: "'person \<Rightarrow> 'fault \<Rightarrow> bool"
    and whole :: "'person \<Rightarrow> bool"
  assumes retains: "wills person reserved"
    and wholeRule: "\<forall>p f. whole p \<longrightarrow> repents p f"
    and purpose: "\<forall>p f. repents p f \<longrightarrow> rejects p f"
    and opposition: "\<forall>p f. rejects p f \<longrightarrow> \<not> wills p f"
  shows "\<not> whole person"
proof -
  have prior: "\<forall>f. repents person f \<longrightarrow> \<not> wills person f"
    by (rule true_repentance_excludes_deliberately_willing_a_grave_fault_at_the_time_of_repenting[where person=person and repents=repents and rejects=rejects and wills=wills, OF purpose opposition])
  show ?thesis using prior retains wholeRule by blast
qed

lemma outward_almsgiving_can_mitigate_punishment_without_supplying_the_condition_for_eternal_life:
  fixes alms :: "'work"
    and mitigates charity meritsLife :: "'work \<Rightarrow> bool"
  assumes benefit: "mitigates alms"
    and defect: "\<not> charity alms"
    and needed: "\<forall>x. meritsLife x \<longrightarrow> charity x"
  shows "mitigates alms \<and> \<not> meritsLife alms"
  using assms by metis

lemma inability_to_restore_the_identical_loss_differs_from_a_willing_refusal_of_possible_restitution:
  fixes irreparable withheld :: "'case"
    and canRestore restores repents :: "'case \<Rightarrow> bool"
  assumes impossible: "\<not> canRestore irreparable"
    and sorrow: "repents irreparable"
    and possible: "canRestore withheld"
    and refusal: "\<not> restores withheld"
    and condition: "\<forall>x. canRestore x \<longrightarrow> repents x \<longrightarrow> restores x"
  shows "(repents irreparable \<and> \<not> canRestore irreparable) \<and> \<not> repents withheld"
  using assms by metis

lemma a_limit_on_solemn_penance_does_not_limit_gods_pardons_to_one:
  fixes first later :: "'occasion"
    and solemn pardoned :: "'occasion \<Rightarrow> bool"
  assumes different: "first \<noteq> later"
    and initial: "solemn first"
    and onceOnly: "\<forall>item. solemn item \<longrightarrow> item = first"
    and mercy: "pardoned later"
  shows "solemn first \<and> pardoned later \<and> \<not> solemn later \<and> \<not> (\<forall>item. pardoned item \<longrightarrow> solemn item)"
  using assms by metis

lemma deliberately_retaining_a_grave_offense_conflicts_with_the_charity_required_for_pardon_of_another:
  fixes penitent :: "'person"
    and reserved :: "'fault"
    and intendsToPersist pardoned :: "'person \<Rightarrow> 'fault \<Rightarrow> bool"
    and atEnmity hasCharity :: "'person \<Rightarrow> bool"
  assumes retention: "intendsToPersist penitent reserved"
    and opposition: "\<forall>p f. intendsToPersist p f \<longrightarrow> atEnmity p"
    and incompatible: "\<forall>p. atEnmity p \<longrightarrow> \<not> hasCharity p"
    and reconciliation: "\<forall>p f. pardoned p f \<longrightarrow> hasCharity p"
  shows "\<not> hasCharity penitent \<and> (\<forall>f. \<not> pardoned penitent f)"
  using assms by metis

lemma the_baptized_person_who_falls_can_receive_the_second_remedy_without_receiving_a_second_baptism:
  fixes returning :: "'person"
    and christForm valid fallen needsRestoration baptizeAgain canUsePenance :: "'person \<Rightarrow> bool"
  assumes first: "christForm returning"
    and lapse: "fallen returning"
    and validity: "\<forall>p. christForm p \<longrightarrow> valid p"
    and once: "\<forall>p. valid p \<longrightarrow> \<not> baptizeAgain p"
    and loss: "\<forall>p. fallen p \<longrightarrow> needsRestoration p"
    and remedy: "\<forall>p. needsRestoration p \<longrightarrow> canUsePenance p"
  shows "canUsePenance returning \<and> \<not> baptizeAgain returning \<and> \<not> (\<forall>p. canUsePenance p \<longrightarrow> baptizeAgain p)"
proof -
  have base: "valid returning \<and> needsRestoration returning \<and> \<not> baptizeAgain returning"
    by (rule a_valid_rite_precludes_rebaptism_even_where_reconciliation_is_still_required[OF first lapse validity once loss])
  show ?thesis using base remedy by blast
qed

lemma mourning_one_offense_while_deliberately_clinging_to_another_is_a_counterexample_to_a_test_by_tears:
  fixes person :: "'person"
    and lust avarice :: "'fault"
    and mourns wills :: "'person \<Rightarrow> 'fault \<Rightarrow> bool"
    and grave :: "'fault \<Rightarrow> bool"
    and trulyRepents :: "'person \<Rightarrow> bool"
  assumes tears: "mourns person lust"
    and attachment: "wills person avarice"
    and serious: "grave avarice"
    and wholePurpose: "\<forall>p. trulyRepents p \<longrightarrow> (\<forall>f. grave f \<longrightarrow> \<not> wills p f)"
  shows "\<not> trulyRepents person \<and> \<not> (\<forall>p. (\<exists>f. mourns p f) \<longrightarrow> trulyRepents p)"
  using assms by metis

lemma the_rigorist_contrapositive_requires_repentance_to_exclude_every_future_grave_fall:
  fixes earlier later :: "'moment"
    and after :: "'moment \<Rightarrow> 'moment \<Rightarrow> bool"
    and repents fallsGravely :: "'moment \<Rightarrow> bool"
  assumes subsequent: "after later earlier"
    and fall: "fallsGravely later"
    and presentPurpose: "repents earlier"
  shows "(\<not> (\<forall>a. repents a \<longrightarrow> (\<forall>b. after b a \<longrightarrow> \<not> fallsGravely b)) \<and> (\<not> (\<forall>a b. after b a \<longrightarrow> fallsGravely b \<longrightarrow> \<not> repents a)))"
  using assms by metis

lemma almsgiving_toward_reparation_for_a_past_fault_does_not_purchase_permission_for_a_future_fault:
  fixes past future :: "'act"
    and repairedByAlms forgiven grantedLicense permitted :: "'act \<Rightarrow> bool"
  assumes amended: "repairedByAlms past"
    and reparation: "\<forall>a. repairedByAlms a \<longrightarrow> forgiven a"
    and authority: "\<forall>a. permitted a \<longrightarrow> grantedLicense a"
    and noGrant: "\<not> grantedLicense future"
  shows "forgiven past \<and> \<not> permitted future \<and> \<not> (\<forall>a b. forgiven a \<longrightarrow> permitted b)"
  using assms by blast

lemma good_works_once_alive_by_charity_can_revive_after_penance_while_works_born_dead_cannot:
  fixes earlier barren :: "'work"
    and fromCharity wasAlive interrupted revived :: "'work \<Rightarrow> bool"
  assumes charitable: "fromCharity earlier"
    and lifeless: "\<not> fromCharity barren"
    and life: "\<forall>w. wasAlive w \<longleftrightarrow> fromCharity w"
    and lost: "interrupted earlier"
    and renewal: "\<forall>w. wasAlive w \<longrightarrow> interrupted w \<longrightarrow> revived w"
    and necessary: "\<forall>w. revived w \<longrightarrow> wasAlive w"
  shows "revived earlier \<and> \<not> revived barren \<and> earlier \<noteq> barren"
  using assms by metis

lemma the_two_readings_of_lost_pardon_agree_on_present_liability_while_disagreeing_on_reimputation:
  fixes returning fresh :: "'account"
    and pastFaultImputed freshDebt nowLiable formerPardonReal :: "'account \<Rightarrow> bool"
  assumes first: "pastFaultImputed returning"
    and analogy: "formerPardonReal returning"
    and second: "\<not> pastFaultImputed fresh"
    and ingratitude: "freshDebt fresh"
    and retained: "formerPardonReal fresh"
    and oldGround: "\<forall>a. pastFaultImputed a \<longrightarrow> nowLiable a"
    and newGround: "\<forall>a. freshDebt a \<longrightarrow> nowLiable a"
  shows "(formerPardonReal returning \<and> formerPardonReal fresh) \<and> (nowLiable returning \<and> nowLiable fresh) \<and> \<not> (\<forall>a. nowLiable a \<longrightarrow> pastFaultImputed a)"
  using assms by metis

lemma continuing_sorrow_as_a_condition_of_perfected_penance_does_not_erase_the_initial_purpose:
  fixes initial last :: "'stage"
    and genuine perseveres sufficientToEnd :: "'stage \<Rightarrow> bool"
  assumes commenced: "genuine initial"
    and interrupted: "\<not> perseveres initial"
    and endures: "perseveres last"
    and consummated: "sufficientToEnd last"
    and condition: "\<forall>t. sufficientToEnd t \<longrightarrow> perseveres t"
  shows "(genuine initial \<and> \<not> sufficientToEnd initial) \<and> (perseveres last \<and> sufficientToEnd last) \<and> \<not> (\<forall>t. genuine t \<longrightarrow> sufficientToEnd t)"
  using assms by metis

lemma a_prudential_limit_on_solemn_penance_for_public_crimes_leaves_other_repentance_for_their_recurrence:
  fixes first later :: "'occasion"
    and grave public solemn repents :: "'occasion \<Rightarrow> bool"
  assumes different: "first \<noteq> later"
    and rite: "solemn first"
    and firstCase: "\<forall>occasion. solemn occasion \<longrightarrow> grave occasion \<and> public occasion"
    and customaryLimit: "\<forall>occasion. solemn occasion \<longrightarrow> occasion = first"
    and further: "grave later \<and> repents later"
  shows "(grave first \<and> public first) \<and> (grave later \<and> repents later \<and> \<not> solemn later) \<and> \<not> (\<forall>occasion. grave occasion \<longrightarrow> repents occasion \<longrightarrow> solemn occasion)"
  using assms by metis

lemma readiness_to_destroy_repeated_sins_contradicts_the_objection_that_repeated_pardon_shows_approval_of_them:
  fixes recurrent :: "'fault"
    and offersRemedy opposes approves :: "'fault \<Rightarrow> bool"
  assumes available: "offersRemedy recurrent"
    and purpose: "\<forall>f. offersRemedy f \<longrightarrow> opposes f"
    and disagreement: "\<forall>f. opposes f \<longrightarrow> \<not> approves f"
  shows "opposes recurrent \<and> \<not> approves recurrent \<and> \<not> (\<forall>f. offersRemedy f \<longrightarrow> approves f)"
  using assms by metis

lemma being_denied_a_second_public_place_of_penance_does_not_render_renewed_charitable_amendment_useless:
  fixes returning :: "'person"
    and publicPlace turnsAgain lovesMore futureBenefit :: "'person \<Rightarrow> bool"
  assumes localLimit: "\<not> publicPlace returning"
    and renewed: "turnsAgain returning"
    and charity: "lovesMore returning"
    and grace: "\<forall>p. turnsAgain p \<longrightarrow> lovesMore p \<longrightarrow> futureBenefit p"
  shows "futureBenefit returning \<and> \<not> (\<forall>p. \<not> publicPlace p \<longrightarrow> \<not> futureBenefit p)"
  using assms by metis

lemma inability_to_finish_the_order_of_satisfaction_does_not_by_itself_nullify_a_sincere_conversion:
  fixes returning :: "'person"
    and sincere unableToFinish completed accepted :: "'person \<Rightarrow> bool"
  assumes conversion: "sincere returning"
    and inability: "unableToFinish returning"
    and limit: "\<forall>p. unableToFinish p \<longrightarrow> \<not> completed p"
    and mercy: "\<forall>p. sincere p \<longrightarrow> unableToFinish p \<longrightarrow> accepted p"
  shows "accepted returning \<and> \<not> completed returning \<and> \<not> (\<forall>p. accepted p \<longrightarrow> completed p)"
  using assms by metis

lemma moses_and_david_supply_distinct_cases_of_self_offering_for_a_people_in_the_argument_for_the_second_pardon:
  fixes david moses :: "'person"
    and offersForPeople pardonAssociated :: "'person \<Rightarrow> bool"
  assumes different: "david \<noteq> moses"
    and davidOffers: "offersForPeople david"
    and mosesOffers: "offersForPeople moses"
    and mosesPrecedent: "pardonAssociated moses"
    and davidOutcome: "pardonAssociated david"
  shows "(\<exists>p q. p \<noteq> q \<and> offersForPeople p \<and> offersForPeople q \<and> pardonAssociated p \<and> pardonAssociated q) \<and> \<not> (\<forall>p. offersForPeople p \<longrightarrow> pardonAssociated p \<longrightarrow> p = moses)"
  using assms by metis

lemma the_absence_of_a_second_sacrifice_or_baptism_in_hebrews_does_not_exclude_another_act_of_penance:
  fixes offering baptism penance :: "'remedy"
    and repeatable :: "'remedy \<Rightarrow> bool"
  assumes passion: "\<not> repeatable offering"
    and oneBaptism: "\<not> repeatable baptism"
    and renewal: "repeatable penance"
  shows "penance \<noteq> offering \<and> penance \<noteq> baptism \<and> \<not> (\<forall>r. \<not> repeatable r)"
  using assms by metis

lemma the_five_examples_of_affliction_prevent_identifying_every_temporal_suffering_with_completed_punishment:
  fixes job paul miriam blind herod :: "'case"
    and growth guarding correction glory beginning :: "'purpose"
    and endServed :: "'case \<Rightarrow> 'purpose"
  assumes jobCase: "endServed job = growth"
    and paulCase: "endServed paul = guarding"
    and miriamCase: "endServed miriam = correction"
    and blindCase: "endServed blind = glory"
    and herodCase: "endServed herod = beginning"
    and contrast: "growth \<noteq> beginning"
  shows "(endServed job \<noteq> endServed herod) \<and> (endServed paul = guarding \<and> endServed miriam = correction \<and> endServed blind = glory) \<and> \<not> (\<forall>x y. endServed x = endServed y)"
  using assms by metis

lemma the_reply_to_jeromes_adulterer_distinguishes_compensated_light_fault_from_grave_unrepented_fault:
  fixes lighter grave :: "'case"
    and punished compensated unreformed remainsLiable :: "'case \<Rightarrow> bool"
  assumes temporalLight: "punished lighter"
    and measured: "compensated lighter"
    and exhaustion: "\<forall>c. compensated c \<longrightarrow> \<not> remainsLiable c"
    and temporalGrave: "punished grave"
    and unchanged: "unreformed grave"
    and reserved: "\<forall>c. unreformed c \<longrightarrow> remainsLiable c"
  shows "(punished lighter \<and> \<not> remainsLiable lighter) \<and> (punished grave \<and> remainsLiable grave) \<and> \<not> (\<forall>c. punished c \<longrightarrow> \<not> remainsLiable c)"
  using assms by metis

lemma the_partly_watered_city_can_represent_abandonment_of_one_act_without_pardon_of_every_offense:
  fixes abandoned retained :: "'fault"
    and formerlyPractised stillPractises pardoned :: "'fault \<Rightarrow> bool"
    and wholeConversion :: "bool"
  assumes past: "formerlyPractised abandoned"
    and cessation: "\<not> stillPractises abandoned"
    and attachment: "stillPractises retained"
    and integrity: "wholeConversion \<longrightarrow> \<not> stillPractises retained"
    and condition: "\<forall>f. pardoned f \<longrightarrow> wholeConversion"
  shows "(formerlyPractised abandoned \<and> \<not> stillPractises abandoned \<and> \<not> pardoned abandoned) \<and> abandoned \<noteq> retained"
  using assms by metis

lemma humble_acceptance_of_a_penalty_for_an_unrecognized_fault_does_not_require_unbelief_or_conscious_knowledge_of_that_fault:
  fixes sufferer :: "'person"
    and faith aware bearsPatiently acceptsAsPossible relieving :: "'person \<Rightarrow> bool"
  assumes trust: "faith sufferer"
    and unrecognized: "\<not> aware sufferer"
    and humble: "bearsPatiently sufferer"
    and possible: "acceptsAsPossible sufferer"
    and satisfaction: "\<forall>p. bearsPatiently p \<longrightarrow> acceptsAsPossible p \<longrightarrow> relieving p"
  shows "(faith sufferer \<and> \<not> aware sufferer \<and> relieving sufferer) \<and> \<not> (\<forall>p. relieving p \<longrightarrow> aware p)"
  using assms by metis

lemma performing_an_enjoined_penalty_while_retaining_another_fault_does_not_establish_adequate_satisfaction:
  fixes penitent :: "'person"
    and confessed concealed :: "'fault"
    and performed adequate mustSatisfy :: "'person \<Rightarrow> 'fault \<Rightarrow> bool"
    and cutsCauses :: "'person \<Rightarrow> bool"
  assumes past: "performed penitent confessed"
    and retained: "\<not> cutsCauses penitent"
    and fruit: "\<forall>p f. adequate p f \<longrightarrow> cutsCauses p"
    and renewed: "\<forall>f. \<not> adequate penitent f \<longrightarrow> mustSatisfy penitent f"
  shows "(performed penitent confessed \<and> \<not> adequate penitent confessed) \<and> (mustSatisfy penitent confessed \<and> mustSatisfy penitent concealed)"
  using assms by metis

lemma mercy_to_ones_own_soul_is_a_required_first_step_for_the_almsgiving_called_cleansing:
  fixes donor :: "'person"
    and givesMoney lovesIniquity hatesSoul mercifulToSelf orderedAlms :: "'person \<Rightarrow> bool"
  assumes generous: "givesMoney donor"
    and persistence: "lovesIniquity donor"
    and hatred: "\<forall>p. lovesIniquity p \<longrightarrow> hatesSoul p"
    and cruelty: "\<forall>p. hatesSoul p \<longrightarrow> \<not> mercifulToSelf p"
    and order: "\<forall>p. orderedAlms p \<longrightarrow> mercifulToSelf p"
  shows "(givesMoney donor \<and> \<not> mercifulToSelf donor \<and> \<not> orderedAlms donor) \<and> \<not> (\<forall>p. givesMoney p \<longrightarrow> orderedAlms p)"
  using assms by metis

lemma forgiving_an_enemy_is_a_work_of_mercy_even_when_no_material_good_is_transferred:
  fixes forgiveness :: "'act"
    and materialTransfer benefitsEnemy merciful countedAsAlms :: "'act \<Rightarrow> bool"
  assumes personal: "benefitsEnemy forgiveness"
    and immaterial: "\<not> materialTransfer forgiveness"
    and beneficence: "\<forall>a. benefitsEnemy a \<longrightarrow> merciful a"
    and scope: "\<forall>a. merciful a \<longrightarrow> countedAsAlms a"
  shows "countedAsAlms forgiveness \<and> \<not> (\<forall>a. countedAsAlms a \<longrightarrow> materialTransfer a)"
  using assms by metis

lemma the_unmerciful_servant_supplies_a_further_argument_against_partial_pardon_while_hatred_is_retained:
  fixes remitted outstanding :: "'debt"
    and formerlyRemitted nowReserved :: "'debt \<Rightarrow> bool"
  assumes former: "formerlyRemitted remitted"
    and revoked: "nowReserved remitted"
    and fresh: "\<not> formerlyRemitted outstanding"
    and stronger: "\<forall>a b. formerlyRemitted a \<longrightarrow> nowReserved a \<longrightarrow> \<not> formerlyRemitted b \<longrightarrow> nowReserved b"
  shows "nowReserved outstanding \<and> \<not> (\<forall>d. nowReserved d \<longrightarrow> formerlyRemitted d)"
  using assms by metis

lemma the_rival_account_of_deferred_satisfaction_borrows_the_baptismal_analogy_and_requires_an_additional_premise:
  fixes baptism work :: "'act"
    and presentFruit laterFruit initiallyValid :: "'act \<Rightarrow> bool"
  assumes rite: "initiallyValid baptism"
    and initial: "\<not> presentFruit baptism"
    and later: "laterFruit baptism"
    and withheld: "\<not> presentFruit work"
    and recognition: "initiallyValid work"
    and transfer: "\<forall>a. initiallyValid a \<longrightarrow> \<not> presentFruit a \<longrightarrow> laterFruit a"
  shows "(initiallyValid baptism \<and> \<not> presentFruit baptism \<and> laterFruit baptism) \<and> (\<not> presentFruit work \<and> laterFruit work)"
  using assms by metis

lemma the_reward_of_works_sown_in_good_soil_can_refer_to_charitable_works_revived_after_a_later_sin:
  fixes sown barren :: "'work"
    and goodSoil fromCharity originallyAlive interrupted revived :: "'work \<Rightarrow> bool"
  assumes sowing: "goodSoil sown"
    and ground: "\<forall>w. goodSoil w \<longrightarrow> fromCharity w"
    and atFault: "\<not> fromCharity barren"
    and life: "\<forall>w. originallyAlive w \<longleftrightarrow> fromCharity w"
    and laterSin: "interrupted sown"
    and newPenance: "\<forall>w. originallyAlive w \<longrightarrow> interrupted w \<longrightarrow> revived w"
    and revival: "\<forall>w. revived w \<longrightarrow> originallyAlive w"
  shows "revived sown \<and> \<not> revived barren \<and> sown \<noteq> barren"
proof -
  have charitable: "fromCharity sown" using ground sowing by blast
  show ?thesis by (rule good_works_once_alive_by_charity_can_revive_after_penance_while_works_born_dead_cannot[OF charitable atFault life laterSin newPenance revival])
qed

lemma praiseworthy_confession_under_suffering_and_its_possible_lesser_penalty_are_distinct_from_merit_for_eternal_life:
  fixes confession :: "'act"
    and praiseworthy mayMitigate charity meritsLife :: "'act \<Rightarrow> bool"
  assumes steadiness: "praiseworthy confession"
    and comparison: "mayMitigate confession"
    and absence: "\<not> charity confession"
    and need: "\<forall>a. meritsLife a \<longrightarrow> charity a"
  shows "(praiseworthy confession \<and> mayMitigate confession \<and> \<not> meritsLife confession) \<and> \<not> (\<forall>a. praiseworthy a \<longrightarrow> meritsLife a)"
proof -
  have distinction: "mayMitigate confession \<and> \<not> meritsLife confession"
    by (rule outward_almsgiving_can_mitigate_punishment_without_supplying_the_condition_for_eternal_life[where alms=confession and mitigates=mayMitigate and charity=charity and meritsLife=meritsLife, OF comparison absence need])
  show ?thesis using distinction steadiness by blast
qed

lemma ezekiels_warning_about_unremembered_righteousness_has_a_different_end_from_the_comparison_of_lighter_penalty:
  fixes earlier :: "'work"
    and wasCharitable assuresLife mayMitigate mayCountForAnEffect :: "'work \<Rightarrow> bool"
  assumes past: "wasCharitable earlier"
    and finalLapse: "\<not> assuresLife earlier"
    and lesser: "mayMitigate earlier"
    and effect: "\<forall>w. mayMitigate w \<longrightarrow> mayCountForAnEffect w"
  shows "(wasCharitable earlier \<and> \<not> assuresLife earlier \<and> mayCountForAnEffect earlier) \<and> \<not> (\<forall>w. \<not> assuresLife w \<longrightarrow> \<not> mayCountForAnEffect w)"
  using assms by metis

lemma complete_deliverance_in_the_healing_examples_supplies_the_figure_for_integral_repentance:
  fixes reserved :: "'fault"
    and renounced :: "'fault \<Rightarrow> bool"
    and wholeHealing integralPenance :: "bool"
  assumes figure: "integralPenance \<longrightarrow> wholeHealing"
    and total: "wholeHealing \<longrightarrow> (\<forall>f. renounced f)"
    and retention: "\<not> renounced reserved"
  shows "\<not> wholeHealing \<and> \<not> integralPenance"
  using assms by metis

lemma judass_reported_regret_cannot_by_itself_establish_the_amendment_required_for_pardon:
  fixes judas :: "'person"
    and regrets amends grantedPardon :: "'person \<Rightarrow> bool"
  assumes narrative: "regrets judas"
    and failure: "\<not> amends judas"
    and condition: "\<forall>p. grantedPardon p \<longrightarrow> amends p"
  shows "(regrets judas \<and> \<not> grantedPardon judas) \<and> \<not> (\<forall>p. regrets p \<longrightarrow> amends p)"
  using assms by metis

lemma the_irreplaceable_loss_and_the_returnable_good_require_different_acts_under_the_same_criterion_of_amendment:
  fixes lostLife retainedGood :: "'case"
    and canRestore restores repents pardoned desiresSatisfaction :: "'case \<Rightarrow> bool"
  assumes penitent: "repents lostLife"
    and irreversible: "\<not> canRestore lostLife"
    and willingness: "desiresSatisfaction lostLife"
    and available: "canRestore retainedGood"
    and withheld: "\<not> restores retainedGood"
    and restitution: "\<forall>c. canRestore c \<longrightarrow> repents c \<longrightarrow> restores c"
    and mercy: "\<forall>c. repents c \<longrightarrow> desiresSatisfaction c \<longrightarrow> pardoned c"
  shows "(pardoned lostLife \<and> \<not> canRestore lostLife) \<and> \<not> repents retainedGood"
proof -
  have cases: "(repents lostLife \<and> \<not> canRestore lostLife) \<and> \<not> repents retainedGood"
    by (rule inability_to_restore_the_identical_loss_differs_from_a_willing_refusal_of_possible_restitution[where irreparable=lostLife and withheld=retainedGood and canRestore=canRestore and restores=restores and repents=repents, OF irreversible penitent available withheld restitution])
  show ?thesis using cases mercy willingness by auto
qed

lemma isaiahs_birth_image_supplies_the_stated_beginning_of_penance_under_the_reading_lombard_quotes:
  fixes quotation clementine :: "'text"
    and penance :: "'act"
    and birthImage namesSavingFruit explicitlyFromFear :: "'text \<Rightarrow> bool"
    and underReading :: "'text \<Rightarrow> 'act \<Rightarrow> bool"
    and beginsInFear :: "'act \<Rightarrow> bool"
  assumes words: "birthImage quotation \<and> namesSavingFruit quotation \<and> explicitlyFromFear quotation"
    and comparison: "birthImage clementine \<and> \<not> namesSavingFruit clementine"
    and application: "underReading quotation penance"
    and interpretiveRule: "\<forall>t x. underReading t x \<longrightarrow> namesSavingFruit t \<longrightarrow> explicitlyFromFear t \<longrightarrow> beginsInFear x"
  shows "beginsInFear penance \<and> quotation \<noteq> clementine \<and> \<not> (\<forall>t. birthImage t \<longrightarrow> namesSavingFruit t)"
  using assms by metis

lemma the_warning_against_fruitless_lament_leaves_open_a_prior_genuine_resolution:
  fixes conversion relapse :: "'stage"
    and rightPurpose genuine falls fruitfulToEnd :: "'stage \<Rightarrow> bool"
  assumes resolution: "rightPurpose conversion"
    and criterion: "\<forall>t. rightPurpose t \<longrightarrow> genuine t"
    and thenClear: "\<not> falls conversion"
    and later: "falls relapse"
    and loss: "\<forall>t. falls t \<longrightarrow> \<not> fruitfulToEnd t"
  shows "conversion \<noteq> relapse \<and> genuine conversion \<and> \<not> fruitfulToEnd relapse \<and> \<not> (falls relapse \<longrightarrow> \<not> genuine conversion)"
proof -
 have result: "genuine conversion \<and> \<not> fruitfulToEnd relapse"
   by (rule a_later_fall_can_interrupt_the_fruit_of_earlier_repentance_without_denoting_initial_pretense[where conversion=conversion and relapse=relapse and rightPurpose=rightPurpose and genuine=genuine and falls=falls and fruitfulToEnd=fruitfulToEnd, OF resolution criterion later loss])
 show ?thesis using result thenClear later by blast
qed

lemma a_virtuous_inward_act_and_an_outward_sacramental_sign_can_share_a_saving_end_in_distinct_respects:
  fixes inward outward baptism :: "'aspect"
    and virtue sacramental saves justifies :: "'aspect \<Rightarrow> bool"
  assumes mental: "virtue inward"
    and outwardSign: "sacramental outward"
    and washing: "sacramental baptism \<and> \<not> virtue baptism"
    and both: "\<forall>x. (x = inward \<or> x = outward) \<longrightarrow> saves x \<and> justifies x"
  shows "(virtue inward \<and> saves inward \<and> justifies inward) \<and> (sacramental outward \<and> saves outward \<and> justifies outward) \<and> inward \<noteq> baptism \<and> \<not> (\<forall>x. sacramental x \<longrightarrow> virtue x)"
  using assms by metis

lemma two_proclaimed_beginnings_support_the_call_to_repent_without_deciding_the_status_of_every_exterior_act:
  fixes john jesus :: "'speaker"
    and call :: "'message"
    and firstMessage :: "'speaker \<Rightarrow> 'message"
    and summonsRepentance :: "'message \<Rightarrow> bool"
    and exterior :: "'act \<Rightarrow> bool"
    and candidate :: "'act"
  assumes herald: "firstMessage john = call"
    and truth: "firstMessage jesus = call"
    and content: "summonsRepentance call"
    and distinct: "john \<noteq> jesus"
    and exampleAct: "exterior candidate"
  shows "(\<exists>p q. p \<noteq> q \<and> firstMessage p = firstMessage q \<and> summonsRepentance (firstMessage p)) \<and> ((\<exists>sacred::'act \<Rightarrow> bool. \<forall>x. exterior x \<longrightarrow> sacred x) \<and> (\<exists>sacred::'act \<Rightarrow> bool. exterior candidate \<and> \<not> sacred candidate))"
proof -
 have speakers: "\<exists>p q. p \<noteq> q \<and> firstMessage p = firstMessage q \<and> summonsRepentance (firstMessage p)" using herald truth content distinct by metis
 have allActs: "\<exists>sacred::'act \<Rightarrow> bool. \<forall>x. exterior x \<longrightarrow> sacred x" by (rule exI[of _ "\<lambda>_. True"]; simp)
 have exception: "\<exists>sacred::'act \<Rightarrow> bool. exterior candidate \<and> \<not> sacred candidate" by (rule exI[of _ "\<lambda>_. False"]; simp add: exampleAct)
 show ?thesis using speakers allActs exception by blast
qed

lemma the_requirement_for_reconciliation_after_a_fall_leaves_an_unbroken_baptismal_innocence_a_distinct_case:
  fixes returning faithful :: "'person"
    and christForm valid fallen needsRestoration baptizeAgain canUsePenance reconciled repents :: "'person \<Rightarrow> bool"
  assumes first: "christForm returning"
    and lapse: "fallen returning"
    and validity: "\<forall>p. christForm p \<longrightarrow> valid p"
    and once: "\<forall>p. valid p \<longrightarrow> \<not> baptizeAgain p"
    and loss: "\<forall>p. fallen p \<longrightarrow> needsRestoration p"
    and remedy: "\<forall>p. needsRestoration p \<longrightarrow> canUsePenance p"
    and returningNow: "reconciled returning"
    and necessary: "\<forall>p. fallen p \<longrightarrow> reconciled p \<longrightarrow> repents p"
    and intact: "christForm faithful \<and> \<not> fallen faithful"
    and onlyForLoss: "\<forall>p. needsRestoration p \<longrightarrow> fallen p"
  shows "(repents returning \<and> canUsePenance returning \<and> \<not> baptizeAgain returning) \<and> (valid faithful \<and> \<not> needsRestoration faithful) \<and> \<not> (\<forall>p. valid p \<longrightarrow> needsRestoration p)"
proof -
 note earlier = the_baptized_person_who_falls_can_receive_the_second_remedy_without_receiving_a_second_baptism[where returning=returning and christForm=christForm and valid=valid and fallen=fallen and needsRestoration=needsRestoration and baptizeAgain=baptizeAgain and canUsePenance=canUsePenance, OF first lapse validity once loss remedy]
 show ?thesis using earlier necessary lapse returningNow intact validity onlyForLoss by blast
qed

lemma jeromes_intact_ship_and_the_second_resource_after_loss_explain_two_different_histories_of_possession:
  fixes initial middle now :: "'time"
    and kept restored :: "'time \<Rightarrow> bool"
  assumes integrity: "\<forall>t. kept t"
    and initialGift: "restored initial"
    and shipwreck: "\<not> restored middle"
    and remedy: "restored now"
  shows "(kept now \<and> restored now) \<and> (\<exists>t. kept t \<and> \<not> restored t) \<and> initial \<noteq> middle \<and> middle \<noteq> now \<and> \<not> (\<forall>t. kept t \<longleftrightarrow> restored t)"
  using assms by metis

lemma a_shared_call_to_repent_can_survive_a_difference_in_the_tense_of_the_reason_given_for_it:
  fixes john jesus citation :: "'text"
    and command :: "'text \<Rightarrow> 'imperative"
    and reasonTense :: "'text \<Rightarrow> 'tense"
    and repent :: "'imperative"
    and perfect future :: "'tense"
  assumes herald: "command john = repent"
    and christ: "command jesus = repent"
    and master: "command citation = repent"
    and biblical: "reasonTense john = perfect"
    and biblicalAgain: "reasonTense jesus = perfect"
    and scholastic: "reasonTense citation = future"
    and distinct: "perfect \<noteq> future"
  shows "(command john = command jesus \<and> command jesus = command citation) \<and> (reasonTense john = reasonTense jesus \<and> reasonTense jesus \<noteq> reasonTense citation) \<and> \<not> (\<forall>x y. command x = command y \<longrightarrow> reasonTense x = reasonTense y)"
  using assms by metis

lemma gregorys_two_hearers_can_change_in_generosity_and_chastity_without_having_correspondingly_overcome_anger_and_pride:
  fixes giver chastePerson :: "'person"
    and avarice anger impurity pride :: "'fault"
    and hears :: "'person \<Rightarrow> bool"
    and abandons retains :: "'person \<Rightarrow> 'fault \<Rightarrow> bool"
    and helpsPoor guardsBody :: "'person \<Rightarrow> bool"
  assumes listeners: "hears giver \<and> hears chastePerson"
    and first: "abandons giver avarice \<and> helpsPoor giver \<and> retains giver anger"
    and second: "abandons chastePerson impurity \<and> guardsBody chastePerson \<and> retains chastePerson pride"
    and incompatible: "\<forall>p f. abandons p f \<longrightarrow> \<not> retains p f"
  shows "(avarice \<noteq> anger \<and> impurity \<noteq> pride) \<and> (\<exists>p. hears p \<and> helpsPoor p \<and> retains p anger) \<and> (\<exists>p. hears p \<and> guardsBody p \<and> retains p pride) \<and> \<not> (\<forall>p f. hears p \<longrightarrow> (\<exists>g. abandons p g) \<longrightarrow> \<not> retains p f)"
  using assms by metis

lemma ceasing_one_act_while_hatred_is_retained_can_count_as_a_gift_of_restraint_without_being_partial_absolution:
  fixes abandoned hatred :: "'fault"
    and formerly stillPractises pardoned receivesRestraint :: "'fault \<Rightarrow> bool"
    and integral :: "bool"
  assumes past: "formerly abandoned"
    and stopped: "\<not> stillPractises abandoned"
    and hates: "stillPractises hatred"
    and integrity: "integral \<longrightarrow> \<not> stillPractises hatred"
    and condition: "\<forall>f. pardoned f \<longrightarrow> integral"
    and restraintGift: "\<forall>f. formerly f \<longrightarrow> \<not> stillPractises f \<longrightarrow> receivesRestraint f"
  shows "(receivesRestraint abandoned \<and> \<not> pardoned abandoned) \<and> (formerly abandoned \<and> \<not> stillPractises abandoned \<and> stillPractises hatred) \<and> abandoned \<noteq> hatred \<and> \<not> (\<forall>f. receivesRestraint f \<longrightarrow> pardoned f)"
proof -
 note rain = the_partly_watered_city_can_represent_abandonment_of_one_act_without_pardon_of_every_offense[where abandoned=abandoned and retained=hatred and formerlyPractised=formerly and stillPractises=stillPractises and pardoned=pardoned and wholeConversion=integral, OF past stopped hates integrity condition]
 show ?thesis using rain restraintGift hates by blast
qed

lemma the_masters_consolation_for_an_unknown_fault_does_not_make_lack_of_faith_in_god_a_condition_of_relief:
  fixes sufferer :: "'person"
    and faith aware bearsPatiently acceptsAsPossible relieving receivesPenalty guilty vindicated :: "'person \<Rightarrow> bool"
  assumes believer: "faith sufferer"
    and unaware: "\<not> aware sufferer"
    and endures: "bearsPatiently sufferer"
    and suspects: "acceptsAsPossible sufferer"
    and consolation: "\<forall>p. bearsPatiently p \<longrightarrow> acceptsAsPossible p \<longrightarrow> relieving p"
    and penalty: "receivesPenalty sufferer"
    and fault: "guilty sufferer"
    and innocence: "\<forall>p. vindicated p \<longrightarrow> \<not> guilty p"
  shows "(receivesPenalty sufferer \<and> faith sufferer \<and> \<not> aware sufferer \<and> relieving sufferer) \<and> (\<not> aware sufferer \<and> \<not> vindicated sufferer) \<and> \<not> (\<forall>p. receivesPenalty p \<longrightarrow> relieving p \<longrightarrow> \<not> faith p) \<and> \<not> (\<forall>p. receivesPenalty p \<longrightarrow> relieving p \<longrightarrow> aware p)"
proof -
 note relief = humble_acceptance_of_a_penalty_for_an_unrecognized_fault_does_not_require_unbelief_or_conscious_knowledge_of_that_fault[where sufferer=sufferer and faith=faith and aware=aware and bearsPatiently=bearsPatiently and acceptsAsPossible=acceptsAsPossible and relieving=relieving, OF believer unaware endures suspects consolation]
 show ?thesis using relief believer unaware penalty fault innocence by blast
qed

lemma repentance_even_at_the_time_of_affliction_restricts_the_masters_reading_of_jeromes_cases_of_temporal_judgment:
  fixes convert recalcitrant :: "'person"
    and afflicted believes repents briefly liable :: "'person \<Rightarrow> bool"
  assumes first: "afflicted convert \<and> believes convert \<and> repents convert \<and> briefly convert"
    and second: "afflicted recalcitrant \<and> \<not> repents recalcitrant"
    and briefReturn: "\<forall>p. afflicted p \<longrightarrow> believes p \<longrightarrow> repents p \<longrightarrow> \<not> liable p"
    and graveUnamended: "liable recalcitrant"
  shows "(briefly convert \<and> \<not> liable convert) \<and> (afflicted recalcitrant \<and> liable recalcitrant) \<and> convert \<noteq> recalcitrant \<and> \<not> (\<forall>p. afflicted p \<longrightarrow> \<not> liable p) \<and> \<not> (\<forall>p. briefly p \<longrightarrow> repents p \<longrightarrow> liable p)"
  using assms by metis

lemma the_two_readings_of_dead_works_in_hebrews_concern_a_revived_good_and_an_abolished_sin_with_distinct_histories:
  fixes earlierGood sin :: "'work"
    and goodSoil fromCharity aliveAtFirst interrupted revived killsSoul abolished :: "'work \<Rightarrow> bool"
  assumes sown: "goodSoil earlierGood"
    and soil: "\<forall>w. goodSoil w \<longrightarrow> fromCharity w"
    and fault: "\<not> fromCharity sin"
    and life: "\<forall>w. aliveAtFirst w \<longleftrightarrow> fromCharity w"
    and laterSin: "interrupted earlierGood"
    and restoration: "\<forall>w. aliveAtFirst w \<longrightarrow> interrupted w \<longrightarrow> revived w"
    and presupposition: "\<forall>w. revived w \<longrightarrow> aliveAtFirst w"
    and deathDealing: "killsSoul sin"
    and penance: "\<forall>w. killsSoul w \<longrightarrow> abolished w"
  shows "(aliveAtFirst earlierGood \<and> interrupted earlierGood \<and> revived earlierGood) \<and> (killsSoul sin \<and> abolished sin \<and> \<not> revived sin) \<and> earlierGood \<noteq> sin \<and> \<not> (\<forall>w. abolished w \<longrightarrow> revived w)"
proof -
 note harvest = the_reward_of_works_sown_in_good_soil_can_refer_to_charitable_works_revived_after_a_later_sin[where sown=earlierGood and barren=sin and goodSoil=goodSoil and fromCharity=fromCharity and originallyAlive=aliveAtFirst and interrupted=interrupted and revived=revived, OF sown soil fault life laterSin restoration presupposition]
 show ?thesis using harvest presupposition laterSin deathDealing penance by blast
qed

lemma jeromes_little_harvest_is_a_counterexample_to_treating_every_mixture_of_bad_and_good_works_as_a_total_apostasy:
  fixes mixed apostate :: "'person"
    and good :: "'work"
    and sowedInGoodSoil reaps :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and manyBad whollyApostate :: "'person \<Rightarrow> bool"
  assumes first: "manyBad mixed \<and> sowedInGoodSoil mixed good"
    and harvest: "\<forall>p w. sowedInGoodSoil p w \<longrightarrow> reaps p w"
    and second: "whollyApostate apostate"
    and hunger: "\<forall>p. whollyApostate p \<longrightarrow> (\<forall>w. \<not> reaps p w)"
  shows "(manyBad mixed \<and> reaps mixed good \<and> \<not> whollyApostate mixed) \<and> (\<forall>w. \<not> reaps apostate w) \<and> mixed \<noteq> apostate \<and> \<not> (\<forall>p. manyBad p \<longrightarrow> whollyApostate p)"
  using assms by metis

lemma the_earlier_works_among_many_sins_can_belong_to_one_person_at_different_times_without_being_done_in_concurrent_charity_and_grave_fault:
  fixes firstTime faultTime :: "'time"
    and good wrong :: "'work"
    and does :: "'time \<Rightarrow> 'work \<Rightarrow> bool"
    and inCharity graveFault :: "'time \<Rightarrow> bool"
  assumes first: "does firstTime good \<and> inCharity firstTime"
    and later: "does faultTime wrong \<and> graveFault faultTime"
    and incompatible: "\<forall>t. graveFault t \<longrightarrow> \<not> inCharity t"
  shows "(does firstTime good \<and> does faultTime wrong) \<and> firstTime \<noteq> faultTime \<and> \<not> (\<exists>t. inCharity t \<and> graveFault t) \<and> \<not> (\<forall>t. does t wrong \<longrightarrow> inCharity t)"
  using assms by metis

lemma a_pause_in_doing_the_wrong_can_lack_the_rejection_and_purpose_by_which_the_actually_amended_penitent_ceases:
  fixes amended inactive :: "'person"
    and fault :: "'fault"
    and repents rejects wills commits :: "'person \<Rightarrow> 'fault \<Rightarrow> bool"
  assumes corrected: "repents amended fault"
    and interruption: "\<not> commits inactive fault"
    and retained: "wills inactive fault"
    and purpose: "\<forall>p f. repents p f \<longrightarrow> rejects p f"
    and opposed: "\<forall>p f. rejects p f \<longrightarrow> \<not> wills p f"
    and inactiveAtConversion: "\<not> commits amended fault"
  shows "(repents amended fault \<and> rejects amended fault \<and> \<not> wills amended fault) \<and> (\<not> commits amended fault \<and> \<not> commits inactive fault) \<and> \<not> repents inactive fault \<and> \<not> (\<forall>p. (\<not> commits p fault) \<longrightarrow> repents p fault)"
proof -
 note now = true_repentance_excludes_deliberately_willing_a_grave_fault_at_the_time_of_repenting[where person=amended and repents=repents and rejects=rejects and wills=wills, OF purpose opposed]
 show ?thesis using now assms by metis
qed

lemma the_past_error_of_the_recovered_sheep_and_the_present_renunciation_distinguish_moral_progress_from_persistence:
  fixes past now :: "'stage"
    and inError renounces progresses aided :: "'stage \<Rightarrow> bool"
  assumes lost: "inError past"
    and reform: "renounces now"
    and abandons: "\<forall>t. renounces t \<longrightarrow> \<not> inError t"
    and growth: "\<forall>t. renounces t \<longrightarrow> progresses t"
    and grace: "\<forall>t. renounces t \<longrightarrow> aided t"
  shows "(inError past \<and> \<not> inError now) \<and> (progresses now \<and> aided now) \<and> past \<noteq> now \<and> \<not> (\<forall>t. inError t \<longrightarrow> renounces t)"
  using assms by metis

lemma the_two_definitions_of_penance_differ_in_naming_grace_while_both_retain_the_earlier_ground_for_attributing_amendment_to_grace:
  fixes printWitness shorter :: "'witness"
    and namesVirtueInDefinition namesGraceInDefinition quotesHeavenlyGrace :: "'witness \<Rightarrow> bool"
    and renounces ordinarilyReformed receivesGrace :: "bool"
  assumes verbal: "namesVirtueInDefinition printWitness \<and> namesVirtueInDefinition shorter"
    and addition: "namesGraceInDefinition printWitness"
    and absence: "\<not> namesGraceInDefinition shorter"
    and homily: "quotesHeavenlyGrace printWitness \<and> quotesHeavenlyGrace shorter"
    and caseOfChange: "renounces"
    and amendment: "renounces \<longrightarrow> ordinarilyReformed"
    and reading: "\<forall>w. quotesHeavenlyGrace w \<longrightarrow> renounces \<longrightarrow> receivesGrace"
  shows "(namesVirtueInDefinition printWitness \<and> namesVirtueInDefinition shorter) \<and> (ordinarilyReformed \<and> receivesGrace) \<and> printWitness \<noteq> shorter \<and> \<not> (\<forall>w. (\<not> namesGraceInDefinition w) \<longrightarrow> \<not> quotesHeavenlyGrace w)"
  using assms by metis

end
