theory Lombard_Forgiven_Sins_And_Anointing_Arguments
  imports Lombard_Final_Repentance_And_Venial_Faults_Arguments
begin

lemma a_later_equal_liability_does_not_by_itself_identify_the_fault_for_which_it_is_owed:
  fixes old ingratitude :: "'fault"
    and liability :: "'fault \<Rightarrow> nat"
  assumes distinction: "old \<noteq> ingratitude"
    and sameMeasure: "liability old = liability ingratitude"
  shows "\<not> (\<forall>x y. liability x = liability y \<longrightarrow> x = y)"
  using assms by metis

lemma an_intermediate_reality_can_be_both_signified_and_a_sign_in_the_reported_account_of_penance:
  fixes external internal pardon :: "'reality"
    and signifies :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes manifestation: "signifies external internal"
    and token: "signifies internal pardon"
    and internalDifferent: "internal \<noteq> pardon"
  shows "(\<exists>x. signifies external x \<and> signifies x pardon) \<and> internal \<noteq> pardon"
proof -
  have middle: "\<exists>x. signifies external x \<and> signifies x pardon"
    by (rule the_body_can_be_a_reality_of_one_sign_and_itself_a_sign_of_unity[where species=external and body=internal and unity=pardon and pointsTo=signifies, OF manifestation token])
  show ?thesis using middle internalDifferent by blast
qed

lemma a_promise_of_spiritual_relief_with_conditional_bodily_relief_does_not_imply_unqualified_recovery:
  fixes patient :: "'person"
    and faithful fitting bodily spiritual :: "'person \<Rightarrow> bool"
  assumes reception: "faithful patient"
    and unfitting: "\<not> fitting patient"
    and soul: "\<forall>p. faithful p \<longrightarrow> spiritual p"
    and condition: "\<forall>p. bodily p \<longrightarrow> fitting p"
  shows "spiritual patient \<and> \<not> (\<forall>p. faithful p \<longrightarrow> bodily p)"
  using assms by metis

lemma renewed_anointing_with_previously_blessed_oil_is_distinct_from_repeating_its_blessing:
  fixes first second :: "'administration"
    and oilBlessing :: "'administration \<Rightarrow> 'blessing"
    and prior :: "'blessing"
  assumes repeated: "first \<noteq> second"
    and firstOil: "oilBlessing first = prior"
    and secondOil: "oilBlessing second = prior"
  shows "first \<noteq> second \<and> oilBlessing first = oilBlessing second"
  using assms by metis

lemma blessing_oil_for_anointing_does_not_alone_make_it_chrism:
  fixes plain :: "'oil"
    and blessed containsBalsam chrism :: "'oil \<Rightarrow> bool"
  assumes consecration: "blessed plain"
    and composition: "\<not> containsBalsam plain"
    and criterion: "\<forall>item. chrism item \<longrightarrow> containsBalsam item"
  shows "blessed plain \<and> \<not> chrism plain \<and> \<not> (\<forall>item. blessed item \<longrightarrow> chrism item)"
  using assms by metis

lemma the_unmerciful_servant_is_an_argument_for_return_of_the_forgiven_debt_on_the_first_reading:
  fixes servantsDebt :: "'debt"
    and formerlyRemitted recalled :: "'debt \<Rightarrow> bool"
    and refusesMercy :: "bool"
  assumes pardon: "formerlyRemitted servantsDebt"
    and refusal: "refusesMercy"
    and parable: "\<forall>d. formerlyRemitted d \<longrightarrow> refusesMercy \<longrightarrow> recalled d"
  shows "(\<exists>d. formerlyRemitted d \<and> recalled d) \<and> \<not> (\<forall>d. formerlyRemitted d \<longrightarrow> \<not> recalled d)"
  using assms by metis

lemma rabanuss_reading_of_the_entire_debt_includes_the_original_debt_forgiven_at_baptism:
  fixes original subsequent :: "'debt"
    and owedOriginally aroseAfterBaptism includedInWhole demanded :: "'debt \<Rightarrow> bool"
  assumes origin: "owedOriginally original"
    and prior: "\<not> aroseAfterBaptism original"
    and later: "aroseAfterBaptism subsequent"
    and oldIncluded: "\<forall>d. owedOriginally d \<longrightarrow> includedInWhole d"
    and newIncluded: "\<forall>d. aroseAfterBaptism d \<longrightarrow> includedInWhole d"
    and whole: "\<forall>d. includedInWhole d \<longrightarrow> demanded d"
  shows "(demanded original \<and> demanded subsequent) \<and> \<not> (\<forall>d. demanded d \<longrightarrow> aroseAfterBaptism d)"
  using assms by metis

lemma the_warning_about_vengeance_distinguishes_the_loss_of_future_mercy_from_recall_of_a_past_benefit:
  fixes avenger :: "'person"
    and forgetsGrace pursuesVengeance futureMercy pastDebtRecalled :: "'person \<Rightarrow> bool"
  assumes forgetful: "forgetsGrace avenger"
    and vengeful: "pursuesVengeance avenger"
    and prospective: "\<forall>p. forgetsGrace p \<longrightarrow> pursuesVengeance p \<longrightarrow> \<not> futureMercy p"
    and retrospective: "\<forall>p. forgetsGrace p \<longrightarrow> pursuesVengeance p \<longrightarrow> pastDebtRecalled p"
  shows "\<not> futureMercy avenger \<and> pastDebtRecalled avenger"
  using assms by metis

lemma the_first_schools_reply_to_the_double_punishment_objection_depends_on_perseverance_in_sufficient_satisfaction:
  fixes relapsed :: "'person"
    and perseveres fullySatisfied barredAsSecondJudgment :: "'person \<Rightarrow> bool"
  assumes returnToFault: "\<not> perseveres relapsed"
    and condition: "\<forall>p. fullySatisfied p \<longrightarrow> perseveres p"
    and scope: "\<forall>p. barredAsSecondJudgment p \<longrightarrow> fullySatisfied p"
  shows "\<not> fullySatisfied relapsed \<and> \<not> barredAsSecondJudgment relapsed"
  using assms by metis

lemma the_equivalence_of_current_liability_preserves_both_former_pardon_and_the_second_schools_denial_of_reimputation:
  fixes literal newDebt :: "'account"
    and formerlyForgiven oldReimputed newLiability nowLiable :: "'account \<Rightarrow> bool"
  assumes old: "oldReimputed literal"
    and first: "formerlyForgiven literal"
    and absence: "\<not> oldReimputed newDebt"
    and ingratitude: "newLiability newDebt"
    and second: "formerlyForgiven newDebt"
    and oldRule: "\<forall>a. oldReimputed a \<longrightarrow> nowLiable a"
    and newRule: "\<forall>a. newLiability a \<longrightarrow> nowLiable a"
  shows "(formerlyForgiven literal \<and> formerlyForgiven newDebt) \<and> (nowLiable literal \<and> nowLiable newDebt) \<and> literal \<noteq> newDebt"
proof -
  have outcomes: "(formerlyForgiven literal \<and> formerlyForgiven newDebt) \<and> (nowLiable literal \<and> nowLiable newDebt) \<and> \<not> (\<forall>a. nowLiable a \<longrightarrow> oldReimputed a)"
    by (rule the_two_readings_of_lost_pardon_agree_on_present_liability_while_disagreeing_on_reimputation[where returning=literal and fresh=newDebt and pastFaultImputed=oldReimputed and freshDebt=newLiability and nowLiable=nowLiable and formerPardonReal=formerlyForgiven, OF old first absence ingratitude second oldRule newRule])
  show ?thesis using outcomes old absence by auto
qed

lemma bedes_warning_about_the_empty_house_supplies_a_risk_of_moral_relapse_without_identifying_the_old_debt:
  fixes unguarded :: "'person"
    and baptized careless seized vulnerable fallen :: "'person \<Rightarrow> bool"
  assumes washing: "baptized unguarded"
    and neglect: "careless unguarded"
    and capture: "seized unguarded"
    and warning: "\<forall>p. careless p \<longrightarrow> vulnerable p"
    and afterward: "\<forall>p. baptized p \<longrightarrow> seized p \<longrightarrow> fallen p"
  shows "(vulnerable unguarded \<and> fallen unguarded) \<and> \<not> (\<forall>p. baptized p \<longrightarrow> \<not> fallen p)"
  using assms by metis

lemma an_outward_sign_caused_by_inward_contrition_fails_the_unrestricted_efficacy_claim:
  fixes outward inward :: "'reality"
    and signifies produces :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes sign: "signifies outward inward"
    and inwardCause: "produces inward outward"
    and noConverse: "\<not> produces outward inward"
  shows "(signifies outward inward \<and> produces inward outward) \<and> \<not> (\<forall>a b. signifies a b \<longrightarrow> produces a b)"
  using assms by metis

lemma restricting_the_efficacy_maxim_to_newly_instituted_rites_excludes_penance_and_marriage_on_the_reported_chronology:
  fixes penance marriage baptism :: "'rite"
    and older newInstitution effectsSignified :: "'rite \<Rightarrow> bool"
  assumes penitentialOrigin: "older penance"
    and nuptialOrigin: "older marriage"
    and baptismalOrigin: "newInstitution baptism"
    and chronology: "\<forall>r. older r \<longrightarrow> \<not> newInstitution r"
    and restriction: "\<forall>r. newInstitution r \<longrightarrow> effectsSignified r"
  shows "(\<not> newInstitution penance \<and> \<not> newInstitution marriage) \<and> effectsSignified baptism"
  using assms by metis

lemma the_priority_of_a_signified_reality_in_time_is_compatible_with_the_recognized_efficacy_of_a_sacrament:
  fixes other :: "'rite"
    and priorReception :: "'occasion"
    and efficacious :: "'rite \<Rightarrow> bool"
    and realityPrecedes :: "'rite \<Rightarrow> 'occasion \<Rightarrow> bool"
  assumes acknowledged: "efficacious other"
    and comparison: "realityPrecedes other priorReception"
  shows "(\<exists>r occasion. efficacious r \<and> realityPrecedes r occasion) \<and> \<not> (\<forall>r occasion. realityPrecedes r occasion \<longrightarrow> \<not> efficacious r)"
  using assms by metis

lemma two_parts_and_an_intermediate_sign_can_belong_to_one_sacrament_of_penance_on_the_eucharistic_model:
  fixes outward inward remission :: "'part"
    and rite :: "'sacrament"
    and belongsTo :: "'part \<Rightarrow> 'sacrament"
    and signifies effects :: "'part \<Rightarrow> 'part \<Rightarrow> bool"
  assumes exterior: "belongsTo outward = rite"
    and interior: "belongsTo inward = rite"
    and parts: "outward \<noteq> inward"
    and contrition: "signifies outward inward"
    and pardon: "signifies inward remission"
    and alsoOutward: "signifies outward remission"
    and efficacy: "effects inward remission"
    and distinct: "inward \<noteq> remission"
  shows "(outward \<noteq> inward \<and> belongsTo outward = belongsTo inward) \<and> (\<exists>x. signifies outward x \<and> signifies x remission) \<and> (signifies outward remission \<and> effects inward remission)"
proof -
  have intermediate: "(\<exists>x. signifies outward x \<and> signifies x remission) \<and> inward \<noteq> remission"
    by (rule an_intermediate_reality_can_be_both_signified_and_a_sign_in_the_reported_account_of_penance[where external=outward and internal=inward and pardon=remission and signifies=signifies, OF contrition pardon distinct])
  show ?thesis using intermediate parts exterior interior alsoOutward efficacy by auto
qed

lemma james_supports_two_ends_of_anointing_with_bodily_relief_conditioned_on_expediency:
  fixes benefits both :: "'person"
    and receives healthExpedient soulRelieved bodyRelieved :: "'person \<Rightarrow> bool"
  assumes first: "receives benefits"
    and second: "receives both"
    and fitting: "healthExpedient both"
    and unfitting: "\<not> healthExpedient benefits"
    and spiritual: "\<forall>p. receives p \<longrightarrow> soulRelieved p"
    and conditional: "\<forall>p. receives p \<longrightarrow> healthExpedient p \<longrightarrow> bodyRelieved p"
    and proviso: "\<forall>p. bodyRelieved p \<longrightarrow> healthExpedient p"
  shows "(soulRelieved both \<and> bodyRelieved both) \<and> (soulRelieved benefits \<and> \<not> bodyRelieved benefits)"
  using assms by metis

lemma the_inner_reality_of_anointing_includes_remission_and_growth_in_virtue_under_one_sign:
  fixes oil :: "'rite"
    and inward :: "'benefit"
    and signifies :: "'rite \<Rightarrow> 'benefit \<Rightarrow> bool"
    and remits strengthens :: "'benefit \<Rightarrow> bool"
    and innerAnointing :: "'benefit \<Rightarrow> bool"
  assumes visible: "signifies oil inward"
    and inner: "innerAnointing inward"
    and effects: "\<forall>b. innerAnointing b \<longrightarrow> remits b \<and> strengthens b"
  shows "\<exists>b. signifies oil b \<and> remits b \<and> strengthens b"
  using assms by metis

lemma the_repeated_reception_of_the_altar_disproves_a_universal_extension_of_augustines_rule_on_baptism_and_orders:
  fixes baptism orders confirmation altar :: "'rite"
    and consecratesOnce mayRepeat :: "'rite \<Rightarrow> bool"
  assumes wash: "consecratesOnce baptism"
    and office: "consecratesOnce orders"
    and seal: "consecratesOnce confirmation"
    and once: "\<forall>r. consecratesOnce r \<longrightarrow> \<not> mayRepeat r"
    and communion: "mayRepeat altar"
  shows "(\<not> mayRepeat baptism \<and> \<not> mayRepeat orders \<and> \<not> mayRepeat confirmation) \<and> (altar \<noteq> baptism \<and> \<not> (\<forall>r. \<not> mayRepeat r))"
proof -
  have restricted: "\<not> mayRepeat baptism \<and> \<not> mayRepeat orders \<and> \<not> mayRepeat confirmation"
    by (rule the_nonrepetition_rule_extends_to_confirmation_under_the_same_consecratory_ground[where baptism=baptism and ordination=orders and confirmation=confirmation and consecratesOnce=consecratesOnce and mayRepeat=mayRepeat, OF wash office seal once])
  show ?thesis using restricted communion by auto
qed

lemma lombards_case_for_renewing_anointing_appeals_to_recurrent_need_and_its_cooperation_with_prayer:
  fixes relapse recovery :: "'case"
    and renewedNeed prayerRepeated pairedRemedy repeatAnointing :: "'case \<Rightarrow> bool"
  assumes illness: "renewedNeed relapse"
    and resolved: "\<not> renewedNeed recovery"
    and prayer: "prayerRepeated relapse"
    and james: "pairedRemedy relapse"
    and reason: "\<forall>c. renewedNeed c \<longrightarrow> prayerRepeated c \<longrightarrow> pairedRemedy c \<longrightarrow> repeatAnointing c"
    and medicinal: "\<forall>c. repeatAnointing c \<longrightarrow> renewedNeed c"
  shows "repeatAnointing relapse \<and> \<not> repeatAnointing recovery"
  using assms by metis

lemma water_usable_without_prior_blessing_breaks_the_analogy_to_consecrated_bread_and_oil:
  fixes washing :: "'celebration"
    and baptism eucharist anointing materialBlessed :: "'celebration \<Rightarrow> bool"
  assumes valid: "baptism washing"
    and ordinary: "\<not> materialBlessed washing"
    and altar: "\<forall>c. eucharist c \<longrightarrow> materialBlessed c"
    and oil: "\<forall>c. anointing c \<longrightarrow> materialBlessed c"
  shows "\<not> (\<forall>c. baptism c \<longrightarrow> materialBlessed c) \<and> (\<not> eucharist washing \<and> \<not> anointing washing)"
proof -
  have water: "\<not> (\<forall>c. baptism c \<longrightarrow> materialBlessed c)"
    by (rule a_preparatory_rite_can_have_a_purpose_without_being_necessary_for_valid_baptism[where exception=washing and baptismValid=baptism and prepared=materialBlessed, OF valid ordinary])
  show ?thesis using water ordinary altar oil by auto
qed

lemma the_example_of_a_subsequent_marriage_separates_repeated_contraction_from_the_once_conferred_nuptial_blessing:
  fixes first later :: "'union"
    and contracted blessesSpouse :: "'union \<Rightarrow> bool"
  assumes firstMarriage: "contracted first"
    and laterMarriage: "contracted later"
    and initialBlessing: "blessesSpouse first"
    and subsequent: "\<not> blessesSpouse later"
  shows "first \<noteq> later \<and> (contracted first \<and> contracted later) \<and> \<not> (\<forall>u. contracted u \<longrightarrow> blessesSpouse u)"
  using assms by metis

lemma nonrepetition_of_the_consecration_and_repeatability_of_reception_give_different_extensions_to_the_same_maxim:
  fixes baptism sick :: "'rite"
    and repeatReception repeatConsecration :: "'rite \<Rightarrow> bool"
  assumes noReblessing: "\<forall>r. \<not> repeatConsecration r"
    and baptismal: "\<not> repeatReception baptism"
    and practice: "repeatReception sick"
  shows "(\<not> repeatConsecration sick \<and> repeatReception sick) \<and> (\<not> repeatReception baptism \<and> \<not> (\<forall>r. \<not> repeatReception r))"
  using assms by metis

lemma the_unrepeatability_of_baptism_and_orders_does_not_determine_whether_anointing_may_be_repeated:
  fixes baptism orders anointing :: "'rite"
  assumes first: "anointing \<noteq> baptism"
    and second: "anointing \<noteq> orders"
  shows "\<exists>(permittedA :: 'rite \<Rightarrow> bool) (permittedB :: 'rite \<Rightarrow> bool).
    (\<not> permittedA baptism \<and> \<not> permittedB baptism) \<and>
    (\<not> permittedA orders \<and> \<not> permittedB orders) \<and> permittedA anointing \<and> \<not> permittedB anointing"
  by (rule exI[where x="\<lambda>r. r = anointing"], rule exI[where x="\<lambda>_. False"])
     (use first second in auto)

lemma the_first_account_of_penance_keeps_common_saving_reference_distinct_from_the_production_of_contrition_by_its_sign:
  fixes inward outward baptism :: "'aspect"
    and virtue sacramental saves justifies :: "'aspect \<Rightarrow> bool"
    and signifies produces :: "'aspect \<Rightarrow> 'aspect \<Rightarrow> bool"
  assumes mental: "virtue inward"
    and outwardSign: "sacramental outward"
    and washing: "sacramental baptism \<and> \<not> virtue baptism"
    and both: "\<forall>x. (x = inward \<or> x = outward) \<longrightarrow> saves x \<and> justifies x"
    and signification: "signifies outward inward"
    and manifestation: "produces inward outward"
    and noConverse: "\<not> produces outward inward"
  shows "(saves inward \<and> saves outward) \<and> (signifies outward inward \<and> produces inward outward) \<and> \<not> (\<forall>a b. signifies a b \<longrightarrow> produces a b)"
proof -
 have ends: "(virtue inward \<and> saves inward \<and> justifies inward) \<and> (sacramental outward \<and> saves outward \<and> justifies outward) \<and> inward \<noteq> baptism \<and> \<not> (\<forall>x. sacramental x \<longrightarrow> virtue x)"
  by (rule a_virtuous_inward_act_and_an_outward_sacramental_sign_can_share_a_saving_end_in_distinct_respects[where inward=inward and outward=outward and baptism=baptism and virtue=virtue and sacramental=sacramental and saves=saves and justifies=justifies, OF mental outwardSign washing both])
 have order: "(signifies outward inward \<and> produces inward outward) \<and> \<not> (\<forall>a b. signifies a b \<longrightarrow> produces a b)"
  by (rule an_outward_sign_caused_by_inward_contrition_fails_the_unrestricted_efficacy_claim[where outward=outward and inward=inward and signifies=signifies and produces=produces, OF signification manifestation noConverse])
 show ?thesis using ends order by blast
qed

lemma consecrating_the_oil_and_anointing_the_sick_are_distinct_offices_in_the_account_supported_by_james:
  fixes bishop presbyter :: "'minister"
    and oil :: "'oil"
    and consecrates applies :: "'minister \<Rightarrow> 'oil \<Rightarrow> bool"
    and isBishop :: "'minister \<Rightarrow> bool"
  assumes blessing: "consecrates bishop oil"
    and episcopal: "\<forall>m substance. consecrates m substance \<longrightarrow> isBishop m"
    and administration: "applies presbyter oil"
    and distinctOffice: "\<not> isBishop presbyter"
  shows "(isBishop bishop \<and> bishop \<noteq> presbyter) \<and> (applies presbyter oil \<and> \<not> consecrates presbyter oil) \<and> \<not> (\<forall>m substance. applies m substance \<longrightarrow> consecrates m substance)"
  using assms by blast

lemma the_two_ingredients_of_chrism_can_signify_inward_conscience_and_good_repute_toward_ones_neighbor:
  fixes oil balsam :: "'ingredient"
    and conscience reputation :: "'good"
    and meaning :: "'ingredient \<Rightarrow> 'good"
    and inward outward :: "'good \<Rightarrow> bool"
  assumes first: "meaning oil = conscience"
    and second: "meaning balsam = reputation"
    and internal: "inward conscience"
    and publicGood: "outward reputation"
    and different: "conscience \<noteq> reputation"
  shows "(inward (meaning oil) \<and> outward (meaning balsam)) \<and> oil \<noteq> balsam \<and> \<not> (\<forall>x y. meaning x = meaning y)"
  using assms by metis

lemma anointing_at_baptism_and_anointing_the_sick_are_distinguishable_even_where_both_employ_oil:
  fixes baptismal sick :: "'rite"
    and reception healing :: "'end"
    and endOf :: "'rite \<Rightarrow> 'end"
    and usesOil :: "'rite \<Rightarrow> bool"
  assumes shared: "usesOil baptismal \<and> usesOil sick"
    and first: "endOf baptismal = reception"
    and second: "endOf sick = healing"
    and distinctEnds: "reception \<noteq> healing"
  shows "(usesOil baptismal \<and> usesOil sick) \<and> baptismal \<noteq> sick \<and> \<not> (\<forall>x y. usesOil x \<longrightarrow> usesOil y \<longrightarrow> endOf x = endOf y)"
  using assms by metis

lemma james_prescription_of_prayer_and_anointing_is_the_apostolic_testimony_on_which_lombard_assigns_the_rite_to_the_apostles:
  fixes james :: "'witness"
    and rite :: "'rite"
    and apostolic :: "'witness \<Rightarrow> bool"
    and directsPrayer directsAnointing :: "'witness \<Rightarrow> 'rite \<Rightarrow> bool"
    and apostolicallyTaught attributedInstitution :: "'rite \<Rightarrow> bool"
  assumes witness: "apostolic james"
    and prayer: "directsPrayer james rite"
    and anointing: "directsAnointing james rite"
    and testimony: "\<forall>w r. apostolic w \<longrightarrow> directsPrayer w r \<longrightarrow> directsAnointing w r \<longrightarrow> apostolicallyTaught r"
    and reading: "\<forall>r. apostolicallyTaught r \<longrightarrow> attributedInstitution r"
  shows "(apostolicallyTaught rite \<and> attributedInstitution rite) \<and> (\<exists>w. apostolic w \<and> directsPrayer w rite \<and> directsAnointing w rite)"
  using assms by blast

lemma a_warning_about_omission_through_negligence_or_contempt_requires_the_specified_fault_in_the_omission:
  fixes negligent unavoidable :: "'case"
    and omits neglect contempt condemnedByWarning :: "'case \<Rightarrow> bool"
  assumes one: "omits negligent \<and> neglect negligent"
    and other: "omits unavoidable \<and> \<not> neglect unavoidable \<and> \<not> contempt unavoidable"
    and scope: "\<forall>x. condemnedByWarning x \<longleftrightarrow> omits x \<and> (contempt x \<or> neglect x)"
  shows "(condemnedByWarning negligent \<and> \<not> condemnedByWarning unavoidable) \<and> \<not> (\<forall>x. omits x \<longrightarrow> condemnedByWarning x)"
  using assms by blast

lemma the_same_chrism_can_be_applied_to_two_different_sites_while_other_blessed_oil_lacks_its_composition:
  fixes crownRite foreheadRite :: "'rite"
    and mixture plain :: "'oil"
    and crown forehead :: "'site"
    and oil :: "'rite \<Rightarrow> 'oil"
    and site :: "'rite \<Rightarrow> 'site"
    and blessed containsBalsam chrism :: "'oil \<Rightarrow> bool"
  assumes first: "oil crownRite = mixture \<and> site crownRite = crown"
    and second: "oil foreheadRite = mixture \<and> site foreheadRite = forehead"
    and places: "crown \<noteq> forehead"
    and consecration: "blessed plain"
    and composition: "\<not> containsBalsam plain"
    and criterion: "\<forall>substance. chrism substance \<longrightarrow> containsBalsam substance"
  shows "(oil crownRite = oil foreheadRite \<and> crownRite \<noteq> foreheadRite) \<and> (blessed plain \<and> \<not> chrism plain) \<and> \<not> (\<forall>substance. blessed substance \<longrightarrow> chrism substance)"
proof -
 have material: "blessed plain \<and> \<not> chrism plain \<and> \<not> (\<forall>substance. blessed substance \<longrightarrow> chrism substance)"
  by (rule blessing_oil_for_anointing_does_not_alone_make_it_chrism[where plain=plain and blessed=blessed and containsBalsam=containsBalsam and chrism=chrism, OF consecration composition criterion])
 show ?thesis using material first second places by metis
qed

lemma later_contempt_of_the_available_confession_adds_a_fault_to_the_person_who_was_truly_pardoned:
  fixes turn occasion :: "'stage"
    and contrite intends available uttered forgiven obliged baptized refuses newlyAtFault :: "'stage \<Rightarrow> bool"
  assumes inward: "contrite turn"
    and purpose: "intends turn"
    and beforeSpeech: "\<not> uttered turn"
    and mercy: "\<forall>t. contrite t \<longrightarrow> intends t \<longrightarrow> forgiven t"
    and later: "available occasion"
    and precept: "\<forall>t. available t \<longrightarrow> obliged t"
    and received: "baptized turn"
    and contempt: "refuses occasion"
    and breach: "\<forall>t. obliged t \<longrightarrow> refuses t \<longrightarrow> newlyAtFault t"
    and chronology: "turn \<noteq> occasion"
  shows "(forgiven turn \<and> \<not> uttered turn) \<and> (obliged occasion \<and> newlyAtFault occasion) \<and> \<not> (\<forall>x y. x \<noteq> y \<longrightarrow> newlyAtFault y \<longrightarrow> \<not> forgiven x)"
proof -
 note order = a_baptized_penitent_can_receive_inward_pardon_before_the_spoken_confession_still_required_later[where turn=turn and occasion=occasion and contrite=contrite and intends=intends and available=available and uttered=uttered and forgiven=forgiven and obliged=obliged and baptized=baptized, OF inward purpose beforeSpeech mercy later precept received]
 show ?thesis using order contempt breach chronology by blast
qed

lemma the_fathers_mercy_through_the_son_grounds_a_duty_between_fellow_servants_and_refusal_breaches_that_duty:
  fixes servant fellow :: "'person"
    and pardonedThroughSon :: "'person \<Rightarrow> bool"
    and fellowServants injured owesMercy grantsMercy defiesCommand :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes divineExample: "pardonedThroughSon servant"
    and station: "fellowServants servant fellow"
    and injury: "injured fellow servant"
    and imitation: "\<forall>x y. pardonedThroughSon x \<longrightarrow> fellowServants x y \<longrightarrow> injured y x \<longrightarrow> owesMercy x y"
    and refusal: "\<not> grantsMercy servant fellow"
    and contempt: "\<forall>x y. owesMercy x y \<longrightarrow> \<not> grantsMercy x y \<longrightarrow> defiesCommand x y"
  shows "(owesMercy servant fellow \<and> defiesCommand servant fellow) \<and> \<not> (\<forall>x y. pardonedThroughSon x \<longrightarrow> fellowServants x y \<longrightarrow> grantsMercy x y)"
  using assms by metis

lemma gregorys_altar_argument_and_his_argument_from_the_two_debts_use_distinct_gospel_premises:
  fixes debt :: "'debt"
    and gift :: "'offering"
    and presented accepted discordPersists :: "'offering \<Rightarrow> bool"
    and forgiven recalled :: "'debt \<Rightarrow> bool"
    and refusal :: "bool"
  assumes oblation: "presented gift"
    and discord: "discordPersists gift"
    and altar: "\<forall>g. accepted g \<longrightarrow> \<not> discordPersists g"
    and former: "forgiven debt"
    and unmerciful: "refusal"
    and parable: "\<forall>d. forgiven d \<longrightarrow> refusal \<longrightarrow> recalled d"
  shows "(presented gift \<and> \<not> accepted gift) \<and> (\<exists>d. forgiven d \<and> recalled d) \<and> \<not> (\<forall>g. presented g \<longrightarrow> accepted g)"
proof -
 note bill = the_unmerciful_servant_is_an_argument_for_return_of_the_forgiven_debt_on_the_first_reading[where servantsDebt=debt and formerlyRemitted=forgiven and recalled=recalled and refusesMercy=refusal, OF former unmerciful parable]
 show ?thesis using bill oblation discord altar by blast
qed

lemma the_fellow_servants_request_for_more_time_presupposes_an_outstanding_loan_in_augustines_reading:
  fixes hundred :: "'debt"
    and audience encounter :: "'stage"
    and outstanding cancelledEarlier asksForTime :: "'debt \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes plea: "asksForTime hundred encounter"
    and request: "\<forall>x t. asksForTime x t \<longrightarrow> outstanding x t"
    and narrative: "\<forall>x. outstanding x encounter \<longrightarrow> outstanding x audience"
    and effect: "\<forall>x t. cancelledEarlier x t \<longrightarrow> \<not> outstanding x t"
  shows "(outstanding hundred audience \<and> outstanding hundred encounter) \<and> (\<not> cancelledEarlier hundred audience \<and> \<not> cancelledEarlier hundred encounter)"
  using assms by metis

lemma the_two_explanations_of_baptism_in_an_unreconciled_recipient_both_call_for_correction:
  fixes priorDeed :: "'deed"
    and instant subsequent :: "'stage"
    and inPast :: "'deed \<Rightarrow> bool"
    and remitted chargeable :: "'deed \<Rightarrow> 'stage \<Rightarrow> bool"
    and needsCorrection wouldRebaptize retainsRite :: "'stage \<Rightarrow> bool"
  assumes pastDeed: "inPast priorDeed"
    and alternatives: "chargeable priorDeed subsequent \<or> (\<forall>x. inPast x \<longrightarrow> remitted x instant)"
    and pardon: "\<forall>x t. remitted x t \<longrightarrow> \<not> chargeable x t"
    and returnUnderHatred: "\<forall>x. remitted x instant \<longrightarrow> chargeable x subsequent"
    and remedy: "\<forall>x t. chargeable x t \<longrightarrow> needsCorrection t"
    and valid: "retainsRite subsequent"
    and oneRite: "\<forall>t. retainsRite t \<longrightarrow> \<not> wouldRebaptize t"
  shows "(chargeable priorDeed subsequent \<and> needsCorrection subsequent) \<and> (retainsRite subsequent \<and> \<not> wouldRebaptize subsequent)"
proof -
 have later: "chargeable priorDeed subsequent"
 proof (cases "chargeable priorDeed subsequent")
  case False
  then have breadth: "\<forall>x. inPast x \<longrightarrow> remitted x instant" using alternatives by blast
  note returned = on_the_instantaneous_pardon_hypothesis_an_old_debt_can_be_counted_again_after_the_rite[where priorDeed=priorDeed and instant=instant and subsequent=subsequent and inPast=inPast and remitted=remitted and chargeable=chargeable, OF pastDeed breadth pardon returnUnderHatred]
  show ?thesis using returned by blast
 qed simp
 show ?thesis using later remedy valid oneRite by blast
qed

lemma each_pardon_gives_a_reason_for_gratitude_even_when_the_corresponding_deed_is_recalled_to_avoid_it:
  fixes first second :: "'deed"
    and benefit :: "'deed \<Rightarrow> 'benefit"
    and remitted rememberedForCaution :: "'deed \<Rightarrow> bool"
    and gratitudeDue :: "'benefit \<Rightarrow> bool"
  assumes both: "remitted first \<and> remitted second"
    and distinct: "first \<noteq> second"
    and correspondence: "\<forall>x y. remitted x \<longrightarrow> remitted y \<longrightarrow> benefit x = benefit y \<longrightarrow> x = y"
    and caution: "\<forall>x. remitted x \<longrightarrow> rememberedForCaution x"
    and thanks: "\<forall>x. remitted x \<longrightarrow> gratitudeDue (benefit x)"
  shows "(benefit first \<noteq> benefit second \<and> gratitudeDue (benefit first) \<and> gratitudeDue (benefit second)) \<and> (rememberedForCaution first \<and> rememberedForCaution second)"
  using assms by metis

end
