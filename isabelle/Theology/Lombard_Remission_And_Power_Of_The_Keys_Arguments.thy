theory Lombard_Remission_And_Power_Of_The_Keys_Arguments
  imports Lombard_Satisfaction_And_Confession_Arguments
begin

lemma genuine_contrition_excludes_a_simultaneous_debt_of_eternal_death:
  fixes penitent :: "'person"
    and contrite charity worthyOfLife owesEternalDeath :: "'person \<Rightarrow> bool"
  assumes turn: "contrite penitent"
    and love: "\<forall>p. contrite p \<longrightarrow> charity p"
    and life: "\<forall>p. charity p \<longrightarrow> worthyOfLife p"
    and opposed: "\<forall>p. worthyOfLife p \<longrightarrow> \<not> owesEternalDeath p"
  shows "worthyOfLife penitent \<and> \<not> owesEternalDeath penitent"
  using assms by metis

lemma cleansing_before_priestly_inspection_distinguishes_the_judgment_that_declares_it:
  fixes journey :: "'occasion"
    and cleansed seeking inspected declaresClean :: "'occasion \<Rightarrow> bool"
  assumes cure: "cleansed journey"
    and obedience: "seeking journey"
    and beforeExamination: "\<not> inspected journey"
    and declaratoryOffice: "\<forall>t. declaresClean t \<longrightarrow> inspected t"
  shows "(\<exists>t. seeking t \<and> cleansed t) \<and> \<not> (\<forall>t. cleansed t \<longrightarrow> declaresClean t)"
proof -
  have earlier: "(\<exists>t. seeking t \<and> cleansed t) \<and> \<not> (\<forall>t. cleansed t \<longrightarrow> inspected t)"
    by (rule lepers_cleansed_before_inspection_limit_temporal_necessity[where journey=journey and cleansed=cleansed and seeking=seeking and inspected=inspected, OF cure obedience beforeExamination])
  show ?thesis using earlier declaratoryOffice by blast
qed

lemma binding_a_person_to_satisfaction_can_itself_declare_that_guilt_is_already_forgiven:
  fixes penitent :: "'person"
    and assigned judgedContrite declaredFree :: "'person \<Rightarrow> bool"
  assumes penance: "assigned penitent"
    and discretion: "\<forall>p. assigned p \<longrightarrow> judgedContrite p"
    and indication: "\<forall>p. judgedContrite p \<longrightarrow> declaredFree p"
  shows "assigned penitent \<and> declaredFree penitent"
  using assms by metis

lemma a_past_fault_can_leave_a_stain_after_its_act_and_its_immediate_intention_have_ended:
  fixes afterward :: "'stage"
    and acting estranged stained :: "'stage \<Rightarrow> bool"
  assumes cessation: "\<not> acting afterward"
    and unrepaired: "estranged afterward"
    and stainOfSin: "\<forall>t. estranged t \<longrightarrow> stained t"
  shows "stained afterward \<and> \<not> (\<forall>t. stained t \<longrightarrow> acting t)"
  using assms by metis

lemma ordination_and_expertise_are_distinct_conditions_of_the_key_of_discernment:
  fixes scholar novice :: "'person"
    and knows ordained key :: "'person \<Rightarrow> bool"
  assumes expert: "knows scholar"
    and lay: "\<not> ordained scholar"
    and priest: "ordained novice"
    and ignorant: "\<not> knows novice"
    and office: "\<forall>p. key p \<longrightarrow> ordained p"
    and skill: "\<forall>p. key p \<longrightarrow> knows p"
  shows "(knows scholar \<and> \<not> key scholar) \<and> (ordained novice \<and> \<not> key novice)"
  using assms by metis

lemma an_unworthy_holder_of_office_can_possess_authority_without_exercising_it_worthily:
  fixes unworthy :: "'person"
    and priest authority apostolic worthyUse :: "'person \<Rightarrow> bool"
  assumes ordination: "priest unworthy"
    and grant: "\<forall>p. priest p \<longrightarrow> authority p"
    and life: "\<not> apostolic unworthy"
    and worthiness: "\<forall>p. worthyUse p \<longrightarrow> apostolic p"
  shows "authority unworthy \<and> \<not> worthyUse unworthy"
  using assms by metis

lemma forgiveness_after_a_priestly_fall_does_not_itself_entail_immediate_restoration_to_judicial_office:
  fixes restricted :: "'case"
    and forgiven automaticReturn reinstated :: "'case \<Rightarrow> bool"
  assumes grace: "forgiven restricted"
    and discipline: "\<not> reinstated restricted"
    and immediate: "\<forall>c. automaticReturn c \<longrightarrow> reinstated c"
  shows "forgiven restricted \<and> \<not> (\<forall>c. forgiven c \<longrightarrow> automaticReturn c)"
  using assms by metis

lemma divine_and_external_membership_can_diverge_in_either_direction_under_a_mistaken_sentence:
  fixes wronglyExpelled unreconciled :: "'person"
    and externallyIncluded inCharity :: "'person \<Rightarrow> bool"
  assumes mistaken: "\<not> externallyIncluded wronglyExpelled \<and> inCharity wronglyExpelled"
    and hidden: "externallyIncluded unreconciled \<and> \<not> inCharity unreconciled"
  shows "\<not> (\<forall>p. externallyIncluded p \<longrightarrow> inCharity p) \<and> \<not> (\<forall>p. inCharity p \<longrightarrow> externallyIncluded p)"
  using assms by metis

lemma the_common_commission_of_binding_and_loosing_excludes_possession_of_only_one_right:
  fixes commission binds looses :: "'minister \<Rightarrow> bool"
  assumes binding: "\<forall>p. binds p \<longleftrightarrow> commission p"
    and loosing: "\<forall>p. looses p \<longleftrightarrow> commission p"
  shows "\<forall>p. (binds p \<longleftrightarrow> looses p) \<and> (\<not> looses p \<longrightarrow> \<not> binds p)"
  using assms by metis

lemma misusing_the_keys_can_deserve_deprivation_without_the_act_itself_constituting_deposition:
  fixes priest :: "'minister"
    and misuses deservesRemoval holdsOffice :: "'minister \<Rightarrow> bool"
  assumes act: "misuses priest"
    and judgmentRule: "\<forall>p. misuses p \<longrightarrow> deservesRemoval p"
    and stillInOffice: "holdsOffice priest"
  shows "deservesRemoval priest \<and> holdsOffice priest \<and> \<not> (\<forall>p. deservesRemoval p \<longrightarrow> \<not> holdsOffice p)"
  using assms by metis

lemma the_two_accounts_of_lazaruss_bonds_agree_on_interior_resurrection_but_differ_on_the_debt_released_by_the_priest:
  fixes first second :: "'account"
    and divineLife priestReleasesEternalDebt priestActs :: "'account \<Rightarrow> bool"
  assumes raising: "divineLife first \<and> divineLife second"
    and firstSchool: "priestReleasesEternalDebt first"
    and secondSchool: "\<not> priestReleasesEternalDebt second"
    and office: "priestActs second"
  shows "(divineLife first \<and> divineLife second) \<and> first \<noteq> second \<and> \<not> (\<forall>a. priestActs a \<longrightarrow> priestReleasesEternalDebt a)"
  using assms by metis

lemma the_psalms_language_of_covering_an_offense_removes_imputation_to_punishment_on_the_cited_reading:
  fixes offense :: "'fault"
    and covered regardedForJudgment judiciallyPunished eternallyReserved :: "'fault \<Rightarrow> bool"
  assumes psalm: "covered offense"
    and first: "\<forall>f. covered f \<longrightarrow> \<not> regardedForJudgment f"
    and second: "\<forall>f. judiciallyPunished f \<longrightarrow> regardedForJudgment f"
    and reservation: "\<forall>f. eternallyReserved f \<longrightarrow> judiciallyPunished f"
  shows "\<not> regardedForJudgment offense \<and> \<not> judiciallyPunished offense \<and> \<not> eternallyReserved offense"
  using assms by metis

lemma the_ambrosian_appeal_to_christ_dying_for_sins_distinguishes_principal_pardon_from_the_priests_judicial_office:
  fixes christ priest :: "'agent"
    and diedForSins pardonsByOwnPower actsAsJudge :: "'agent \<Rightarrow> bool"
  assumes uniqueDeath: "\<forall>a. diedForSins a \<longrightarrow> a = christ"
    and atonement: "\<forall>a. pardonsByOwnPower a \<longrightarrow> diedForSins a"
    and distinct: "priest \<noteq> christ"
    and ministry: "actsAsJudge priest"
  shows "(\<forall>a. pardonsByOwnPower a \<longrightarrow> a = christ) \<and> (actsAsJudge priest \<and> \<not> pardonsByOwnPower priest)"
  using assms by metis

lemma the_lambs_taking_away_sin_includes_deliverance_from_future_sin_as_well_as_pardon_of_the_past:
  fixes forgiveness preservation finalLife :: "'effect"
    and concernsPast preventsSin excludesPossibility included :: "'effect \<Rightarrow> bool"
  assumes past: "concernsPast forgiveness"
    and aid: "preventsSin preservation"
    and finality: "excludesPossibility finalLife"
    and future: "\<not> concernsPast preservation"
    and first: "\<forall>e. concernsPast e \<longrightarrow> included e"
    and second: "\<forall>e. preventsSin e \<longrightarrow> included e"
    and third: "\<forall>e. excludesPossibility e \<longrightarrow> included e"
  shows "(included forgiveness \<and> included preservation \<and> included finalLife) \<and> \<not> (\<forall>e. included e \<longrightarrow> concernsPast e)"
  using assms by metis

lemma spiritual_communion_in_charity_can_hold_in_the_absence_of_bodily_acquaintance:
  fixes penitent saint :: "'person"
    and joined knowsPhysically sharesCommunion :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes conversion: "joined penitent saint"
    and unknown: "\<not> knowsPhysically penitent saint"
    and bond: "\<forall>a b. joined a b \<longrightarrow> sharesCommunion a b"
  shows "sharesCommunion penitent saint \<and> \<not> (\<forall>a b. sharesCommunion a b \<longrightarrow> knowsPhysically a b)"
  using assms by metis

lemma administration_of_a_sacrament_by_a_bad_minister_does_not_grant_that_minister_the_principal_communication_of_grace:
  fixes god badMinister :: "'agent"
    and administers givesGrace holy :: "'agent \<Rightarrow> bool"
  assumes outward: "administers badMinister"
    and distinct: "badMinister \<noteq> god"
    and unholy: "\<not> holy badMinister"
    and scope: "\<forall>a. givesGrace a \<longrightarrow> a = god \<or> holy a"
  shows "(administers badMinister \<and> \<not> givesGrace badMinister) \<and> \<not> (\<forall>a. administers a \<longrightarrow> givesGrace a)"
  using assms by metis

lemma the_priests_naming_of_god_in_numbers_and_his_discernment_of_leprosy_distinguish_ministry_from_effect:
  fixes god priest :: "'agent"
    and placesName givesBlessing :: "'agent \<Rightarrow> bool"
  assumes ministry: "placesName priest"
    and blessing: "givesBlessing god"
    and divine: "\<forall>a. givesBlessing a \<longrightarrow> a = god"
    and different: "priest \<noteq> god"
  shows "(placesName priest \<and> \<not> givesBlessing priest) \<and> givesBlessing god \<and> \<not> (\<forall>a. placesName a \<longrightarrow> givesBlessing a)"
  using assms by metis

lemma leos_two_stages_explain_how_the_priest_can_bind_to_satisfaction_and_later_loose_into_communion:
  fixes prescription returnToCommunion :: "'stage"
    and purified assigns readmits binds looses :: "'stage \<Rightarrow> bool"
  assumes first: "assigns prescription"
    and unfinished: "\<not> purified prescription"
    and cleansed: "purified returnToCommunion"
    and office: "\<forall>t. purified t \<longrightarrow> readmits t"
    and ordered: "\<forall>t. readmits t \<longrightarrow> purified t"
    and discipline: "\<forall>t. assigns t \<longrightarrow> binds t"
    and reconciliation: "\<forall>t. readmits t \<longrightarrow> looses t"
  shows "(binds prescription \<and> \<not> readmits prescription) \<and> (looses returnToCommunion \<and> prescription \<noteq> returnToCommunion)"
proof -
  have stages: "(assigns prescription \<and> \<not> readmits prescription) \<and> readmits returnToCommunion"
    by (rule leos_order_of_satisfaction_and_reconciliation_distinguishes_admission_to_communion_from_assigning_a_remedy[where prescription=prescription and returnToCommunion=returnToCommunion and purified=purified and assignsSatisfaction=assigns and readmits=readmits, OF first unfinished cleansed office ordered])
  show ?thesis using stages discipline reconciliation by metis
qed

lemma the_corrective_end_of_excommunication_distinguishes_the_conditions_for_exclusion_and_for_readmission:
  fixes defiance returnStage :: "'stage"
    and manifestFault calledThree refuses repents excluded readmitted :: "'stage \<Rightarrow> bool"
  assumes offense: "manifestFault defiance"
    and warning: "calledThree defiance"
    and contempt: "refuses defiance"
    and sentence: "\<forall>s. manifestFault s \<longrightarrow> calledThree s \<longrightarrow> refuses s \<longrightarrow> excluded s"
    and change: "repents returnStage"
    and reconcile: "\<forall>s. repents s \<longrightarrow> readmitted s"
    and notBoth: "\<forall>s. readmitted s \<longrightarrow> \<not> excluded s"
  shows "excluded defiance \<and> readmitted returnStage \<and> defiance \<noteq> returnStage"
  using assms by metis

lemma a_mistaken_sentence_cannot_supply_the_merit_required_for_heavenly_ratification:
  fixes accurate mistaken :: "'sentence"
    and issued corresponds ratified :: "'sentence \<Rightarrow> bool"
  assumes first: "issued accurate"
    and fits: "corresponds accurate"
    and second: "issued mistaken"
    and error: "\<not> corresponds mistaken"
    and promise: "\<forall>s. issued s \<longrightarrow> corresponds s \<longrightarrow> ratified s"
    and condition: "\<forall>s. ratified s \<longrightarrow> corresponds s"
  shows "ratified accurate \<and> \<not> ratified mistaken \<and> \<not> (\<forall>s. issued s \<longrightarrow> ratified s)"
  using assms by metis

lemma the_darkening_of_the_intellect_is_explained_by_damaged_natural_goods_and_is_distinguished_from_the_finished_act:
  fixes fallen restored :: "'stage"
    and naturalGoodDamaged intellectDulled inDarkness repaired :: "'stage \<Rightarrow> bool"
  assumes injury: "naturalGoodDamaged fallen"
    and effects: "\<forall>s. naturalGoodDamaged s \<longrightarrow> intellectDulled s"
    and interior: "\<forall>s. intellectDulled s \<longrightarrow> inDarkness s"
    and grace: "repaired restored"
    and recovery: "\<forall>s. repaired s \<longrightarrow> \<not> inDarkness s"
  shows "inDarkness fallen \<and> \<not> inDarkness restored \<and> fallen \<noteq> restored"
  using assms by metis

lemma being_a_physician_of_living_souls_does_not_entail_power_to_raise_a_soul_from_spiritual_death:
  fixes minister god :: "'agent"
    and healsLiving canRaiseSpiritualDead :: "'agent \<Rightarrow> bool"
  assumes office: "healsLiving minister"
    and grace: "\<forall>a. canRaiseSpiritualDead a \<longrightarrow> a = god"
    and different: "minister \<noteq> god"
  shows "healsLiving minister \<and> \<not> canRaiseSpiritualDead minister \<and> \<not> (\<forall>a. healsLiving a \<longrightarrow> canRaiseSpiritualDead a)"
  using assms by metis

lemma the_equal_grant_of_the_two_keys_and_the_priesthood_condition_exclude_a_right_to_bind_alone:
  fixes excluded :: "'person"
    and commission binds looses truePriest :: "'person \<Rightarrow> bool"
  assumes binding: "\<forall>p. binds p \<longleftrightarrow> commission p"
    and loosing: "\<forall>p. looses p \<longleftrightarrow> commission p"
    and restriction: "\<forall>p. commission p \<longrightarrow> truePriest p"
    and excludedCase: "\<not> truePriest excluded"
  shows "(\<not> looses excluded \<and> \<not> binds excluded) \<and> \<not> (\<exists>p. binds p \<and> \<not> looses p)"
proof -
  have parity: "\<forall>p. (binds p \<longleftrightarrow> looses p) \<and> (\<not> looses p \<longrightarrow> \<not> binds p)"
    by (rule the_common_commission_of_binding_and_loosing_excludes_possession_of_only_one_right[where commission=commission and binds=binds and looses=looses, OF binding loosing])
  show ?thesis using parity loosing restriction excludedCase by blast
qed

lemma ordination_can_make_existing_discernment_a_key_by_conferring_its_authorized_use:
  fixes before after :: "'stage"
    and discerns ordained mayExercise holdsKey :: "'stage \<Rightarrow> bool"
  assumes knowledge: "discerns before \<and> discerns after"
    and previous: "\<not> ordained before"
    and promotion: "ordained after"
    and authority: "\<forall>s. mayExercise s \<longleftrightarrow> ordained s"
    and key: "\<forall>s. holdsKey s \<longleftrightarrow> discerns s \<and> mayExercise s"
  shows "(discerns before \<and> \<not> holdsKey before) \<and> (discerns after \<and> holdsKey after) \<and> before \<noteq> after"
  using assms by metis

lemma reading_the_golden_plate_and_apostolic_imitation_as_conditions_of_worthy_exercise_changes_the_scope_of_the_restriction:
  fixes priest :: "'person"
    and ordained apostolicLifeAndTeaching holdsPower exercisesWorthily :: "'person \<Rightarrow> bool"
  assumes order: "ordained priest"
    and failure: "\<not> apostolicLifeAndTeaching priest"
    and grant: "\<forall>p. ordained p \<longrightarrow> holdsPower p"
    and exampleRule: "\<forall>p. exercisesWorthily p \<longrightarrow> apostolicLifeAndTeaching p"
  shows "(holdsPower priest \<and> \<not> exercisesWorthily priest) \<and> \<not> (\<forall>p. holdsPower p \<longrightarrow> apostolicLifeAndTeaching p)"
  using assms by metis

lemma the_special_address_to_peter_can_signify_ecclesial_unity_while_other_apostles_share_judicial_power:
  fixes peter other :: "'person"
    and expresslyAddressed judicialPower :: "'person \<Rightarrow> bool"
  assumes specific: "expresslyAddressed peter"
    and commission: "judicialPower peter"
    and another: "judicialPower other"
    and distinct: "other \<noteq> peter"
  shows "(expresslyAddressed peter \<and> judicialPower peter) \<and> \<not> (\<forall>p. judicialPower p \<longrightarrow> p = peter)"
  using assms by metis

lemma the_priestly_utterance_in_numbers_leaves_the_effect_of_blessing_to_god_even_through_an_unworthy_priest:
  fixes god minister :: "'agent"
    and namesGod effectsBlessing worthy :: "'agent \<Rightarrow> bool"
  assumes office: "namesGod minister"
    and divine: "effectsBlessing god"
    and principal: "\<forall>a. effectsBlessing a \<longrightarrow> a = god"
    and distinct: "minister \<noteq> god"
    and defect: "\<not> worthy minister"
  shows "(namesGod minister \<and> \<not> worthy minister \<and> \<not> effectsBlessing minister) \<and> effectsBlessing god"
proof -
  have reading: "(namesGod minister \<and> \<not> effectsBlessing minister) \<and> effectsBlessing god \<and> \<not> (\<forall>a. namesGod a \<longrightarrow> effectsBlessing a)"
    by (rule the_priests_naming_of_god_in_numbers_and_his_discernment_of_leprosy_distinguish_ministry_from_effect[where god=god and priest=minister and placesName=namesGod and givesBlessing=effectsBlessing, OF office divine principal distinct])
  show ?thesis using reading defect by blast
qed

lemma the_blessing_common_to_the_good_and_the_blessing_reserved_to_office_have_different_conditions:
  fixes layperson priest :: "'person"
    and good ordained commonBlessing officialBlessing :: "'person \<Rightarrow> bool"
  assumes virtuous: "good layperson"
    and lay: "\<not> ordained layperson"
    and shared: "\<forall>p. good p \<longrightarrow> commonBlessing p"
    and proper: "\<forall>p. officialBlessing p \<longrightarrow> ordained p"
    and ministry: "officialBlessing priest"
  shows "(commonBlessing layperson \<and> \<not> officialBlessing layperson) \<and> ordained priest \<and> \<not> (\<forall>p. commonBlessing p \<longrightarrow> officialBlessing p)"
  using assms by metis

lemma following_sound_advice_does_not_require_imitating_the_advisers_bad_conduct:
  fixes priest hearer :: "'person"
    and badLife followsSoundCounsel harmedByConduct :: "'person \<Rightarrow> bool"
  assumes unworthy: "badLife priest"
    and receives: "followsSoundCounsel hearer"
    and protection: "\<forall>p. followsSoundCounsel p \<longrightarrow> \<not> harmedByConduct p"
  shows "badLife priest \<and> \<not> harmedByConduct hearer \<and> \<not> (badLife priest \<longrightarrow> harmedByConduct hearer)"
  using assms by metis

lemma a_threat_attached_to_following_a_severed_teachers_error_does_not_include_every_recipient_of_a_priestly_blessing:
  fixes adherent faithful :: "'receiver"
    and receives followsError threatenedOnThisGround :: "'receiver \<Rightarrow> bool"
  assumes hears: "receives adherent \<and> receives faithful"
    and participates: "followsError adherent"
    and refuses: "\<not> followsError faithful"
    and scope: "\<forall>p. threatenedOnThisGround p \<longleftrightarrow> followsError p"
  shows "(receives adherent \<and> threatenedOnThisGround adherent) \<and> (receives faithful \<and> \<not> threatenedOnThisGround faithful) \<and> \<not> (\<forall>p. receives p \<longrightarrow> threatenedOnThisGround p)"
  using assms by metis

lemma on_the_flattery_reading_of_malachi_the_unjust_blessing_is_excluded_without_cursing_every_good_recipient:
  fixes favor honest :: "'blessing"
    and flatters threatened :: "'blessing \<Rightarrow> bool"
  assumes wealthy: "flatters favor"
    and genuine: "\<not> flatters honest"
    and scope: "\<forall>b. threatened b \<longleftrightarrow> flatters b"
  shows "threatened favor \<and> \<not> threatened honest \<and> favor \<noteq> honest"
proof -
  have earlier: "threatened favor \<and> \<not> threatened honest \<and> \<not> (\<forall>b. threatened b)"
    by (rule a_gloss_restricting_malachis_threat_to_flattery_requires_a_further_premise_to_reach_other_blessings[where target=favor and other=honest and flatters=flatters and threatened=threatened, OF wealthy scope genuine])
  show ?thesis using earlier by auto
qed

lemma the_accusers_in_the_gospel_do_not_supply_a_qualified_agent_to_cast_the_first_stone:
  fixes accuser guilty eligible :: "'person \<Rightarrow> bool"
  assumes remainingFault: "\<forall>p. accuser p \<longrightarrow> guilty p"
    and qualification: "\<forall>p. eligible p \<longrightarrow> \<not> guilty p"
    and scene: "\<forall>p. eligible p \<longrightarrow> accuser p"
  shows "\<not> (\<exists>p. accuser p \<and> eligible p) \<and> \<not> (\<exists>p. eligible p)"
  using assms by blast

lemma lack_of_discerning_knowledge_and_failure_to_judge_ones_own_fault_are_distinct_defects_in_a_judge:
  fixes ignorant compromised :: "'judge"
    and knowsFacts upright fit :: "'judge \<Rightarrow> bool"
  assumes first: "\<not> knowsFacts ignorant"
    and second: "\<not> upright compromised"
    and qualification: "\<forall>j. fit j \<longrightarrow> knowsFacts j \<and> upright j"
  shows "\<not> fit ignorant \<and> \<not> fit compromised"
  using assms by metis

lemma peters_restoration_after_a_fall_does_not_make_restoration_a_right_in_every_case:
  fixes peter abusive :: "'case"
    and pardoned restored claimAsRight :: "'case \<Rightarrow> bool"
  assumes examplePardon: "pardoned peter \<and> restored peter"
    and grace: "pardoned abusive"
    and abuse: "claimAsRight abusive"
    and restriction: "\<forall>c. claimAsRight c \<longrightarrow> \<not> restored c"
  shows "(\<exists>c. pardoned c \<and> restored c) \<and> (\<exists>c. pardoned c \<and> \<not> restored c) \<and> \<not> (\<forall>c. pardoned c \<longrightarrow> restored c)"
  using assms by metis

lemma a_priestly_declaration_of_remission_does_not_confer_the_power_of_inward_cleansing_by_oneself:
  fixes god priest :: "'agent"
    and penitent :: "'person"
    and assigned judgedContrite declaredFree :: "'person \<Rightarrow> bool"
    and relievesBySelf cleansesBySelf :: "'agent \<Rightarrow> 'person \<Rightarrow> bool"
  assumes persons: "priest \<noteq> god"
    and satisfaction: "assigned penitent"
    and discretion: "\<forall>p. assigned p \<longrightarrow> judgedContrite p"
    and office: "\<forall>p. judgedContrite p \<longrightarrow> declaredFree p"
    and reservation: "\<forall>a p. relievesBySelf a p \<or> cleansesBySelf a p \<longrightarrow> a = god"
    and divineWork: "relievesBySelf god penitent \<and> cleansesBySelf god penitent"
  shows "(assigned penitent \<and> declaredFree penitent) \<and> (relievesBySelf god penitent \<and> cleansesBySelf god penitent) \<and> \<not> relievesBySelf priest penitent \<and> \<not> cleansesBySelf priest penitent"
proof -
 have minister: "assigned penitent \<and> declaredFree penitent"
   by (rule binding_a_person_to_satisfaction_can_itself_declare_that_guilt_is_already_forgiven[where penitent=penitent and assigned=assigned and judgedContrite=judgedContrite and declaredFree=declaredFree, OF satisfaction discretion office])
 show ?thesis using minister divineWork reservation persons by blast
qed

lemma charity_and_estrangement_distinguish_the_cases_of_ecclesial_remission_and_retention:
  fixes converted estranged saint :: "'person"
    and joined knowsPhysically sharesCommunion :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and remitted retained :: "'person \<Rightarrow> bool"
  assumes conversion: "joined converted saint"
    and unacquainted: "\<not> knowsPhysically converted saint"
    and bond: "\<forall>a b. joined a b \<longrightarrow> sharesCommunion a b"
    and separated: "\<not> sharesCommunion estranged saint"
    and remission: "\<forall>p. sharesCommunion p saint \<longrightarrow> remitted p"
    and retention: "\<forall>p. \<not> sharesCommunion p saint \<longrightarrow> retained p"
    and exclusive: "\<forall>p. retained p \<longrightarrow> \<not> remitted p"
  shows "(remitted converted \<and> \<not> knowsPhysically converted saint) \<and> (retained estranged \<and> \<not> remitted estranged) \<and> converted \<noteq> estranged \<and> \<not> (\<forall>p. remitted p \<longrightarrow> knowsPhysically p saint)"
proof -
 have part: "sharesCommunion converted saint \<and> \<not> (\<forall>a b. sharesCommunion a b \<longrightarrow> knowsPhysically a b)"
  by (rule spiritual_communion_in_charity_can_hold_in_the_absence_of_bodily_acquaintance[where penitent=converted and saint=saint and joined=joined and knowsPhysically=knowsPhysically and sharesCommunion=sharesCommunion, OF conversion unacquainted bond])
 show ?thesis using part separated remission retention exclusive unacquainted by metis
qed

lemma the_gospel_commission_gives_the_priest_two_real_ministerial_powers_while_god_cleanses_by_his_own_power:
  fixes god priest :: "'agent"
    and penitent :: "'person"
    and assigned judgedContrite declaredFree :: "'person \<Rightarrow> bool"
    and relievesBySelf cleansesBySelf :: "'agent \<Rightarrow> 'person \<Rightarrow> bool"
    and commissioned mayLoose mayBind :: "'agent \<Rightarrow> bool"
  assumes different: "priest \<noteq> god"
    and satisfaction: "assigned penitent"
    and judgmentRule: "\<forall>p. assigned p \<longrightarrow> judgedContrite p"
    and office: "\<forall>p. judgedContrite p \<longrightarrow> declaredFree p"
    and reservation: "\<forall>a p. relievesBySelf a p \<or> cleansesBySelf a p \<longrightarrow> a = god"
    and divineWork: "relievesBySelf god penitent \<and> cleansesBySelf god penitent"
    and grant: "commissioned priest"
    and keys: "\<forall>a. commissioned a \<longrightarrow> mayLoose a \<and> mayBind a"
  shows "(mayLoose priest \<and> mayBind priest) \<and> (declaredFree penitent \<and> \<not> cleansesBySelf priest penitent) \<and> (relievesBySelf god penitent \<and> cleansesBySelf god penitent) \<and> \<not> (\<forall>a. mayLoose a \<longrightarrow> cleansesBySelf a penitent)"
proof -
 have distinction: "(assigned penitent \<and> declaredFree penitent) \<and> (relievesBySelf god penitent \<and> cleansesBySelf god penitent) \<and> \<not> relievesBySelf priest penitent \<and> \<not> cleansesBySelf priest penitent"
  by (rule a_priestly_declaration_of_remission_does_not_confer_the_power_of_inward_cleansing_by_oneself[where god=god and priest=priest and penitent=penitent and assigned=assigned and judgedContrite=judgedContrite and declaredFree=declaredFree and relievesBySelf=relievesBySelf and cleansesBySelf=cleansesBySelf, OF different satisfaction judgmentRule office reservation divineWork])
 show ?thesis using distinction grant keys by blast
qed

lemma isaacs_intention_to_bless_the_elder_does_not_determine_the_recipient_of_the_blessing:
  fixes isaac jacob esau :: "'person"
    and preferred granted :: "'person \<Rightarrow> 'person"
    and deservesBlessing :: "'person \<Rightarrow> bool"
  assumes elder: "preferred isaac = esau"
    and younger: "granted isaac = jacob"
    and brothers: "jacob \<noteq> esau"
    and divineChoice: "deservesBlessing jacob"
  shows "(deservesBlessing (granted isaac) \<and> preferred isaac \<noteq> granted isaac) \<and> \<not> (\<forall>m. granted m = preferred m)"
  using assms by metis

lemma the_unworthy_prophet_and_the_virtuous_unordained_person_test_opposite_claims_about_personal_merit:
  fixes caiaphas layperson priest :: "'person"
    and highPriest prophesies good ordained commonBlessing officialBlessing :: "'person \<Rightarrow> bool"
  assumes office: "highPriest caiaphas"
    and utterance: "prophesies caiaphas"
    and life: "\<not> good caiaphas"
    and virtue: "good layperson"
    and lay: "\<not> ordained layperson"
    and shared: "\<forall>p. good p \<longrightarrow> commonBlessing p"
    and proper: "\<forall>p. officialBlessing p \<longrightarrow> ordained p"
    and ministry: "officialBlessing priest"
  shows "\<not> (\<forall>p. highPriest p \<longrightarrow> prophesies p \<longrightarrow> good p) \<and> \<not> (\<forall>p. good p \<longrightarrow> officialBlessing p) \<and> (commonBlessing layperson \<and> \<not> officialBlessing layperson)"
proof -
 have prophetic: "\<not> (\<forall>p. highPriest p \<longrightarrow> prophesies p \<longrightarrow> good p)"
  by (rule caiaphas_refutes_inference_from_gift_to_merit[where caiaphas=caiaphas and prophesies=prophesies and goodLife=good and highPriest=highPriest, OF office utterance life])
 have distinction: "commonBlessing layperson \<and> \<not> officialBlessing layperson"
  using the_blessing_common_to_the_good_and_the_blessing_reserved_to_office_have_different_conditions[where layperson=layperson and priest=priest and good=good and ordained=ordained and commonBlessing=commonBlessing and officialBlessing=officialBlessing, OF virtue lay shared proper ministry] by blast
 show ?thesis using prophetic distinction virtue by blast
qed

lemma the_priests_will_and_the_disposition_of_the_person_seeking_blessing_are_distinct_conditions:
  fixes ready other :: "'recipient"
    and ministersWill :: "'minister \<Rightarrow> bool"
    and preparedForBlessing :: "'recipient \<Rightarrow> bool"
    and receives :: "'minister \<Rightarrow> 'recipient \<Rightarrow> bool"
  assumes first: "preparedForBlessing ready"
    and second: "\<not> preparedForBlessing other"
    and underTheOffice: "\<forall>m r. receives m r \<longleftrightarrow> preparedForBlessing r"
  shows "(\<forall>m n r. receives m r \<longleftrightarrow> receives n r) \<and> (\<forall>m. receives m ready \<and> \<not> receives m other) \<and> (\<forall>m. ministersWill m \<longrightarrow> \<not> receives m other)"
  using assms by blast

lemma lack_of_one_key_excludes_having_both_but_leaves_open_whether_every_priest_has_the_other_key:
  fixes scholar novice :: "'person"
    and knows ordained discernment :: "'person \<Rightarrow> bool"
  assumes expert: "knows scholar"
    and lay: "\<not> ordained scholar"
    and priest: "ordained novice"
    and ignorant: "\<not> knows novice"
    and office: "\<forall>p. discernment p \<longrightarrow> ordained p"
    and skill: "\<forall>p. discernment p \<longrightarrow> knows p"
  shows "\<not> (\<exists>other::'person \<Rightarrow> bool. \<forall>p. ordained p \<longrightarrow> discernment p \<and> other p) \<and> (\<exists>other::'person \<Rightarrow> bool. \<forall>p. ordained p \<longrightarrow> other p) \<and> (\<exists>other::'person \<Rightarrow> bool. \<not> (\<forall>p. ordained p \<longrightarrow> other p))"
proof -
 note distinction = ordination_and_expertise_are_distinct_conditions_of_the_key_of_discernment[where scholar=scholar and novice=novice and knows=knows and ordained=ordained and key=discernment, OF expert lay priest ignorant office skill]
 have missing: "\<not> discernment novice" using distinction by blast
 have pair: "\<forall>other. \<not> (\<forall>p. ordained p \<longrightarrow> discernment p \<and> other p)" using priest missing by blast
 have broad: "\<exists>other. \<forall>p. ordained p \<longrightarrow> other p" by (rule exI[where x=ordained]) simp
 have narrow: "\<exists>other. \<not> (\<forall>p. ordained p \<longrightarrow> other p)" apply (rule exI[where x=discernment]) using missing priest by blast
 show ?thesis using pair broad narrow by blast
qed

lemma the_priest_who_wears_the_sign_and_needs_an_offering_for_himself_is_distinct_from_the_one_who_removes_sins_by_himself:
  fixes highPriest minister :: "'person"
    and removesBySelf needsOwnOffering holdsOffice :: "'person \<Rightarrow> bool"
  assumes truePriest: "removesBySelf highPriest"
    and needsNone: "\<forall>p. removesBySelf p \<longrightarrow> \<not> needsOwnOffering p"
    and office: "holdsOffice minister"
    and ownFault: "needsOwnOffering minister"
  shows "(removesBySelf highPriest \<and> \<not> needsOwnOffering highPriest) \<and> (holdsOffice minister \<and> \<not> removesBySelf minister) \<and> minister \<noteq> highPriest \<and> \<not> (\<forall>p. holdsOffice p \<longrightarrow> removesBySelf p)"
  using assms by metis

lemma sharing_peters_judicial_commission_and_needing_ecclesial_communion_distinguish_the_ministers_from_the_recipients:
  fixes peter other separated :: "'person"
    and named authority outside absolved admitted :: "'person \<Rightarrow> bool"
  assumes address: "named peter"
    and commission: "authority peter"
    and others: "authority other"
    and different: "other \<noteq> peter"
    and secession: "outside separated"
    and unity: "\<forall>p. outside p \<longrightarrow> \<not> absolved p \<and> \<not> admitted p"
  shows "(named peter \<and> authority peter) \<and> \<not> (\<forall>p. authority p \<longrightarrow> p = peter) \<and> (outside separated \<and> \<not> absolved separated \<and> \<not> admitted separated)"
proof -
 note broader = the_special_address_to_peter_can_signify_ecclesial_unity_while_other_apostles_share_judicial_power[where peter=peter and other=other and expresslyAddressed=named and judicialPower=authority, OF address commission others different]
 show ?thesis using broader secession unity by blast
qed

lemma a_ministers_fault_and_the_recipients_receiving_a_blessing_can_coincide_with_divine_disapproval_of_the_minister:
  fixes minister recipient :: "'person"
    and act :: "'act"
    and priest authority apostolic worthyUse :: "'person \<Rightarrow> bool"
    and ministerOf recipientOf :: "'act \<Rightarrow> 'person"
    and receivesGrace incursJudgment :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
  assumes ordination: "priest minister"
    and grant: "\<forall>p. priest p \<longrightarrow> authority p"
    and failure: "\<not> apostolic minister"
    and worthy: "\<forall>p. worthyUse p \<longrightarrow> apostolic p"
    and gives: "ministerOf act = minister"
    and asks: "recipientOf act = recipient"
    and distinct: "minister \<noteq> recipient"
    and reception: "receivesGrace recipient act"
    and curse: "\<forall>x. \<not> worthyUse (ministerOf x) \<longrightarrow> incursJudgment (ministerOf x) x"
  shows "authority minister \<and> (incursJudgment minister act \<and> receivesGrace recipient act) \<and> ministerOf act \<noteq> recipientOf act \<and> \<not> (\<forall>x y. incursJudgment (ministerOf x) x \<longrightarrow> \<not> receivesGrace y x)"
proof -
 note holder = an_unworthy_holder_of_office_can_possess_authority_without_exercising_it_worthily[where unworthy=minister and priest=priest and authority=authority and apostolic=apostolic and worthyUse=worthyUse, OF ordination grant failure worthy]
 show ?thesis using holder gives asks distinct reception curse by metis
qed

lemma the_accusers_remaining_fault_in_john_is_criminal_on_the_quoted_premise_that_the_ceremonies_have_removed_every_venial_one:
  fixes accuser eligible :: "'person \<Rightarrow> bool"
    and remains cleared :: "'person \<Rightarrow> 'fault \<Rightarrow> bool"
    and venial criminal :: "'fault \<Rightarrow> bool"
  assumes remaining: "\<forall>p. accuser p \<longrightarrow> (\<exists>f. remains p f)"
    and classes: "\<forall>f. venial f \<or> criminal f"
    and ceremonies: "\<forall>p f. accuser p \<longrightarrow> venial f \<longrightarrow> cleared p f"
    and effect: "\<forall>p f. cleared p f \<longrightarrow> \<not> remains p f"
    and qualification: "\<forall>p. eligible p \<longrightarrow> \<not> (\<exists>f. criminal f \<and> remains p f)"
    and scene: "\<forall>p. eligible p \<longrightarrow> accuser p"
  shows "(\<forall>p f. accuser p \<longrightarrow> remains p f \<longrightarrow> criminal f \<and> \<not> venial f) \<and> (\<forall>p. accuser p \<longrightarrow> (\<exists>f. criminal f \<and> remains p f)) \<and> \<not> (\<exists>p. eligible p)"
proof -
 have classify: "\<And>p f. accuser p \<Longrightarrow> remains p f \<Longrightarrow> criminal f \<and> \<not> venial f" using classes ceremonies effect by blast
 have serious: "\<forall>p. accuser p \<longrightarrow> (\<exists>f. criminal f \<and> remains p f)" using remaining classify by blast
 note verdict = the_accusers_in_the_gospel_do_not_supply_a_qualified_agent_to_cast_the_first_stone[where accuser=accuser and guilty="\<lambda>p. \<exists>f. criminal f \<and> remains p f" and eligible=eligible, OF serious qualification scene]
 show ?thesis using classify serious verdict by blast
qed

lemma the_permission_to_reinstate_and_the_local_bar_to_reinstatement_can_both_hold_under_the_quoted_reservation:
  fixes peter abusive ordinary :: "'case"
    and pardoned restored claimAsRight abuseAbsent permitted decree :: "'case \<Rightarrow> bool"
  assumes precedent: "pardoned peter \<and> restored peter"
    and forgiven: "pardoned abusive"
    and presumption: "claimAsRight abusive"
    and restriction: "\<forall>c. claimAsRight c \<longrightarrow> \<not> restored c"
    and localConditions: "abuseAbsent ordinary \<and> \<not> decree ordinary"
    and ordinaryPermission: "\<forall>c. abuseAbsent c \<longrightarrow> \<not> decree c \<longrightarrow> permitted c"
  shows "(\<exists>c. pardoned c \<and> restored c) \<and> (\<exists>c. pardoned c \<and> \<not> restored c) \<and> permitted ordinary \<and> \<not> (\<forall>c. pardoned c \<longrightarrow> restored c) \<and> \<not> (\<forall>c. pardoned c \<longrightarrow> \<not> restored c)"
proof -
 note cases = peters_restoration_after_a_fall_does_not_make_restoration_a_right_in_every_case[where peter=peter and abusive=abusive and pardoned=pardoned and restored=restored and claimAsRight=claimAsRight, OF precedent forgiven presumption restriction]
 show ?thesis using cases precedent ordinaryPermission localConditions by blast
qed

lemma the_contrast_with_the_accusers_who_withdrew_reaches_judges_who_proceed_while_leaving_their_own_fault_unexamined:
  fixes judge :: "'person"
    and accuser proceeds examinesOwn recognisesBarrier selfCondemns :: "'person \<Rightarrow> bool"
  assumes withdraw: "\<forall>p. accuser p \<longrightarrow> recognisesBarrier p \<and> \<not> proceeds p"
    and binds: "proceeds judge"
    and unexamined: "\<not> examinesOwn judge"
    and principle: "\<forall>p. proceeds p \<longrightarrow> \<not> examinesOwn p \<longrightarrow> selfCondemns p"
  shows "selfCondemns judge \<and> \<not> accuser judge \<and> (\<forall>p. accuser p \<longrightarrow> recognisesBarrier p \<and> p \<noteq> judge) \<and> \<not> (\<forall>p. proceeds p \<longrightarrow> examinesOwn p)"
  using assms by metis

lemma the_masters_three_losses_under_a_deserved_exclusion_distinguish_reduced_help_from_increased_permission_to_assail:
  fixes before exclusion :: "'stage"
    and deserved lacksSuffrages :: "'stage \<Rightarrow> bool"
    and assistance safeguard scopeOfAdversary :: "'stage \<Rightarrow> nat"
  assumes fit: "deserved exclusion"
    and ecclesial: "\<forall>s. deserved s \<longrightarrow> lacksSuffrages s"
    and firstLoss: "\<forall>s. lacksSuffrages s \<longrightarrow> assistance s < assistance before"
    and secondLoss: "\<forall>s. lacksSuffrages s \<longrightarrow> safeguard s < safeguard before"
    and thirdLoss: "\<forall>s. lacksSuffrages s \<longrightarrow> scopeOfAdversary before < scopeOfAdversary s"
  shows "(lacksSuffrages exclusion \<and> assistance exclusion < assistance before \<and> safeguard exclusion < safeguard before \<and> scopeOfAdversary before < scopeOfAdversary exclusion) \<and> before \<noteq> exclusion"
proof -
  have loss: "lacksSuffrages exclusion" using fit ecclesial by blast
  have assistance: "assistance exclusion < assistance before" using loss firstLoss by blast
  have guard: "safeguard exclusion < safeguard before" using loss secondLoss by blast
  have scope: "scopeOfAdversary before < scopeOfAdversary exclusion" using loss thirdLoss by blast
  have distinct: "before \<noteq> exclusion" using assistance by auto
  show ?thesis using loss assistance guard scope distinct by blast
qed

lemma a_reconciled_person_supplies_a_limit_to_inferring_irrevocable_ruin_from_the_increased_exposure_to_temptation:
  fixes penitent :: "'person"
    and censured restored :: "'stage"
    and exposed repents reunited :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
    and beyondReturn :: "'person \<Rightarrow> bool"
  assumes penalty: "exposed penitent censured"
    and turn: "repents penitent restored"
    and readmit: "\<forall>p s. repents p s \<longrightarrow> reunited p s"
    and lost: "\<forall>p. beyondReturn p \<longrightarrow> (\<forall>s. \<not> reunited p s)"
    and separated: "\<not> reunited penitent censured"
  shows "(exposed penitent censured \<and> reunited penitent restored \<and> \<not> beyondReturn penitent) \<and> censured \<noteq> restored \<and> \<not> (\<forall>p s. exposed p s \<longrightarrow> beyondReturn p)"
  using assms by metis

lemma a_new_fault_of_contempt_cannot_retroactively_make_an_unmerited_sentence_just_when_it_was_pronounced:
  fixes proper mistaken :: "'sentence"
    and earlier later :: "'stage"
    and issued corresponds ratified :: "'sentence \<Rightarrow> bool"
    and contempt culpable :: "'stage \<Rightarrow> bool"
  assumes valid: "issued proper"
    and fits: "corresponds proper"
    and issue: "issued mistaken"
    and error: "\<not> corresponds mistaken"
    and promise: "\<forall>s. issued s \<longrightarrow> corresponds s \<longrightarrow> ratified s"
    and requiresFit: "\<forall>s. ratified s \<longrightarrow> corresponds s"
    and innocence: "\<not> contempt earlier"
    and response: "contempt later"
    and newFault: "\<forall>t. contempt t \<longrightarrow> culpable t"
  shows "(ratified proper \<and> \<not> ratified mistaken \<and> culpable later) \<and> earlier \<noteq> later \<and> \<not> (culpable later \<longrightarrow> ratified mistaken)"
proof -
  note test = a_mistaken_sentence_cannot_supply_the_merit_required_for_heavenly_ratification[where accurate=proper and mistaken=mistaken and issued=issued and corresponds=corresponds and ratified=ratified, OF valid fits issue error promise requiresFit]
  have guilt: "culpable later" using response newFault by blast
  show ?thesis using test guilt innocence response by blast
qed

end
