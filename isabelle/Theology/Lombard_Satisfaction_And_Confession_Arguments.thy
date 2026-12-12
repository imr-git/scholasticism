theory Lombard_Satisfaction_And_Confession_Arguments
  imports Lombard_Repentance_And_Undivided_Conversion_Arguments
begin

lemma a_good_work_can_be_a_worthy_fruit_without_being_adequate_satisfaction_for_a_given_offense:
  fixes small :: "'work"
    and worthy adequate :: "'work \<Rightarrow> bool"
    and measure :: "'work \<Rightarrow> nat"
    and required :: "nat"
  assumes good: "worthy small"
    and shortfall: "measure small < required"
    and threshold: "\<forall>w. adequate w \<longrightarrow> required \<le> measure w"
  shows "worthy small \<and> \<not> adequate small"
  using assms by (metis not_le)

lemma different_gravity_can_require_different_measures_of_satisfaction_for_the_same_kind_of_work:
  fixes amount lesser greater :: "nat"
  assumes enough: "lesser \<le> amount"
    and shortfall: "amount < greater"
  shows "lesser \<le> amount \<and> \<not> greater \<le> amount"
  using assms by auto

lemma the_purpose_to_confess_can_precede_the_spoken_act_while_binding_the_penitent_when_it_becomes_possible:
  fixes turn occasion :: "'stage"
    and contrite intends available uttered forgiven obliged :: "'stage \<Rightarrow> bool"
  assumes inward: "contrite turn"
    and purpose: "intends turn"
    and beforeSpeech: "\<not> uttered turn"
    and mercy: "\<forall>t. contrite t \<longrightarrow> intends t \<longrightarrow> forgiven t"
    and later: "available occasion"
    and precept: "\<forall>t. available t \<longrightarrow> obliged t"
  shows "(forgiven turn \<and> \<not> uttered turn) \<and> obliged occasion"
  using assms by metis

lemma an_obligation_to_confess_to_a_priest_when_available_is_consistent_with_prior_inward_remission:
  fixes inward meeting :: "'stage"
    and contrite intends priestHere confessed forgiven due :: "'stage \<Rightarrow> bool"
  assumes heart: "contrite inward"
    and purpose: "intends inward"
    and unspoken: "\<not> confessed inward"
    and mercy: "\<forall>t. contrite t \<longrightarrow> intends t \<longrightarrow> forgiven t"
    and opportunity: "priestHere meeting"
    and precept: "\<forall>t. priestHere t \<longrightarrow> due t"
  shows "forgiven inward \<and> due meeting \<and> \<not> (\<forall>t. forgiven t \<longrightarrow> confessed t)"
proof -
  have earlier: "(forgiven inward \<and> \<not> confessed inward) \<and> due meeting"
    by (rule the_purpose_to_confess_can_precede_the_spoken_act_while_binding_the_penitent_when_it_becomes_possible[where turn=inward and occasion=meeting and contrite=contrite and intends=intends and available=priestHere and uttered=confessed and forgiven=forgiven and obliged=due, OF heart purpose unspoken mercy opportunity precept])
  show ?thesis using earlier by blast
qed

lemma the_two_temporal_uses_of_penance_preserve_baptism_and_the_later_need_for_reconciliation:
  fixes prior later :: "'case"
    and preBaptism postBaptism grave requiresPenance requiresBaptism requiresReconciliation :: "'case \<Rightarrow> bool"
  assumes earlier: "preBaptism prior"
    and laterFault: "postBaptism later"
    and weight: "grave later"
    and peter: "\<forall>x. preBaptism x \<longrightarrow> requiresPenance x \<and> requiresBaptism x"
    and discipline: "\<forall>x. postBaptism x \<longrightarrow> grave x \<longrightarrow> requiresPenance x \<and> requiresReconciliation x"
  shows "(requiresPenance prior \<and> requiresBaptism prior) \<and> (requiresPenance later \<and> requiresReconciliation later)"
  using assms by metis

lemma a_personal_command_to_show_oneself_is_not_fulfilled_by_a_representative_appearing_alone:
  fixes penitent representative :: "'person"
    and appears meetsPersonalRequirement :: "'person \<Rightarrow> bool"
  assumes present: "appears representative"
    and absent: "\<not> appears penitent"
    and appearance: "\<forall>p. meetsPersonalRequirement p \<longrightarrow> appears p"
  shows "\<not> meetsPersonalRequirement penitent \<and> \<not> (\<forall>p q. appears q \<longrightarrow> meetsPersonalRequirement p)"
  using assms by metis

lemma an_unrecorded_act_can_have_occurred_so_ambroses_report_of_peters_tears_does_not_exclude_confession:
  fixes confession anotherAct :: "'episode"
    and occurred recorded :: "'episode \<Rightarrow> bool"
  assumes silence: "\<not> recorded confession"
    and omission: "occurred anotherAct \<and> \<not> recorded anotherAct"
  shows "\<not> (\<forall>e. \<not> recorded e \<longrightarrow> \<not> occurred e) \<and> \<not> recorded confession"
  using assms by metis

lemma telling_god_a_fault_already_known_cannot_be_what_first_informs_him_of_it:
  fixes fault :: "'fault"
    and knownWhenDone knownBeforeSpeech tellsGod :: "'fault \<Rightarrow> bool"
  assumes divineWitness: "knownWhenDone fault"
    and continuity: "\<forall>f. knownWhenDone f \<longrightarrow> knownBeforeSpeech f"
    and confession: "tellsGod fault"
  shows "knownBeforeSpeech fault \<and> \<not> (\<forall>f. tellsGod f \<longrightarrow> \<not> knownBeforeSpeech f)"
  using assms by metis

lemma private_disclosure_to_a_priest_reconciles_the_duty_to_confess_with_the_rejection_of_universal_publicity:
  fixes privateConfession :: "'disclosure"
    and toPriest public meetsDuty :: "'disclosure \<Rightarrow> bool"
  assumes priest: "toPriest privateConfession"
    and privacy: "\<not> public privateConfession"
    and sufficient: "\<forall>d. toPriest d \<longrightarrow> meetsDuty d"
  shows "meetsDuty privateConfession \<and> \<not> (\<forall>d. meetsDuty d \<longrightarrow> public d)"
  using assms by metis

lemma public_scandal_can_call_for_a_public_remedy_without_making_every_fault_a_case_for_public_exposure:
  fixes scandal hidden :: "'fault"
    and publicScandal useful publicPenance confidential :: "'fault \<Rightarrow> bool"
  assumes harm: "publicScandal scandal"
    and discernment: "useful scandal"
    and instruction: "\<forall>f. publicScandal f \<longrightarrow> useful f \<longrightarrow> publicPenance f"
    and privacy: "confidential hidden"
    and limit: "\<forall>f. confidential f \<longrightarrow> \<not> publicPenance f"
  shows "publicPenance scandal \<and> \<not> publicPenance hidden \<and> scandal \<noteq> hidden"
  using assms by metis

lemma unrestricted_self_reconciliation_would_contradict_the_restriction_of_the_keys_to_the_officeholder:
  fixes layperson :: "'person"
    and isMinister canReconcile :: "'person \<Rightarrow> bool"
  assumes lay: "\<not> isMinister layperson"
    and keys: "\<forall>p. canReconcile p \<longrightarrow> isMinister p"
  shows "\<not> canReconcile layperson \<and> \<not> (\<forall>p. canReconcile p)"
  using assms by metis

lemma a_companion_can_receive_an_emergency_confession_without_possessing_the_power_of_the_keys:
  fixes companion :: "'person"
    and requiredWitness hasKeys :: "'person \<Rightarrow> bool"
    and priestUnavailable graveDanger desiresPriest :: "bool"
  assumes necessity: "priestUnavailable"
    and urgency: "graveDanger"
    and desire: "desiresPriest"
    and substitute: "priestUnavailable \<longrightarrow> graveDanger \<longrightarrow> desiresPriest \<longrightarrow> requiredWitness companion"
    and lay: "\<not> hasKeys companion"
  shows "requiredWitness companion \<and> \<not> (\<forall>p. requiredWitness p \<longrightarrow> hasKeys p)"
  using assms by metis

lemma ordinary_grave_fault_and_the_exception_for_venial_fault_differ_even_when_a_priest_is_available:
  fixes grave daily :: "'fault"
    and priestAvailable contempt :: "bool"
    and graveKind venial :: "'fault \<Rightarrow> bool"
    and requiresPriest peerSuffices :: "'fault \<Rightarrow> bool"
  assumes opportunity: "priestAvailable"
    and respect: "\<not> contempt"
    and serious: "graveKind grave"
    and light: "venial daily"
    and normal: "\<forall>f. graveKind f \<longrightarrow> priestAvailable \<longrightarrow> requiresPriest f"
    and permission: "\<forall>f. venial f \<longrightarrow> priestAvailable \<longrightarrow> \<not> contempt \<longrightarrow> peerSuffices f"
    and exclusive: "\<forall>f. requiresPriest f \<longrightarrow> \<not> peerSuffices f"
  shows "requiresPriest grave \<and> \<not> peerSuffices grave \<and> peerSuffices daily"
  using assms by metis

lemma the_duty_of_recalling_an_already_confessed_fault_does_not_itself_require_repeating_oral_confession:
  fixes fault :: "'fault"
    and onceConfessed ongoingRecollection repeatRequired :: "'fault \<Rightarrow> bool"
  assumes firstTime: "onceConfessed fault"
    and recall: "\<forall>f. onceConfessed f \<longrightarrow> ongoingRecollection f"
    and suffices: "\<forall>f. onceConfessed f \<longrightarrow> \<not> repeatRequired f"
  shows "ongoingRecollection fault \<and> \<not> (\<forall>f. ongoingRecollection f \<longrightarrow> repeatRequired f)"
  using assms by metis

lemma concealment_for_the_sake_of_appearing_just_excludes_the_humility_required_for_hope_of_pardon:
  fixes penitent :: "'person"
    and concealsForRepute prideOrHypocrisy humble entitledToHope :: "'person \<Rightarrow> bool"
  assumes motive: "concealsForRepute penitent"
    and origin: "\<forall>p. concealsForRepute p \<longrightarrow> prideOrHypocrisy p"
    and opposed: "\<forall>p. prideOrHypocrisy p \<longrightarrow> \<not> humble p"
    and condition: "\<forall>p. entitledToHope p \<longrightarrow> humble p"
  shows "\<not> humble penitent \<and> \<not> entitledToHope penitent"
  using assms by metis

lemma the_use_of_confession_for_judgment_and_satisfaction_can_continue_after_inward_remission:
  fixes penitent :: "'case"
    and remitted disclosed priestCanJudge satisfactionRendered moreHumbleAndCareful :: "'case \<Rightarrow> bool"
  assumes pardon: "remitted penitent"
    and act: "disclosed penitent"
    and information: "\<forall>c. disclosed c \<longrightarrow> priestCanJudge c"
    and shame: "\<forall>c. disclosed c \<longrightarrow> satisfactionRendered c"
    and formation: "\<forall>c. disclosed c \<longrightarrow> moreHumbleAndCareful c"
  shows "remitted penitent \<and> (priestCanJudge penitent \<and> satisfactionRendered penitent \<and> moreHumbleAndCareful penitent) \<and> \<not> (\<forall>c. remitted c \<longrightarrow> \<not> disclosed c)"
  using assms by metis

lemma an_inward_resolve_can_be_heard_by_god_before_the_same_fault_is_acknowledged_to_a_human_listener:
  fixes resolve :: "'moment"
    and intends outward divineHearing humanHearing :: "'moment \<Rightarrow> bool"
  assumes psalm: "intends resolve"
    and futureSpeech: "\<not> outward resolve"
    and interior: "\<forall>t. intends t \<longrightarrow> divineHearing t"
    and voice: "\<forall>t. humanHearing t \<longrightarrow> outward t"
  shows "divineHearing resolve \<and> \<not> humanHearing resolve"
  using assms by metis

lemma cleansing_on_the_way_to_the_priests_excludes_their_prior_encounter_as_a_necessary_condition_of_the_healing:
  fixes onWay :: "'stage"
    and healed metPriest :: "'stage \<Rightarrow> bool"
  assumes healing: "healed onWay"
    and journey: "\<not> metPriest onWay"
  shows "(\<exists>s. healed s \<and> \<not> metPriest s) \<and> \<not> (\<forall>s. healed s \<longrightarrow> metPriest s)"
  using assms by metis

lemma the_lazarus_reading_makes_spiritual_life_a_prerequisite_for_the_external_act_of_confession:
  fixes confesses raised released :: "'person \<Rightarrow> bool"
  assumes livingVoice: "\<forall>p. confesses p \<longrightarrow> raised p"
    and lifeOfSoul: "\<forall>p. raised p \<longrightarrow> released p"
  shows "(\<forall>p. confesses p \<longrightarrow> released p) \<and> \<not> (\<exists>p. confesses p \<and> \<not> released p)"
  using assms by metis

lemma making_private_repentance_unconditionally_sufficient_would_leave_no_case_for_the_office_of_the_keys:
  fixes caseNeedingKeys :: "'case"
    and privateAloneSuffices keysNecessary :: "'case \<Rightarrow> bool"
  assumes institution: "keysNecessary caseNeedingKeys"
    and exclusive: "\<forall>c. privateAloneSuffices c \<longrightarrow> \<not> keysNecessary c"
  shows "\<not> privateAloneSuffices caseNeedingKeys \<and> \<not> (\<forall>c. privateAloneSuffices c)"
  using assms by metis

lemma inward_suffering_can_satisfy_the_quoted_minimum_penalty_without_a_temporally_prior_outward_penalty:
  fixes contrition :: "'stage"
    and hasInwardPenalty hasOutwardPenalty paysSomePenalty :: "'stage \<Rightarrow> bool"
  assumes sorrow: "hasInwardPenalty contrition"
    and noExterior: "\<not> hasOutwardPenalty contrition"
    and some: "\<forall>s. hasInwardPenalty s \<longrightarrow> paysSomePenalty s"
  shows "paysSomePenalty contrition \<and> \<not> (\<forall>s. paysSomePenalty s \<longrightarrow> hasOutwardPenalty s)"
  using assms by metis

lemma the_displeasure_at_sin_expressed_in_penitential_confession_implies_the_prior_help_of_the_spirit:
  fixes penitent :: "'person"
    and confessesAndRepents displeasedWithFault helpedBySpirit :: "'person \<Rightarrow> bool"
  assumes repentance: "confessesAndRepents penitent"
    and sign: "\<forall>p. confessesAndRepents p \<longrightarrow> displeasedWithFault p"
    and gift: "\<forall>p. displeasedWithFault p \<longrightarrow> helpedBySpirit p"
  shows "helpedBySpirit penitent \<and> \<not> (\<forall>p. confessesAndRepents p \<longrightarrow> \<not> helpedBySpirit p)"
  using assms by metis

lemma deliberate_refusal_of_confession_is_incompatible_with_the_resolve_required_in_repentance:
  fixes subject :: "'person"
    and refuses intendsToConfess trulyRepentant :: "'person \<Rightarrow> bool"
  assumes refusal: "refuses subject"
    and contrary: "\<forall>p. refuses p \<longrightarrow> \<not> intendsToConfess p"
    and resolve: "\<forall>p. trulyRepentant p \<longrightarrow> intendsToConfess p"
  shows "\<not> intendsToConfess subject \<and> \<not> trulyRepentant subject"
  using assms by metis

lemma prosper_allows_contrite_self_judgment_to_change_the_kind_of_penalty_without_conveying_ecclesial_office:
  fixes penitent :: "'person"
    and contrite voluntaryPenance paysTemporal remainsUnderEternal :: "'person \<Rightarrow> bool"
  assumes conversion: "contrite penitent"
    and selfDiscipline: "voluntaryPenance penitent"
    and temporal: "\<forall>p. voluntaryPenance p \<longrightarrow> paysTemporal p"
    and exchange: "\<forall>p. contrite p \<longrightarrow> paysTemporal p \<longrightarrow> \<not> remainsUnderEternal p"
  shows "paysTemporal penitent \<and> \<not> remainsUnderEternal penitent"
  using assms by metis

lemma leos_order_of_satisfaction_and_reconciliation_distinguishes_admission_to_communion_from_assigning_a_remedy:
  fixes prescription returnToCommunion :: "'stage"
    and purified assignsSatisfaction readmits :: "'stage \<Rightarrow> bool"
  assumes prescribed: "assignsSatisfaction prescription"
    and unfinished: "\<not> purified prescription"
    and cleansed: "purified returnToCommunion"
    and office: "\<forall>t. purified t \<longrightarrow> readmits t"
    and ordered: "\<forall>t. readmits t \<longrightarrow> purified t"
  shows "(assignsSatisfaction prescription \<and> \<not> readmits prescription) \<and> readmits returnToCommunion"
  using assms by metis

lemma the_need_for_the_churchs_help_excludes_the_sufficiency_of_the_public_offenders_effort_alone:
  fixes penitent :: "'person"
    and restored aidedByChurch actsAlone :: "'person \<Rightarrow> bool"
  assumes story: "restored penitent"
    and support: "\<forall>p. restored p \<longrightarrow> aidedByChurch p"
    and alone: "\<forall>p. actsAlone p \<longrightarrow> \<not> aidedByChurch p"
  shows "aidedByChurch penitent \<and> \<not> actsAlone penitent"
  using assms by metis

lemma the_three_parts_required_for_perfected_penance_distinguish_inward_contrition_confession_and_satisfaction:
  fixes penitent :: "'person"
    and heart voice work complete :: "'person \<Rightarrow> bool"
  assumes three: "\<forall>p. complete p \<longrightarrow> heart p \<and> voice p \<and> work p"
    and inward: "heart penitent"
    and acknowledgment: "voice penitent"
    and missingWork: "\<not> work penitent"
  shows "(heart penitent \<and> voice penitent \<and> \<not> complete penitent) \<and> \<not> (\<forall>p. heart p \<longrightarrow> voice p \<longrightarrow> complete p)"
  using assms by metis

lemma the_circumstances_of_a_fault_and_the_injury_to_virtue_give_two_reasons_for_penitential_discernment:
  fixes adam other :: "'person"
    and received culpability :: "'person \<Rightarrow> nat"
    and vice harmsVirtue :: "'person \<Rightarrow> bool"
  assumes more: "received other < received adam"
    and ingratitude: "\<forall>a b. received a < received b \<longrightarrow> culpability a < culpability b"
    and act: "vice adam"
    and damage: "\<forall>p. vice p \<longrightarrow> harmsVirtue p"
  shows "culpability other < culpability adam \<and> harmsVirtue adam"
  using assms by metis

lemma the_order_of_abel_and_his_gifts_supports_assessing_the_donors_inward_disposition:
  fixes one other :: "'offering"
    and amount :: "'offering \<Rightarrow> nat"
    and rightMind acceptable :: "'offering \<Rightarrow> bool"
  assumes equalAmount: "amount one = amount other"
    and first: "rightMind one"
    and second: "\<not> rightMind other"
    and criterion: "\<forall>gift. acceptable gift \<longleftrightarrow> rightMind gift"
  shows "acceptable one \<and> \<not> acceptable other \<and> \<not> (\<forall>a b. amount a = amount b \<longrightarrow> acceptable a \<longrightarrow> acceptable b)"
  using assms by metis

lemma distributing_disclosures_among_confessors_to_conceal_parts_does_not_give_an_integral_disclosure_to_one:
  fixes first second :: "'priest"
    and a b :: "'fault"
    and disclosed :: "'priest \<Rightarrow> 'fault \<Rightarrow> bool"
  assumes toFirst: "disclosed first a"
    and concealedFromFirst: "\<not> disclosed first b"
    and toSecond: "disclosed second b"
    and concealedFromSecond: "\<not> disclosed second a"
  shows "(disclosed first a \<and> disclosed second b) \<and> \<not> (disclosed first a \<and> disclosed first b) \<and> \<not> (disclosed second a \<and> disclosed second b)"
  using assms by metis

lemma the_qualification_on_an_office_concerns_work_that_cannot_be_exercised_without_sin:
  fixes holder :: "'person"
    and staysInOffice officeInseparableFromWrong abandonsWrong genuine canDoIntermediateGood :: "'person \<Rightarrow> bool"
  assumes present: "staysInOffice holder"
    and necessaryWrong: "officeInseparableFromWrong holder"
    and conflict: "\<forall>p. staysInOffice p \<longrightarrow> officeInseparableFromWrong p \<longrightarrow> \<not> abandonsWrong p"
    and conversion: "\<forall>p. genuine p \<longrightarrow> abandonsWrong p"
    and counsel: "canDoIntermediateGood holder"
  shows "\<not> genuine holder \<and> canDoIntermediateGood holder \<and> \<not> (\<forall>p. canDoIntermediateGood p \<longrightarrow> genuine p)"
  using assms by metis

lemma the_requirement_of_personal_penance_before_baptism_is_limited_by_the_use_of_free_choice:
  fixes adult infant :: "'person"
    and hasUse personalRepentanceRequired benefitsFromBaptism :: "'person \<Rightarrow> bool"
  assumes capacity: "hasUse adult"
    and adultCase: "\<forall>p. hasUse p \<longrightarrow> personalRepentanceRequired p"
    and noUse: "\<not> hasUse infant"
    and personalAct: "\<forall>p. personalRepentanceRequired p \<longrightarrow> hasUse p"
    and offered: "benefitsFromBaptism infant"
  shows "personalRepentanceRequired adult \<and> \<not> personalRepentanceRequired infant \<and> \<not> (\<forall>p. benefitsFromBaptism p \<longrightarrow> personalRepentanceRequired p)"
  using assms by metis

lemma a_great_wave_and_gradual_leakage_can_reach_the_same_point_of_shipwreck_by_different_courses:
  fixes wave oneLeak accumulated :: "'occasion"
    and load :: "'occasion \<Rightarrow> nat"
    and capacity :: "nat"
    and sinks :: "'occasion \<Rightarrow> bool"
  assumes waveFlood: "capacity \<le> load wave"
    and single: "load oneLeak < capacity"
    and aggregate: "capacity \<le> load accumulated"
    and criterion: "\<forall>e. sinks e \<longleftrightarrow> capacity \<le> load e"
  shows "sinks wave \<and> \<not> sinks oneLeak \<and> sinks accumulated"
using assms by auto

lemma the_petition_for_forgiveness_requires_the_truth_of_the_professed_forgiveness_of_others:
  fixes sincere unyielding :: "'person"
    and recites forgives truthfulPrayer :: "'person \<Rightarrow> bool"
  assumes says: "recites sincere"
    and otherSays: "recites unyielding"
    and performs: "forgives sincere"
    and refuses: "\<not> forgives unyielding"
    and meaning: "\<forall>p. truthfulPrayer p \<longleftrightarrow> recites p \<and> forgives p"
  shows "truthfulPrayer sincere \<and> \<not> truthfulPrayer unyielding \<and> \<not> (\<forall>p. recites p \<longrightarrow> truthfulPrayer p)"
  using assms by metis

lemma giving_money_from_a_disordered_will_does_not_fulfill_the_prior_requirement_to_offer_ones_mind:
  fixes donor :: "'person"
    and givesMoney deliberatelyPersists hatesSoul offersMind orderedGiving :: "'person \<Rightarrow> bool"
  assumes offering: "givesMoney donor"
    and retained: "deliberatelyPersists donor"
    and hatred: "\<forall>p. deliberatelyPersists p \<longrightarrow> hatesSoul p"
    and opposition: "\<forall>p. hatesSoul p \<longrightarrow> \<not> offersMind p"
    and firstStep: "\<forall>p. orderedGiving p \<longrightarrow> offersMind p"
  shows "givesMoney donor \<and> \<not> offersMind donor \<and> \<not> orderedGiving donor"
proof -
  have result: "(givesMoney donor \<and> \<not> offersMind donor \<and> \<not> orderedGiving donor) \<and> \<not> (\<forall>p. givesMoney p \<longrightarrow> orderedGiving p)"
    by (rule mercy_to_ones_own_soul_is_a_required_first_step_for_the_almsgiving_called_cleansing[where donor=donor and givesMoney=givesMoney and lovesIniquity=deliberatelyPersists and hatesSoul=hatesSoul and mercifulToSelf=offersMind and orderedAlms=orderedGiving, OF offering retained hatred opposition firstStep])
  show ?thesis using result by blast
qed

lemma the_rule_for_daily_faults_qualifies_confession_by_opportunity_and_grave_faults_by_the_required_satisfaction:
  fixes daily grave :: "'case"
    and hasOpportunity confesses contrite prays adequateSatisfaction enoughForCase :: "'case \<Rightarrow> bool"
  assumes dailyRule: "\<forall>x. enoughForCase x \<longrightarrow> contrite x \<and> (hasOpportunity x \<longrightarrow> confesses x)"
    and practice: "enoughForCase daily"
    and access: "hasOpportunity daily"
    and prayer: "prays grave"
    and insufficient: "\<not> adequateSatisfaction grave"
    and graveRule: "enoughForCase grave \<longrightarrow> adequateSatisfaction grave"
  shows "(contrite daily \<and> confesses daily) \<and> (prays grave \<and> \<not> enoughForCase grave) \<and> \<not> (\<forall>x. prays x \<longrightarrow> enoughForCase x)"
  using assms by metis

lemma one_vice_can_damage_all_the_virtues_without_being_identified_with_every_species_of_sin:
  fixes fault other :: "'vice"
    and virtue :: "'virtue"
    and committed :: "'vice \<Rightarrow> bool"
    and damagedBy :: "'vice \<Rightarrow> 'virtue \<Rightarrow> bool"
  assumes known: "committed fault"
    and notCommitted: "\<not> committed other"
    and injury: "\<forall>v. committed v \<longrightarrow> (\<forall>good. damagedBy v good)"
  shows "(\<forall>good. damagedBy fault good) \<and> damagedBy fault virtue \<and> \<not> (\<forall>v. committed v)"
  using assms by metis

lemma the_penitents_complete_avowal_can_make_the_mortal_fault_pardonable_before_full_purification:
  fixes fault :: "'fault"
    and confessed :: "'fault \<Rightarrow> bool"
    and overcomesShame offersSatisfaction :: "bool"
    and mortalWhenDone pardonableNow fullyPurged :: "'fault \<Rightarrow> bool"
  assumes complete: "\<forall>f. mortalWhenDone f \<longrightarrow> confessed f"
    and cost: "overcomesShame"
    and avowal: "overcomesShame \<longrightarrow> (\<forall>f. mortalWhenDone f \<longrightarrow> confessed f) \<longrightarrow> offersSatisfaction"
    and effect: "\<forall>f. mortalWhenDone f \<longrightarrow> confessed f \<longrightarrow> offersSatisfaction \<longrightarrow> pardonableNow f"
    and grave: "mortalWhenDone fault"
    and remaining: "\<not> fullyPurged fault"
  shows "offersSatisfaction \<and> pardonableNow fault \<and> \<not> (\<forall>f. pardonableNow f \<longrightarrow> fullyPurged f)"
  using assms by blast

lemma abolishing_compulsory_publication_can_strictly_extend_access_to_the_same_priestly_confession:
  fixes reluctant :: "'person"
    and confession :: "'person \<Rightarrow> 'disclosure"
    and toPriest public meetsDuty :: "'disclosure \<Rightarrow> bool"
    and willingIfPrivate willingIfPublic :: "'person \<Rightarrow> bool"
  assumes priest: "toPriest (confession reluctant)"
    and privacy: "\<not> public (confession reluctant)"
    and sufficient: "\<forall>d. toPriest d \<longrightarrow> meetsDuty d"
    and inclusion: "\<forall>p. willingIfPublic p \<longrightarrow> willingIfPrivate p"
    and comes: "willingIfPrivate reluctant"
    and deterred: "\<not> willingIfPublic reluctant"
  shows "(\<forall>p. willingIfPublic p \<longrightarrow> willingIfPrivate p) \<and> (\<exists>p. willingIfPrivate p \<and> \<not> willingIfPublic p \<and> meetsDuty (confession p)) \<and> \<not> (\<forall>d. meetsDuty d \<longrightarrow> public d)"
proof -
  have priv: "meetsDuty (confession reluctant) \<and> \<not> (\<forall>d. meetsDuty d \<longrightarrow> public d)"
    by (rule private_disclosure_to_a_priest_reconciles_the_duty_to_confess_with_the_rejection_of_universal_publicity[where privateConfession="confession reluctant" and toPriest=toPriest and public=public and meetsDuty=meetsDuty, OF priest privacy sufficient])
  show ?thesis using priv inclusion comes deterred by blast
qed

lemma the_confessional_object_explicit_in_lombards_isaiah_does_not_itself_specify_a_priestly_hearer:
  fixes isaiah clementine :: "'text"
    and contrition :: "'stage"
    and explicitlyNamesTransgressions :: "'text \<Rightarrow> bool"
    and heart oral confessionToGod :: "'stage \<Rightarrow> bool"
  assumes form: "explicitlyNamesTransgressions isaiah"
    and otherWording: "\<not> explicitlyNamesTransgressions clementine"
    and inward: "heart contrition"
    and unspoken: "\<not> oral contrition"
    and acknowledgment: "\<forall>t. heart t \<longrightarrow> confessionToGod t"
  shows "isaiah \<noteq> clementine \<and> confessionToGod contrition \<and> \<not> (\<forall>t. confessionToGod t \<longrightarrow> oral t)"
  using assms by metis

lemma the_opportunity_condition_in_the_stricter_school_requires_distinguishing_present_time_from_a_later_opportunity:
  fixes turn meeting :: "'stage"
    and contrite intends opportunity spoken pardoned duty :: "'stage \<Rightarrow> bool"
  assumes inward: "contrite turn"
    and purpose: "intends turn"
    and before: "\<not> spoken turn"
    and mercy: "\<forall>t. contrite t \<longrightarrow> intends t \<longrightarrow> pardoned t"
    and unavailable: "\<not> opportunity turn"
    and later: "opportunity meeting"
    and precept: "\<forall>t. opportunity t \<longrightarrow> duty t"
  shows "(pardoned turn \<and> \<not> spoken turn) \<and> (opportunity meeting \<and> duty meeting) \<and> turn \<noteq> meeting \<and> \<not> (\<forall>t. pardoned t \<longrightarrow> spoken t) \<and> (opportunity turn \<longrightarrow> spoken turn)"
proof -
 have result: "pardoned turn \<and> duty meeting \<and> \<not> (\<forall>t. pardoned t \<longrightarrow> spoken t)"
   by (rule an_obligation_to_confess_to_a_priest_when_available_is_consistent_with_prior_inward_remission[where inward=turn and meeting=meeting and contrite=contrite and intends=intends and priestHere=opportunity and confessed=spoken and forgiven=pardoned and due=duty, OF inward purpose before mercy later precept])
 show ?thesis using result before unavailable later by blast
qed

lemma a_confession_that_follows_a_fault_cannot_by_its_sequence_alone_date_the_remission:
  fixes faultAt spokenAt :: "nat"
  assumes interval: "faultAt + 1 < spokenAt"
  shows "(\<exists>remissionAt. faultAt < remissionAt \<and> remissionAt < spokenAt) \<and> (\<exists>remissionAt. faultAt < spokenAt \<and> spokenAt < remissionAt)"
proof -
 have first: "faultAt < faultAt + 1 \<and> faultAt + 1 < spokenAt" using interval by simp
 have second: "faultAt < spokenAt \<and> spokenAt < spokenAt + 1" using interval by arith
 show ?thesis using first second by blast
qed

lemma a_baptized_penitent_can_receive_inward_pardon_before_the_spoken_confession_still_required_later:
  fixes turn occasion :: "'stage"
    and contrite intends available uttered forgiven obliged baptized :: "'stage \<Rightarrow> bool"
  assumes inward: "contrite turn"
    and purpose: "intends turn"
    and beforeSpeech: "\<not> uttered turn"
    and mercy: "\<forall>t. contrite t \<longrightarrow> intends t \<longrightarrow> forgiven t"
    and later: "available occasion"
    and precept: "\<forall>t. available t \<longrightarrow> obliged t"
    and received: "baptized turn"
  shows "(baptized turn \<and> forgiven turn \<and> \<not> uttered turn) \<and> obliged occasion \<and> \<not> (\<forall>t. baptized t \<longrightarrow> forgiven t \<longrightarrow> uttered t)"
proof -
 have timing: "(forgiven turn \<and> \<not> uttered turn) \<and> obliged occasion"
  by (rule the_purpose_to_confess_can_precede_the_spoken_act_while_binding_the_penitent_when_it_becomes_possible[where turn=turn and occasion=occasion and contrite=contrite and intends=intends and available=available and uttered=uttered and forgiven=forgiven and obliged=obliged, OF inward purpose beforeSpeech mercy later precept])
 show ?thesis using timing received by blast
qed

lemma jeromes_call_to_external_austerity_does_not_make_prior_external_penalty_a_condition_of_every_pardon:
  fixes turn remedy :: "'stage"
    and hasInwardPenalty hasOutwardPenalty paysSomePenalty forgiven austerityEnjoined :: "'stage \<Rightarrow> bool"
  assumes sorrow: "hasInwardPenalty turn"
    and before: "\<not> hasOutwardPenalty turn"
    and some: "\<forall>s. hasInwardPenalty s \<longrightarrow> paysSomePenalty s"
    and remitted: "forgiven turn"
    and joel: "austerityEnjoined remedy"
  shows "austerityEnjoined remedy \<and> (forgiven turn \<and> paysSomePenalty turn \<and> \<not> hasOutwardPenalty turn) \<and> \<not> (\<forall>t. forgiven t \<longrightarrow> hasOutwardPenalty t)"
proof -
 have inward: "paysSomePenalty turn \<and> \<not> (\<forall>s. paysSomePenalty s \<longrightarrow> hasOutwardPenalty s)"
  by (rule inward_suffering_can_satisfy_the_quoted_minimum_penalty_without_a_temporally_prior_outward_penalty[where contrition=turn and hasInwardPenalty=hasInwardPenalty and hasOutwardPenalty=hasOutwardPenalty and paysSomePenalty=paysSomePenalty, OF sorrow before some])
 show ?thesis using inward before remitted joel by blast
qed

lemma death_while_seeking_a_priest_distinguishes_prevented_confession_from_refusal_and_the_companion_from_a_priest:
  fixes penitent neighbor :: "'person"
    and seeks reached diesOnWay refusesDespiteAccess :: "'person \<Rightarrow> bool"
    and requiredWitness hasKeys :: "'person \<Rightarrow> bool"
    and priestUnavailable graveDanger desiresPriest :: "bool"
  assumes search: "seeks penitent"
    and interrupted: "diesOnWay penitent"
    and prevented: "\<forall>p. diesOnWay p \<longrightarrow> \<not> reached p"
    and refusal: "\<forall>p. refusesDespiteAccess p \<longrightarrow> \<not> seeks p"
    and necessity: "priestUnavailable"
    and urgency: "graveDanger"
    and desire: "desiresPriest"
    and substitute: "priestUnavailable \<longrightarrow> graveDanger \<longrightarrow> desiresPriest \<longrightarrow> requiredWitness neighbor"
    and lay: "\<not> hasKeys neighbor"
  shows "(seeks penitent \<and> \<not> reached penitent \<and> \<not> refusesDespiteAccess penitent) \<and> requiredWitness neighbor \<and> \<not> hasKeys neighbor \<and> \<not> (\<forall>p. \<not> reached p \<longrightarrow> refusesDespiteAccess p)"
proof -
 have witness: "requiredWitness neighbor \<and> \<not> (\<forall>p. requiredWitness p \<longrightarrow> hasKeys p)"
  by (rule a_companion_can_receive_an_emergency_confession_without_possessing_the_power_of_the_keys[where companion=neighbor and requiredWitness=requiredWitness and hasKeys=hasKeys and priestUnavailable=priestUnavailable and graveDanger=graveDanger and desiresPriest=desiresPriest, OF necessity urgency desire substitute lay])
 show ?thesis using witness search interrupted prevented refusal lay by blast
qed

lemma the_household_and_public_raisings_supply_different_figures_for_disclosure_of_fault:
  fixes girl widowsSon lazarus :: "'case"
    and insideWithFew publiclyMourned confidential callsForChurchPrayer :: "'case \<Rightarrow> bool"
  assumes house: "insideWithFew girl"
    and funerals: "publiclyMourned widowsSon \<and> publiclyMourned lazarus"
    and household: "\<forall>x. insideWithFew x \<longrightarrow> confidential x"
    and crowd: "\<forall>x. publiclyMourned x \<longrightarrow> callsForChurchPrayer x"
    and differentSetting: "\<forall>x. insideWithFew x \<longrightarrow> \<not> publiclyMourned x"
  shows "confidential girl \<and> callsForChurchPrayer widowsSon \<and> callsForChurchPrayer lazarus \<and> (girl \<noteq> widowsSon \<and> girl \<noteq> lazarus) \<and> \<not> (\<forall>c. confidential c \<longrightarrow> publiclyMourned c)"
  using assms by metis

lemma the_gate_and_the_grave_distinguish_an_outward_act_from_the_weight_of_established_custom:
  fixes house gate grave :: "'scene"
    and inward outward entrenched :: "'stage"
    and figure :: "'scene \<Rightarrow> 'stage"
    and proceedsTo :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes girl: "figure house = inward"
    and son: "figure gate = outward"
    and lazarus: "figure grave = entrenched"
    and progression: "proceedsTo inward outward \<and> proceedsTo outward entrenched"
    and strictSteps: "\<forall>s. \<not> proceedsTo s s"
  shows "proceedsTo (figure house) (figure gate) \<and> proceedsTo (figure gate) (figure grave) \<and> figure gate \<noteq> figure grave"
  using assms by metis

lemma the_two_public_raisings_can_signify_different_degrees_of_fault_while_both_calling_for_the_churchs_prayer:
  fixes girl widowsSon lazarus :: "'scene"
    and inward outward entrenched :: "'stage"
    and figure :: "'scene \<Rightarrow> 'stage"
    and proceedsTo :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
    and insideWithFew publiclyMourned confidential callsForChurchPrayer :: "'scene \<Rightarrow> bool"
  assumes hidden: "figure girl = inward"
    and gate: "figure widowsSon = outward"
    and grave: "figure lazarus = entrenched"
    and progression: "proceedsTo inward outward \<and> proceedsTo outward entrenched"
    and strictSteps: "\<forall>s. \<not> proceedsTo s s"
    and house: "insideWithFew girl"
    and funerals: "publiclyMourned widowsSon \<and> publiclyMourned lazarus"
    and household: "\<forall>x. insideWithFew x \<longrightarrow> confidential x"
    and crowd: "\<forall>x. publiclyMourned x \<longrightarrow> callsForChurchPrayer x"
    and differentSetting: "\<forall>x. insideWithFew x \<longrightarrow> \<not> publiclyMourned x"
  shows "confidential girl \<and> (callsForChurchPrayer widowsSon \<and> callsForChurchPrayer lazarus) \<and> figure widowsSon \<noteq> figure lazarus \<and> \<not> (\<forall>x y. callsForChurchPrayer x \<longrightarrow> callsForChurchPrayer y \<longrightarrow> figure x = figure y)"
proof -
 have stages: "proceedsTo (figure girl) (figure widowsSon) \<and> proceedsTo (figure widowsSon) (figure lazarus) \<and> figure widowsSon \<noteq> figure lazarus"
   by (rule the_gate_and_the_grave_distinguish_an_outward_act_from_the_weight_of_established_custom[where house=girl and gate=widowsSon and grave=lazarus and figure=figure and proceedsTo=proceedsTo and inward=inward and outward=outward and entrenched=entrenched, OF hidden gate grave progression strictSteps])
 have disclosure: "confidential girl \<and> callsForChurchPrayer widowsSon \<and> callsForChurchPrayer lazarus \<and> (girl \<noteq> widowsSon \<and> girl \<noteq> lazarus) \<and> \<not> (\<forall>c. confidential c \<longrightarrow> publiclyMourned c)"
   by (rule the_household_and_public_raisings_supply_different_figures_for_disclosure_of_fault[where girl=girl and widowsSon=widowsSon and lazarus=lazarus and insideWithFew=insideWithFew and publiclyMourned=publiclyMourned and confidential=confidential and callsForChurchPrayer=callsForChurchPrayer, OF house funerals household crowd differentSetting])
 show ?thesis using disclosure stages by blast
qed

lemma the_reciprocal_word_in_james_specifies_another_hearer_while_the_restriction_to_a_priest_requires_a_further_premise:
  fixes penitent cleric peer :: "'person"
    and priest fitToHear :: "'person \<Rightarrow> bool"
  assumes minister: "priest cleric"
    and lay: "\<not> priest peer"
    and otherMinister: "cleric \<noteq> penitent"
    and otherPeer: "peer \<noteq> penitent"
    and office: "\<forall>p. fitToHear p \<longrightarrow> priest p"
    and authorized: "fitToHear cleric"
  shows "(\<exists>r. r \<noteq> penitent \<and> priest r) \<and> (\<exists>r. r \<noteq> penitent \<and> \<not> priest r) \<and> \<not> (\<forall>r. r \<noteq> penitent \<longrightarrow> priest r) \<and> (fitToHear cleric \<and> \<not> fitToHear peer \<and> cleric \<noteq> peer)"
  using assms by metis

lemma in_bedes_reading_the_peer_can_intercede_for_a_daily_fault_while_the_priest_determines_the_remedy_for_a_graver_one:
  fixes peer confessor :: "'person"
    and daily grave :: "'fault"
    and priest :: "'person \<Rightarrow> bool"
    and pray helps judges :: "'person \<Rightarrow> 'fault \<Rightarrow> bool"
    and levity weight :: "'fault \<Rightarrow> bool"
  assumes light: "levity daily"
    and serious: "weight grave"
    and equalPrayer: "\<forall>f. levity f \<longrightarrow> pray peer f"
    and intercession: "\<forall>p f. pray p f \<longrightarrow> helps p f"
    and discernment: "\<forall>f. weight f \<longrightarrow> judges confessor f"
    and charge: "\<forall>p f. judges p f \<longrightarrow> priest p"
    and lay: "\<not> priest peer"
  shows "(pray peer daily \<and> helps peer daily) \<and> (judges confessor grave \<and> priest confessor) \<and> (\<not> judges peer grave \<and> \<not> (\<forall>p f. helps p f \<longrightarrow> priest p))"
  using assms by metis

lemma an_absent_persons_deputy_and_a_present_penitents_own_written_avowal_are_distinct_tests_of_personal_confession:
  fixes absentee deputy writer :: "'person"
    and appears meetsPersonalRequirement cannotSpeak writes avows :: "'person \<Rightarrow> bool"
  assumes present: "appears deputy"
    and away: "\<not> appears absentee"
    and personal: "\<forall>p. meetsPersonalRequirement p \<longrightarrow> appears p"
    and here: "appears writer"
    and silence: "cannotSpeak writer"
    and ownWriting: "writes writer"
    and accommodation: "\<forall>p. appears p \<longrightarrow> cannotSpeak p \<longrightarrow> writes p \<longrightarrow> avows p"
  shows "(\<not> meetsPersonalRequirement absentee \<and> \<not> (\<forall>p q. appears q \<longrightarrow> meetsPersonalRequirement p)) \<and> (appears writer \<and> cannotSpeak writer \<and> avows writer) \<and> (writer \<noteq> absentee \<and> \<not> (\<forall>p. avows p \<longrightarrow> \<not> cannotSpeak p))"
proof -
 note proxy = a_personal_command_to_show_oneself_is_not_fulfilled_by_a_representative_appearing_alone[where penitent=absentee and representative=deputy and appears=appears and meetsPersonalRequirement=meetsPersonalRequirement, OF present away personal]
 have admission: "avows writer" using accommodation here silence ownWriting by blast
 show ?thesis using proxy here silence admission away by blast
qed

lemma avowing_a_fault_and_trying_to_abandon_it_are_separately_required_in_bedes_explanation_of_james:
  fixes repentant persists :: "'person"
    and confesses amends receives :: "'person \<Rightarrow> bool"
  assumes acknowledges: "confesses repentant"
    and turns: "amends repentant"
    and alsoSpeaks: "confesses persists"
    and refuses: "\<not> amends persists"
    and promise: "\<forall>p. confesses p \<longrightarrow> amends p \<longrightarrow> receives p"
    and condition: "\<forall>p. receives p \<longrightarrow> amends p"
  shows "(receives repentant \<and> \<not> receives persists \<and> repentant \<noteq> persists) \<and> (\<not> (\<forall>p. confesses p \<longrightarrow> receives p) \<and> \<not> (\<forall>p. confesses p \<longrightarrow> amends p))"
  using assms by metis

end
