theory Lombard_Consent_Error_And_Nuptial_Goods_Arguments
  imports Lombard_Marital_Office_And_Present_Consent_Arguments
begin

lemma evidence_of_later_free_agreement_cannot_supply_freedom_to_an_earlier_compelled_act:
  fixes forced later :: "'stage"
    and coerced free assent effective :: "'stage \<Rightarrow> bool"
  assumes compulsion: "coerced forced"
    and incompatible: "\<forall>t. coerced t \<longrightarrow> \<not> free t"
    and required: "\<forall>t. effective t \<longrightarrow> free t"
    and laterFreedom: "free later"
    and laterConsent: "assent later"
    and formation: "\<forall>t. free t \<longrightarrow> assent t \<longrightarrow> effective t"
  shows "\<not> effective forced \<and> effective later"
  using assms by metis

lemma correct_identification_of_a_person_does_not_require_accuracy_about_all_that_persons_attributes:
  fixes spouse :: "'person"
    and intended consented thoughtRich rich :: "'person \<Rightarrow> bool"
  assumes object: "intended spouse"
    and directed: "\<forall>p. intended p \<longrightarrow> consented p"
    and belief: "thoughtRich spouse"
    and poor: "\<not> rich spouse"
  shows "consented spouse \<and> \<not> (\<forall>p. consented p \<longrightarrow> thoughtRich p \<longrightarrow> rich p)"
  using assms by metis

lemma the_three_marital_goods_can_be_present_without_bodily_union_in_the_marian_case:
  fixes holyFamily :: "'union"
    and offspring fidelity bond bodily :: "'union \<Rightarrow> bool"
  assumes child: "offspring holyFamily"
    and faith: "fidelity holyFamily"
    and indissoluble: "bond holyFamily"
    and continence: "\<not> bodily holyFamily"
  shows "\<not> (\<forall>x. offspring x \<longrightarrow> fidelity x \<longrightarrow> bond x \<longrightarrow> bodily x)"
  using assms by metis

lemma a_less_honorable_motive_does_not_defeat_a_marriage_formed_by_present_mutual_consent:
  fixes union :: "'pact"
    and present married lowerMotive :: "'pact \<Rightarrow> bool"
  assumes agreement: "present union"
    and endOfParty: "lowerMotive union"
    and efficientCause: "\<forall>x. present x \<longrightarrow> married x"
  shows "married union \<and> \<not> (\<forall>x. lowerMotive x \<longrightarrow> \<not> married x)"
  using assms by metis

lemma offspring_as_a_fact_does_not_entail_the_good_of_intending_its_religious_upbringing:
  fixes heirs :: "'union"
    and hasChildren desiresFormation goodOfOffspring :: "'union \<Rightarrow> bool"
  assumes children: "hasChildren heirs"
    and merelyTemporal: "\<not> desiresFormation heirs"
    and endRule: "\<forall>u. goodOfOffspring u \<longrightarrow> desiresFormation u"
  shows "hasChildren heirs \<and> \<not> goodOfOffspring heirs"
  using assms by metis

lemma a_disordered_inclination_is_not_in_every_case_a_culpable_choice_of_its_object:
  fixes faithfulAct :: "'act"
    and inclination rightEnd culpable :: "'act \<Rightarrow> bool"
  assumes appetite: "inclination faithfulAct"
    and purpose: "rightEnd faithfulAct"
    and innocence: "\<forall>a. rightEnd a \<longrightarrow> \<not> culpable a"
  shows "inclination faithfulAct \<and> \<not> (\<forall>a. inclination a \<longrightarrow> culpable a)"
  using assms by metis

lemma the_fault_of_adultery_can_itself_presuppose_the_continuing_marriage:
  fixes spouse :: "'person"
    and commitsAdultery married faithfulToSpouse :: "'person \<Rightarrow> bool"
  assumes offense: "commitsAdultery spouse"
    and presupposition: "\<forall>p. commitsAdultery p \<longrightarrow> married p"
    and infidelity: "\<forall>p. commitsAdultery p \<longrightarrow> \<not> faithfulToSpouse p"
  shows "(\<exists>p. married p \<and> \<not> faithfulToSpouse p) \<and> \<not> (\<forall>p. married p \<longrightarrow> faithfulToSpouse p)"
  using assms by metis

lemma the_objection_to_seminal_transmission_depends_on_what_becomes_of_an_unborn_soul:
  fixes unfruitful :: "'case"
    and reachesBirth soulTransmitted soulPerishes :: "'case \<Rightarrow> bool"
  assumes noBirth: "\<not> reachesBirth unfruitful"
    and dilemma: "\<forall>c. soulTransmitted c \<longrightarrow> \<not> reachesBirth c \<longrightarrow> soulPerishes c"
    and rejectsLoss: "\<not> soulPerishes unfruitful"
  shows "\<not> soulTransmitted unfruitful \<and> \<not> (\<forall>c. soulTransmitted c)"
  using assms by metis

lemma a_rebuttable_presumption_of_consent_does_not_supply_the_partys_inward_assent:
  fixes daughter :: "'person"
    and objectsOpenly presumedAgrees inwardlyAgrees :: "'person \<Rightarrow> bool"
  assumes silence: "\<not> objectsOpenly daughter"
    and presumption: "\<forall>p. \<not> objectsOpenly p \<longrightarrow> presumedAgrees p"
    and possibleReluctance: "\<not> inwardlyAgrees daughter"
  shows "presumedAgrees daughter \<and> \<not> (\<forall>p. presumedAgrees p \<longrightarrow> inwardlyAgrees p)"
  using assms by metis

lemma the_cited_qualification_of_homicide_depends_on_the_distinction_drawn_by_the_authorities:
  fixes earlier later :: "'case"
    and formed animated classifiedHomicide :: "'case \<Rightarrow> bool"
  assumes notFormed: "\<not> formed earlier"
    and laterConditions: "formed later \<and> animated later"
    and criterion: "\<forall>c. classifiedHomicide c \<longleftrightarrow> formed c \<and> animated c"
  shows "\<not> classifiedHomicide earlier \<and> classifiedHomicide later \<and> earlier \<noteq> later"
  using assms by metis

lemma a_kings_sworn_promise_of_his_nieces_hand_cannot_supply_the_nieces_own_free_consent:
  fixes king niece :: "'person"
    and promised consents :: "'person \<Rightarrow> bool"
    and marriageForms :: "bool"
  assumes royalPromise: "promised king"
    and refusal: "\<not> consents niece"
    and personal: "marriageForms \<longrightarrow> consents niece"
  shows "(promised king \<and> \<not> marriageForms) \<and> \<not> (promised king \<longrightarrow> consents niece)"
  using assms by metis

lemma the_legates_evidence_and_the_womans_later_choice_answer_different_questions_in_urbans_second_case:
  fixes earlier later :: "'case"
    and coerced free assent binding :: "'case \<Rightarrow> bool"
    and investigated noFurtherObjection firstReportEstablished mayMarryAnother :: "bool"
  assumes constraint: "coerced earlier"
    and opposed: "\<forall>x. coerced x \<longrightarrow> \<not> free x"
    and necessary: "\<forall>x. binding x \<longrightarrow> free x"
    and voluntary: "free later"
    and newAssent: "assent later"
    and forms: "\<forall>x. free x \<longrightarrow> assent x \<longrightarrow> binding x"
    and finding: "investigated \<longrightarrow> noFurtherObjection \<longrightarrow> firstReportEstablished"
    and releaseRule: "firstReportEstablished \<longrightarrow> mayMarryAnother"
  shows "(\<not> binding earlier \<and> binding later) \<and> (investigated \<longrightarrow> noFurtherObjection \<longrightarrow> mayMarryAnother)"
proof -
 have stages: "\<not> binding earlier \<and> binding later"
  by (rule evidence_of_later_free_agreement_cannot_supply_freedom_to_an_earlier_compelled_act[where forced=earlier and later=later and coerced=coerced and free=free and assent=assent and effective=binding, OF constraint opposed necessary voluntary newAssent forms])
 show ?thesis using stages finding releaseRule by blast
qed

lemma jacobs_later_agreement_to_leah_does_not_make_her_the_object_of_his_earlier_consent_to_rachel:
  fixes rachel leah :: "'person"
    and firstConsent laterConsent thenMarried :: "'person \<Rightarrow> bool"
  assumes choice: "firstConsent rachel"
    and uniqueness: "\<forall>p. firstConsent p \<longrightarrow> p = rachel"
    and distinctPersons: "leah \<noteq> rachel"
    and subsequent: "laterConsent leah"
    and formation: "\<forall>p. laterConsent p \<longrightarrow> thenMarried p"
  shows "(firstConsent rachel \<and> \<not> firstConsent leah) \<and> thenMarried leah"
proof -
 have objects: "firstConsent rachel \<and> \<not> firstConsent leah"
  by (rule consent_to_one_person_does_not_reach_a_substitute[where intended=rachel and substituted=leah and withinConsent=firstConsent, OF choice uniqueness distinctPersons])
 show ?thesis using objects formation subsequent by blast
qed

lemma assenting_to_the_catholic_faith_claimed_by_an_impostor_does_not_amount_to_assent_to_the_impostors_other_beliefs:
  fixes professed actual :: "'faith"
    and objectOfAssent :: "'faith \<Rightarrow> bool"
  assumes intention: "objectOfAssent professed"
    and scope: "\<forall>f. objectOfAssent f \<longrightarrow> f = professed"
    and deception: "actual \<noteq> professed"
  shows "objectOfAssent professed \<and> \<not> objectOfAssent actual"
proof -
 show ?thesis by (rule consent_to_one_person_does_not_reach_a_substitute[where intended=professed and substituted=actual and withinConsent=objectOfAssent, OF intention scope deception])
qed

lemma excuse_for_an_act_done_in_good_faith_does_not_depend_on_consent_to_the_person_actually_substituted:
  fixes participant :: "'person"
    and believesMarital ignorant deliberateWrong excused :: "'person \<Rightarrow> bool"
  assumes intention: "believesMarital participant"
    and mistake: "ignorant participant"
    and imputation: "\<forall>x. believesMarital x \<longrightarrow> ignorant x \<longrightarrow> \<not> deliberateWrong x"
    and excuse: "\<forall>x. ignorant x \<longrightarrow> \<not> deliberateWrong x \<longrightarrow> excused x"
  shows "\<not> deliberateWrong participant \<and> excused participant"
  using assms by metis

lemma the_conditional_marian_disposition_to_obey_a_divine_command_can_coexist_with_a_present_purpose_of_virginity:
  fixes mary :: "'person"
    and willsVirginity acceptsDivineDisposition desiresIntercourse :: "'person \<Rightarrow> bool"
    and divineInstruction complies :: "'person \<Rightarrow> bool"
  assumes purpose: "willsVirginity mary"
    and submission: "acceptsDivineDisposition mary"
    and fidelity: "\<forall>p. acceptsDivineDisposition p \<longrightarrow> divineInstruction p \<longrightarrow> complies p"
    and independence: "\<not> desiresIntercourse mary"
  shows "(willsVirginity mary \<and> (divineInstruction mary \<longrightarrow> complies mary)) \<and> \<not> (\<forall>p. acceptsDivineDisposition p \<longrightarrow> desiresIntercourse p)"
  using assms by metis

lemma ambroses_bodily_perfection_of_marriage_can_be_read_as_perfection_of_its_signification:
  fixes marian :: "'union"
    and married charity bodily fullFigure holy :: "'union \<Rightarrow> bool"
  assumes marriage: "married marian"
    and spiritual: "charity marian"
    and virginity: "\<not> bodily marian"
    and requirement: "\<forall>u. fullFigure u \<longrightarrow> bodily u"
    and holiness: "holy marian"
  shows "(married marian \<and> holy marian \<and> \<not> fullFigure marian) \<and> \<not> (\<forall>u. married u \<longrightarrow> fullFigure u)"
proof -
 have earlier: "(married marian \<and> charity marian) \<and> \<not> (\<forall>x. married x \<longrightarrow> fullFigure x)"
  by (rule a_true_marriage_can_signify_the_union_of_charity_without_the_full_double_figure[where holyFamily=marian and married=married and signifiesCharity=charity and bodily=bodily and fullFigure=fullFigure, OF marriage spiritual virginity requirement])
 show ?thesis using earlier holiness virginity requirement by blast
qed

lemma lower_motives_in_a_party_do_not_contaminate_the_sacrament_from_which_the_marriage_is_called_good:
  fixes union :: "'pact"
    and present married lowerMotive sacrament sacredSign good :: "'pact \<Rightarrow> bool"
  assumes consent: "present union"
    and motive: "lowerMotive union"
    and formation: "\<forall>p. present p \<longrightarrow> married p"
    and classification: "\<forall>p. married p \<longrightarrow> sacrament p"
    and character: "\<forall>p. sacrament p \<longrightarrow> sacredSign p"
    and worthy: "\<forall>p. sacredSign p \<longrightarrow> good p"
  shows "(lowerMotive union \<and> married union \<and> good union) \<and> \<not> (\<forall>p. lowerMotive p \<longrightarrow> \<not> good p)"
proof -
 have formed: "married union \<and> \<not> (\<forall>x. lowerMotive x \<longrightarrow> \<not> married x)"
  by (rule a_less_honorable_motive_does_not_defeat_a_marriage_formed_by_present_mutual_consent[where union=union and present=present and married=married and lowerMotive=lowerMotive, OF consent motive formation])
 have sacramental: "sacrament union" using formed classification by blast
 have valuable: "good union \<and> \<not> (sacrament union \<and> \<not> good union)"
  by (rule the_goodness_of_marriage_also_follows_from_its_admitted_status_as_a_sacred_sign[where marriage=union and sacrament=sacrament and sacredSign=sacredSign and good=good, OF sacramental character worthy])
 show ?thesis using formed valuable motive by blast
qed

lemma the_nonrenewal_of_baptism_on_return_supports_augustines_analogy_for_a_bond_that_persists_during_separation:
  fixes apostate :: "'person"
    and pair :: "'union"
    and lostBaptism mustRenew :: "'person \<Rightarrow> bool"
    and apart livingMarriage endures :: "'union \<Rightarrow> bool"
  assumes absence: "\<not> mustRenew apostate"
    and restoration: "\<forall>p. lostBaptism p \<longrightarrow> mustRenew p"
    and separation: "apart pair"
    and life: "livingMarriage pair"
    and maritalRule: "\<forall>u. livingMarriage u \<longrightarrow> endures u"
  shows "\<not> lostBaptism apostate \<and> (\<exists>u. apart u \<and> endures u)"
proof -
 have baptism: "\<not> lostBaptism apostate" using absence restoration by blast
 have pairCase: "\<exists>u. apart u \<and> endures u"
  by (rule bodily_separation_need_not_terminate_the_bond[where pair=pair and apart=apart and marriedBothLive=livingMarriage and bondEndures=endures, OF separation life maritalRule])
 show ?thesis using baptism pairCase by blast
qed

lemma the_good_called_sacrament_can_share_the_marriages_signified_reality_without_being_identical_to_the_entire_marriage:
  fixes marriage itsBond :: "'sign"
    and churchUnion :: "'reality"
    and signifies :: "'sign \<Rightarrow> 'reality"
    and isWholeMarriage :: "'sign \<Rightarrow> bool"
  assumes whole: "isWholeMarriage marriage"
    and particular: "\<not> isWholeMarriage itsBond"
    and wholeSign: "signifies marriage = churchUnion"
    and bondSign: "signifies itsBond = churchUnion"
  shows "marriage \<noteq> itsBond \<and> signifies marriage = signifies itsBond"
  using assms by metis

lemma two_authorized_grounds_of_bodily_separation_do_not_give_a_general_ground_to_remarry_while_the_spouses_live:
  fixes pair :: "'union"
    and adulteryCause jointReligiousCause mayLiveApart lawfulLivingMarriage bond mayTakeAnother :: "'union \<Rightarrow> bool"
  assumes ground: "adulteryCause pair \<or> jointReligiousCause pair"
    and first: "\<forall>u. adulteryCause u \<longrightarrow> mayLiveApart u"
    and second: "\<forall>u. jointReligiousCause u \<longrightarrow> mayLiveApart u"
    and specifiedCase: "lawfulLivingMarriage pair"
    and continuity: "\<forall>u. lawfulLivingMarriage u \<longrightarrow> bond u"
    and conflictRule: "\<forall>u. bond u \<longrightarrow> \<not> mayTakeAnother u"
  shows "(mayLiveApart pair \<and> bond pair) \<and> \<not> mayTakeAnother pair"
  using assms by metis

lemma not_marrying_for_the_purpose_of_children_differs_from_the_joint_exclusion_of_children_in_the_quoted_test:
  fixes caseInView :: "'union"
    and seeksChildren openToChildren lifelongFidelity qualifies :: "'union \<Rightarrow> bool"
  assumes motive: "\<not> seeksChildren caseInView"
    and acceptance: "openToChildren caseInView"
    and constancy: "lifelongFidelity caseInView"
    and quotedRule: "\<forall>u. openToChildren u \<longrightarrow> lifelongFidelity u \<longrightarrow> qualifies u"
  shows "(qualifies caseInView \<and> \<not> seeksChildren caseInView) \<and> \<not> (\<forall>u. \<not> seeksChildren u \<longrightarrow> \<not> openToChildren u)"
  using assms by metis

lemma the_two_augustinian_judgments_about_marital_acts_differ_with_the_end_even_where_fidelity_is_preserved:
  fixes firstAct secondAct :: "'act"
    and faithful seeksOffspring forIncontinence blameless venial :: "'act \<Rightarrow> bool"
  assumes first: "faithful firstAct \<and> seeksOffspring firstAct"
    and second: "faithful secondAct \<and> forIncontinence secondAct"
    and firstRule: "\<forall>a. faithful a \<longrightarrow> seeksOffspring a \<longrightarrow> blameless a"
    and secondRule: "\<forall>a. faithful a \<longrightarrow> forIncontinence a \<longrightarrow> venial a"
    and distinctJudgments: "\<forall>a. venial a \<longrightarrow> \<not> blameless a"
  shows "(blameless firstAct \<and> venial secondAct) \<and> \<not> (\<forall>a. faithful a \<longrightarrow> blameless a)"
  using assms by metis

lemma pauls_language_of_indulgence_cannot_by_itself_make_marriage_as_such_an_instance_of_fault:
  fixes marriage excess :: "'act"
    and allowed good culpable :: "'act \<Rightarrow> bool"
  assumes institution: "allowed marriage \<and> good marriage"
    and tolerated: "allowed excess \<and> \<not> good excess"
    and particular: "culpable excess"
    and integrity: "\<forall>x. good x \<longrightarrow> \<not> culpable x"
  shows "(\<not> (\<forall>x. allowed x \<longrightarrow> good x) \<and> \<not> (\<forall>x. allowed x \<longrightarrow> \<not> good x)) \<and> (culpable excess \<and> \<not> culpable marriage)"
proof -
 have distinction: "\<not> (\<forall>x. allowed x \<longrightarrow> good x) \<and> \<not> (\<forall>x. allowed x \<longrightarrow> \<not> good x)"
  by (rule being_allowed_can_cover_both_a_conceded_good_and_a_tolerated_fault[where marriage=marriage and disorderedUse=excess and allowed=allowed and good=good, OF institution tolerated])
 show ?thesis using distinction institution particular integrity by blast
qed

lemma errors_about_the_party_and_the_status_later_reserved_for_discussion_differ_from_error_about_wealth_or_quality:
  fixes mistakesPerson mistakesStatus mistakesWealth mistakesQuality impedesConsent :: "'case \<Rightarrow> bool"
    and caseInView :: "'case"
  assumes personRule: "\<forall>c. mistakesPerson c \<longrightarrow> impedesConsent c"
    and statusRule: "\<forall>c. mistakesStatus c \<longrightarrow> impedesConsent c"
    and wealthRule: "\<forall>c. mistakesWealth c \<longrightarrow> \<not> impedesConsent c"
    and qualityRule: "\<forall>c. mistakesQuality c \<longrightarrow> \<not> impedesConsent c"
  shows "((mistakesPerson caseInView \<or> mistakesStatus caseInView) \<longrightarrow> impedesConsent caseInView) \<and> ((mistakesWealth caseInView \<or> mistakesQuality caseInView) \<longrightarrow> \<not> impedesConsent caseInView)"
  using assms by metis

lemma the_willed_absence_of_the_disordered_desire_in_christs_conception_excludes_the_ordinary_bodily_mode_assumed_in_the_argument:
  fixes christ :: "'conception"
    and takesPlace ordinaryMode accompaniedByDesire :: "'conception \<Rightarrow> bool"
  assumes birth: "takesPlace christ"
    and ordinary: "\<forall>c. ordinaryMode c \<longrightarrow> accompaniedByDesire c"
    and chosen: "\<not> accompaniedByDesire christ"
  shows "(takesPlace christ \<and> \<not> ordinaryMode christ) \<and> \<not> (\<forall>c. takesPlace c \<longrightarrow> accompaniedByDesire c)"
  using assms by metis

lemma josephs_witness_to_marys_chastity_provides_a_distinct_reason_for_the_marriage_among_the_special_ends_listed:
  fixes joseph mary :: "'person"
    and credibleWitness protectsFromSuspicion :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and canDefend :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes witness: "credibleWitness joseph mary"
    and testimony: "\<forall>w p. credibleWitness w p \<longrightarrow> canDefend w p"
    and purpose: "\<forall>w p. canDefend w p \<longrightarrow> protectsFromSuspicion w p"
  shows "(\<exists>p. canDefend p mary) \<and> protectsFromSuspicion joseph mary"
  using assms by metis

lemma the_same_marital_encounter_can_be_assessed_differently_for_the_requesting_and_the_responding_party:
  fixes requester responder :: "'person"
    and demandsForPleasure respondsInFidelity carriesFault blameless :: "'person \<Rightarrow> bool"
  assumes request: "demandsForPleasure requester"
    and response: "respondsInFidelity responder"
    and first: "\<forall>p. demandsForPleasure p \<longrightarrow> carriesFault p"
    and second: "\<forall>p. respondsInFidelity p \<longrightarrow> blameless p"
    and opposed: "\<forall>p. blameless p \<longrightarrow> \<not> carriesFault p"
  shows "(carriesFault requester \<and> \<not> carriesFault responder) \<and> requester \<noteq> responder"
  using assms by metis

lemma the_postdiluvian_command_supplies_a_counterinstance_to_the_claim_that_its_marital_fulfilment_must_invariably_be_sinful:
  fixes postdiluvian :: "'act"
    and faithfullyFulfilsCommand blameless includesFallenDesire :: "'act \<Rightarrow> bool"
  assumes command: "faithfullyFulfilsCommand postdiluvian"
    and compliance: "\<forall>a. faithfullyFulfilsCommand a \<longrightarrow> blameless a"
    and condition: "includesFallenDesire postdiluvian"
  shows "(includesFallenDesire postdiluvian \<and> blameless postdiluvian) \<and> \<not> (\<forall>a. includesFallenDesire a \<longrightarrow> \<not> blameless a)"
  using assms by metis

lemma gregorys_later_instruction_to_leave_admission_to_the_persons_judgment_limits_an_apparently_universal_prohibition:
  fixes rightlyOrdered pleasureGoverned :: "'person"
    and bodilyUnion prohibited leaveToJudgment :: "'person \<Rightarrow> bool"
  assumes faithful: "bodilyUnion rightlyOrdered"
    and specifiedCase: "leaveToJudgment rightlyOrdered"
    and liberty: "\<forall>p. leaveToJudgment p \<longrightarrow> \<not> prohibited p"
    and contraryCase: "bodilyUnion pleasureGoverned"
    and restriction: "prohibited pleasureGoverned"
  shows "(\<not> prohibited rightlyOrdered \<and> bodilyUnion pleasureGoverned \<and> prohibited pleasureGoverned) \<and> \<not> (\<forall>p. bodilyUnion p \<longrightarrow> prohibited p)"
  using assms by metis

lemma the_good_of_marriage_in_its_kind_is_compatible_with_fault_in_a_particular_request:
  fixes union :: "'marriage"
    and request :: "'act"
    and belongs :: "'act \<Rightarrow> 'marriage \<Rightarrow> bool"
    and fidelity children permanence goodInKind :: "'marriage \<Rightarrow> bool"
    and culpable :: "'act \<Rightarrow> bool"
  assumes bed: "fidelity union"
    and offspring: "children union"
    and bond: "permanence union"
    and grounds: "\<forall>m. fidelity m \<longrightarrow> children m \<longrightarrow> permanence m \<longrightarrow> goodInKind m"
    and within: "belongs request union"
    and disorder: "culpable request"
  shows "goodInKind union \<and> (\<exists>a. belongs a union \<and> culpable a) \<and> \<not> (\<forall>m. goodInKind m \<longrightarrow> (\<forall>a. belongs a m \<longrightarrow> \<not> culpable a))"
  using assms by blast

lemma the_unbelief_of_the_other_spouse_does_not_defile_the_faithful_spouses_body_merely_by_their_marriage:
  fixes believer partner :: "'person"
    and faithful temple pureInBody :: "'person \<Rightarrow> bool"
    and married benefits :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes first: "faithful believer"
    and other: "\<not> faithful partner"
    and bond: "married believer partner"
    and templeRule: "\<forall>p. faithful p \<longrightarrow> temple p"
    and holiness: "\<forall>p. temple p \<longrightarrow> pureInBody p"
    and apostle: "\<forall>p q. married p q \<longrightarrow> faithful p \<longrightarrow> \<not> faithful q \<longrightarrow> benefits p q"
  shows "(married believer partner \<and> pureInBody believer \<and> benefits believer partner) \<and> \<not> (\<forall>p q. married p q \<longrightarrow> \<not> faithful q \<longrightarrow> \<not> pureInBody p) \<and> \<not> (\<forall>p q. benefits p q \<longrightarrow> faithful q)"
  using assms by metis

lemma an_actual_conversion_through_marriage_and_cleanness_relative_to_a_believing_partner_are_distinct_readings_of_sanctification:
  fixes believer partner former :: "'person"
    and faithful temple pureInBody cameToFaith :: "'person \<Rightarrow> bool"
    and married benefits :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes first: "faithful believer"
    and other: "\<not> faithful partner"
    and bond: "married believer partner"
    and templeRule: "\<forall>p. faithful p \<longrightarrow> temple p"
    and holiness: "\<forall>p. temple p \<longrightarrow> pureInBody p"
    and apostle: "\<forall>p q. married p q \<longrightarrow> faithful p \<longrightarrow> \<not> faithful q \<longrightarrow> benefits p q"
    and history: "cameToFaith former"
    and conversion: "\<forall>p. cameToFaith p \<longrightarrow> faithful p"
  shows "(\<exists>p. cameToFaith p \<and> faithful p) \<and> (\<exists>p q. married p q \<and> pureInBody p \<and> benefits p q \<and> \<not> cameToFaith q) \<and> former \<noteq> partner"
proof -
 note present = the_unbelief_of_the_other_spouse_does_not_defile_the_faithful_spouses_body_merely_by_their_marriage[where believer=believer and partner=partner and faithful=faithful and temple=temple and pureInBody=pureInBody and married=married and benefits=benefits, OF first other bond templeRule holiness apostle]
 show ?thesis using present other history conversion by metis
qed

lemma the_brass_substituted_for_gold_and_the_person_substituted_for_another_both_fail_to_meet_the_object_specified_by_the_act_of_will:
  fixes gold brass :: "'material"
    and intended offered :: "'person"
    and purchase :: "'material \<Rightarrow> bool"
    and willBuy :: "'material \<Rightarrow> bool"
    and marital :: "'person \<Rightarrow> bool"
    and believedRich rich :: "'person \<Rightarrow> bool"
  assumes promise: "purchase gold"
    and willing: "\<forall>m. purchase m \<longrightarrow> willBuy m"
    and metal: "\<forall>m. willBuy m \<longrightarrow> m = gold"
    and differentMetal: "brass \<noteq> gold"
    and choice: "marital intended"
    and object: "\<forall>who. marital who \<longrightarrow> who = intended"
    and differentPerson: "offered \<noteq> intended"
    and estimate: "believedRich intended"
    and poverty: "\<not> rich intended"
  shows "(purchase gold \<and> \<not> purchase brass) \<and> (marital intended \<and> \<not> marital offered) \<and> \<not> (\<forall>who. marital who \<longrightarrow> believedRich who \<longrightarrow> rich who)"
proof -
 note persons = consent_to_one_person_does_not_reach_a_substitute[where intended=intended and substituted=offered and withinConsent=marital, OF choice object differentPerson]
 have noBrass: "\<not> purchase brass" using differentMetal metal willing by blast
 show ?thesis using promise noBrass persons poverty estimate by blast
qed

lemma the_disguised_messengers_proposal_of_beatitude_does_not_by_itself_win_consent_to_his_actual_end:
  fixes blessed lost :: "'end"
    and appearance temptation :: "'stage"
    and seeks :: "'end \<Rightarrow> bool"
    and followsIntoError unsoundJudgment perilous :: "'stage \<Rightarrow> bool"
  assumes aim: "seeks blessed"
    and sole: "\<forall>e. seeks e \<longrightarrow> e = blessed"
    and opposed: "lost \<noteq> blessed"
    and unchanged: "\<not> unsoundJudgment appearance"
    and danger: "\<forall>t. perilous t \<longrightarrow> unsoundJudgment t"
    and leads: "\<forall>t. followsIntoError t \<longrightarrow> unsoundJudgment t \<and> perilous t"
  shows "(seeks blessed \<and> \<not> seeks lost) \<and> \<not> perilous appearance \<and> (followsIntoError temptation \<longrightarrow> perilous temptation \<and> appearance \<noteq> temptation)"
proof -
 note ends = consent_to_one_person_does_not_reach_a_substitute[where intended=blessed and substituted=lost and withinConsent=seeks, OF aim sole opposed]
 have safe: "\<not> perilous appearance" using unchanged danger by blast
 show ?thesis using ends safe leads by blast
qed

lemma assent_to_a_sound_profession_and_later_assent_to_an_expressly_false_article_require_two_separate_judgments:
  fixes confessed concealed :: "'teaching"
    and falseArticle :: "'article"
    and invitation later :: "'stage"
    and intends :: "'teaching \<Rightarrow> bool"
    and utters assents :: "'stage \<Rightarrow> 'article \<Rightarrow> bool"
    and falsehood :: "'article \<Rightarrow> bool"
    and atRisk :: "'stage \<Rightarrow> bool"
  assumes profession: "intends confessed"
    and scope: "\<forall>t. intends t \<longrightarrow> t = confessed"
    and deception: "concealed \<noteq> confessed"
    and hidden: "\<not> utters invitation falseArticle"
    and error: "falsehood falseArticle"
    and test: "\<forall>s a. utters s a \<longrightarrow> assents s a \<longrightarrow> falsehood a \<longrightarrow> atRisk s"
  shows "(intends confessed \<and> \<not> intends concealed) \<and> \<not> (utters invitation falseArticle \<and> assents invitation falseArticle) \<and> (utters later falseArticle \<longrightarrow> assents later falseArticle \<longrightarrow> atRisk later \<and> invitation \<noteq> later)"
proof -
 note teachings = assenting_to_the_catholic_faith_claimed_by_an_impostor_does_not_amount_to_assent_to_the_impostors_other_beliefs[where professed=confessed and actual=concealed and objectOfAssent=intends, OF profession scope deception]
 show ?thesis using teachings hidden test error by blast
qed

lemma an_arrangement_conditioned_on_finding_a_socially_preferred_spouse_fails_the_shared_lifelong_purpose_even_if_currently_exclusive:
  fixes permanent temporary :: "'union"
    and seeksChildren openToChildren lifelong qualifies currentlyExclusive intendsReplacement :: "'union \<Rightarrow> bool"
  assumes motive: "\<not> seeksChildren permanent"
    and reception: "openToChildren permanent"
    and vow: "lifelong permanent"
    and positive: "\<forall>x. openToChildren x \<longrightarrow> lifelong x \<longrightarrow> qualifies x"
    and now: "currentlyExclusive permanent \<and> currentlyExclusive temporary"
    and plan: "intendsReplacement temporary"
    and contrary: "\<forall>x. intendsReplacement x \<longrightarrow> \<not> lifelong x"
    and negative: "\<forall>x. qualifies x \<longrightarrow> lifelong x"
  shows "(qualifies permanent \<and> \<not> seeksChildren permanent \<and> currentlyExclusive permanent) \<and> (currentlyExclusive temporary \<and> \<not> lifelong temporary \<and> \<not> qualifies temporary) \<and> \<not> (\<forall>x. currentlyExclusive x \<longrightarrow> qualifies x)"
proof -
  note accepted = not_marrying_for_the_purpose_of_children_differs_from_the_joint_exclusion_of_children_in_the_quoted_test[where caseInView=permanent and seeksChildren=seeksChildren and openToChildren=openToChildren and lifelongFidelity=lifelong and qualifies=qualifies, OF motive reception vow positive]
  show ?thesis using accepted now plan contrary negative by blast
qed

lemma a_unilateral_refusal_cannot_by_itself_establish_an_initial_joint_purpose_to_exclude_offspring:
  fixes one other :: "'person"
    and opposesInitially opposesNow :: "'person \<Rightarrow> bool"
    and jointInitialBad laterEither singlyAtFault :: "bool"
  assumes current: "opposesNow one \<and> \<not> opposesNow other"
    and history: "\<not> opposesInitially other"
    and atInception: "jointInitialBad \<longleftrightarrow> (opposesInitially one \<and> opposesInitially other)"
    and presentEither: "laterEither \<longleftrightarrow> (opposesNow one \<or> opposesNow other)"
    and sole: "opposesNow one \<longrightarrow> \<not> opposesNow other \<longrightarrow> singlyAtFault"
  shows "(laterEither \<and> singlyAtFault \<and> \<not> jointInitialBad) \<and> (one \<noteq> other \<and> \<not> (laterEither \<longrightarrow> jointInitialBad))"
  using assms by metis

lemma the_agreed_practice_of_continence_can_deepen_concord_without_dissolving_the_existing_bond:
  fixes marian :: "'union"
    and earlier later :: "'stage"
    and offspring fidelity bond bodily :: "'union \<Rightarrow> bool"
    and agreement concord :: "'stage \<Rightarrow> nat"
    and bodilyUse :: "'stage \<Rightarrow> bool"
  assumes child: "offspring marian"
    and faith: "fidelity marian"
    and vinculum: "bond marian"
    and continence: "\<not> bodily marian"
    and chosen: "agreement earlier < agreement later"
    and personalPact: "\<forall>s t. agreement s < agreement t \<longrightarrow> concord s < concord t"
    and abstention: "\<not> bodilyUse later"
  shows "(\<not> (\<forall>x. offspring x \<longrightarrow> fidelity x \<longrightarrow> bond x \<longrightarrow> bodily x)) \<and> (concord earlier < concord later \<and> \<not> bodilyUse later) \<and> \<not> (\<forall>s t. concord s < concord t \<longrightarrow> bodilyUse t)"
proof -
 note household = the_three_marital_goods_can_be_present_without_bodily_union_in_the_marian_case[where holyFamily=marian and offspring=offspring and fidelity=fidelity and bond=bond and bodily=bodily, OF child faith vinculum continence]
 have grows: "concord earlier < concord later" using chosen personalPact by blast
 show ?thesis using household grows abstention by blast
qed

lemma food_after_hunger_and_rest_after_labor_disprove_the_inference_from_a_bodily_delight_to_a_fault:
  fixes rest food married :: "'case"
    and felt measured disordered guilty :: "'case \<Rightarrow> bool"
  assumes examples: "felt rest \<and> felt food"
    and due: "measured rest \<and> measured food"
    and limit: "\<forall>c. measured c \<longrightarrow> \<not> disordered c"
    and assessment: "\<forall>c. guilty c \<longrightarrow> disordered c"
    and application: "felt married \<and> measured married"
  shows "((felt rest \<and> \<not> guilty rest) \<and> (felt food \<and> \<not> guilty food)) \<and> (felt married \<and> \<not> guilty married) \<and> \<not> (\<forall>c. felt c \<longrightarrow> guilty c)"
  using assms by metis

lemma the_pleasure_word_and_the_willing_word_in_the_responsum_require_different_premises_about_the_case_under_review:
  fixes ordered dominated :: "'occasion"
    and pleasant pursuesPleasure :: "'occasion \<Rightarrow> bool"
  assumes orderedCase: "pleasant ordered \<and> \<not> pursuesPleasure ordered"
    and governed: "pleasant dominated \<and> pursuesPleasure dominated"
  shows "(ordered \<noteq> dominated \<and> pleasant dominated \<and> pursuesPleasure dominated) \<and> \<not> (\<forall>t. pleasant t \<longrightarrow> pursuesPleasure t) \<and> (\<exists>blame::'occasion \<Rightarrow> bool. (\<forall>t. pursuesPleasure t \<longrightarrow> blame t) \<and> \<not> (\<forall>t. pleasant t \<longrightarrow> blame t))"
proof -
 have different: "ordered \<noteq> dominated" using orderedCase governed by blast
 have cannotTransfer: "\<not> (\<forall>t. pleasant t \<longrightarrow> pursuesPleasure t)" using orderedCase by blast
 have example: "\<exists>blame::'occasion \<Rightarrow> bool. (\<forall>t. pursuesPleasure t \<longrightarrow> blame t) \<and> \<not> (\<forall>t. pleasant t \<longrightarrow> blame t)"
   by (rule exI[where x=pursuesPleasure]) (use cannotTransfer in blast)
 show ?thesis using different governed cannotTransfer example by blast
qed

lemma a_spouse_can_require_abstention_on_one_occasion_without_being_barred_at_every_other_occasion:
  fixes rightly governed :: "'occasion"
    and spouse :: "'person"
    and actor :: "'occasion \<Rightarrow> 'person"
    and union barred discretion :: "'occasion \<Rightarrow> bool"
  assumes identity: "actor rightly = spouse \<and> actor governed = spouse"
    and first: "union rightly"
    and decision: "discretion rightly"
    and scope: "\<forall>t. discretion t \<longrightarrow> \<not> barred t"
    and second: "union governed"
    and restriction: "barred governed"
  shows "(rightly \<noteq> governed \<and> actor rightly = actor governed) \<and> ((\<exists>t. actor t = spouse \<and> barred t) \<and> (\<exists>t. actor t = spouse \<and> \<not> barred t)) \<and> \<not> (\<forall>t. union t \<longrightarrow> barred t)"
proof -
 note caseRule = gregorys_later_instruction_to_leave_admission_to_the_persons_judgment_limits_an_apparently_universal_prohibition[where rightlyOrdered=rightly and pleasureGoverned=governed and bodilyUnion=union and prohibited=barred and leaveToJudgment=discretion, OF first decision scope second restriction]
 have firstFree: "\<not> barred rightly" using caseRule by blast
 have one: "\<exists>t. actor t = spouse \<and> barred t" using identity restriction by blast
 have other: "\<exists>t. actor t = spouse \<and> \<not> barred t" using identity firstFree by blast
 have distinct: "rightly \<noteq> governed" using firstFree restriction by auto
 have samePerson: "actor rightly = actor governed" using identity by simp
 show ?thesis using one other distinct samePerson caseRule by blast
qed

lemma the_bath_and_permission_to_enter_have_a_joint_role_in_the_final_sentence_about_communion:
  fixes immediate admitted :: "'stage"
    and washed entry mayReceive :: "'stage \<Rightarrow> bool"
  assumes bathed: "washed immediate \<and> washed admitted"
    and wait: "\<not> entry immediate"
    and admission: "entry admitted"
    and conclusion: "\<forall>t. washed t \<longrightarrow> entry t \<longrightarrow> mayReceive t"
  shows "(immediate \<noteq> admitted \<and> washed immediate \<and> \<not> entry immediate) \<and> (entry admitted \<and> mayReceive admitted) \<and> \<not> (\<forall>t. washed t \<longrightarrow> entry t)"
  using assms by metis

lemma a_response_given_under_compulsion_can_bear_the_external_name_of_consent_without_the_agreement_required_for_a_marriage:
  fixes compelled :: "'act"
    and calledConsent free assent foundsBond :: "'act \<Rightarrow> bool"
  assumes designation: "calledConsent compelled"
    and constraint: "\<not> free compelled"
    and meaning: "\<forall>x. assent x \<longrightarrow> free x"
    and requiresAssent: "\<forall>x. foundsBond x \<longrightarrow> assent x"
  shows "(calledConsent compelled \<and> \<not> assent compelled \<and> \<not> foundsBond compelled) \<and> \<not> (\<forall>x. calledConsent x \<longrightarrow> assent x)"
  using assms by metis

lemma the_judgment_permitting_another_marriage_after_a_hearing_and_oath_does_not_choose_or_oblige_the_alternative_spouse:
  fixes completed declined :: "'proceeding"
    and fatherWishes daughterAssentsToFirst mayCompleteFirst heardBoth clearFromRainald fatherSwears established permitsAlternative wishesNewSpouse choosesInLord marriesNew :: "'proceeding \<Rightarrow> bool"
  assumes firstBranch: "fatherWishes completed \<and> daughterAssentsToFirst completed"
    and completion: "\<forall>p. fatherWishes p \<longrightarrow> daughterAssentsToFirst p \<longrightarrow> mayCompleteFirst p"
    and inquiry: "heardBoth declined \<and> clearFromRainald declined \<and> fatherSwears declined"
    and evidence: "\<forall>p. heardBoth p \<longrightarrow> clearFromRainald p \<longrightarrow> fatherSwears p \<longrightarrow> established p"
    and permission: "\<forall>p. established p \<longrightarrow> permitsAlternative p"
    and requireChoice: "\<forall>p. marriesNew p \<longrightarrow> wishesNewSpouse p \<and> choosesInLord p"
    and stillFree: "\<not> wishesNewSpouse declined"
  shows "(mayCompleteFirst completed \<and> fatherWishes completed \<and> daughterAssentsToFirst completed) \<and> (established declined \<and> permitsAlternative declined \<and> \<not> marriesNew declined) \<and> \<not> (\<forall>p. permitsAlternative p \<longrightarrow> marriesNew p) \<and> (\<forall>p. \<not> choosesInLord p \<longrightarrow> \<not> marriesNew p)"
  using assms by metis

lemma unopposed_cohabitation_for_a_time_supports_the_later_presumption_when_departure_or_protest_was_actually_available:
  fixes canLeaveCase canProtestCase trapped :: "'case"
    and period silent canLeave canProtest evidence :: "'case \<Rightarrow> bool"
  assumes circumstances: "\<forall>x. evidence x \<longleftrightarrow> period x \<and> silent x \<and> (canLeave x \<or> canProtest x)"
    and first: "period canLeaveCase \<and> silent canLeaveCase \<and> canLeave canLeaveCase"
    and second: "period canProtestCase \<and> silent canProtestCase \<and> canProtest canProtestCase"
    and constraint: "period trapped \<and> silent trapped \<and> \<not> canLeave trapped \<and> \<not> canProtest trapped"
  shows "(evidence canLeaveCase \<and> evidence canProtestCase \<and> \<not> evidence trapped) \<and> \<not> (\<forall>x. period x \<longrightarrow> silent x \<longrightarrow> evidence x)"
  using assms by metis

lemma the_presumption_in_pauls_report_of_julian_and_the_canonical_reading_in_the_master_can_apply_to_opposite_parties:
  fixes father daughter :: "'party"
    and dissents :: "'party \<Rightarrow> bool"
    and presumed :: "'party \<Rightarrow> 'party \<Rightarrow> bool"
  assumes parties: "father \<noteq> daughter"
    and silence: "\<not> dissents father"
    and resistance: "dissents daughter"
    and roman: "\<not> dissents father \<longrightarrow> presumed father daughter"
    and rebuttal: "\<forall>p q. dissents p \<longrightarrow> \<not> presumed p q"
  shows "(presumed father daughter \<and> \<not> presumed daughter father \<and> father \<noteq> daughter) \<and> \<not> (\<forall>p q. presumed p q \<longrightarrow> presumed q p)"
  using assms by metis

lemma requiring_the_contracting_daughters_assent_at_betrothal_and_marriage_is_compatible_with_presuming_it_when_she_does_not_resist:
  fixes daughter :: "'person"
    and objectsOpenly presumedAgrees inwardlyAgrees requiredInBetrothal requiredInMarriage betrothed married :: "'person \<Rightarrow> bool"
  assumes silence: "\<not> objectsOpenly daughter"
    and presumption: "\<forall>p. \<not> objectsOpenly p \<longrightarrow> presumedAgrees p"
    and reluctance: "\<not> inwardlyAgrees daughter"
    and daughterParty: "requiredInMarriage daughter"
    and sameParties: "\<forall>p. requiredInMarriage p \<longrightarrow> requiredInBetrothal p"
    and engagement: "\<forall>p. requiredInBetrothal p \<longrightarrow> betrothed p \<longrightarrow> inwardlyAgrees p"
    and nuptials: "\<forall>p. requiredInMarriage p \<longrightarrow> married p \<longrightarrow> inwardlyAgrees p"
  shows "(presumedAgrees daughter \<and> \<not> betrothed daughter \<and> \<not> married daughter) \<and> \<not> (\<forall>p. presumedAgrees p \<longrightarrow> betrothed p \<or> married p) \<and> (\<forall>p. requiredInMarriage p \<longrightarrow> \<not> inwardlyAgrees p \<longrightarrow> \<not> betrothed p \<and> \<not> married p)"
proof -
 note difference = a_rebuttable_presumption_of_consent_does_not_supply_the_partys_inward_assent[where daughter=daughter and objectsOpenly=objectsOpenly and presumedAgrees=presumedAgrees and inwardlyAgrees=inwardlyAgrees, OF silence presumption reluctance]
 show ?thesis using difference reluctance daughterParty sameParties engagement nuptials by blast
qed

lemma the_prohibition_against_compelling_the_persistently_resisting_niece_adds_a_duty_to_the_failure_of_the_pledge_to_form_her_marriage:
  fixes king niece :: "'person"
    and promised consents persistsInRefusal :: "'person \<Rightarrow> bool"
    and marriageForms mayCompel :: "bool"
  assumes royalPromise: "promised king"
    and present: "persistsInRefusal niece"
    and refuses: "\<forall>p. persistsInRefusal p \<longrightarrow> \<not> consents p"
    and personal: "marriageForms \<longrightarrow> consents niece"
    and direction: "mayCompel \<longrightarrow> \<not> persistsInRefusal niece"
  shows "(promised king \<and> \<not> marriageForms \<and> \<not> mayCompel) \<and> \<not> (promised king \<longrightarrow> mayCompel)"
proof -
 note failure = a_kings_sworn_promise_of_his_nieces_hand_cannot_supply_the_nieces_own_free_consent[where king=king and niece=niece and promised=promised and consents=consents and marriageForms=marriageForms, OF royalPromise _ personal]
 have refusal: "\<not> consents niece" using refuses present by blast
 show ?thesis using failure[OF refusal] direction present royalPromise by blast
qed

end
