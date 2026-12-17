theory Lombard_Marital_Office_And_Present_Consent_Arguments
  imports Lombard_Grades_Of_Ministry_And_Simony_Arguments
begin

lemma the_goodness_of_the_original_marital_office_can_precede_its_later_remedial_use:
  fixes eden later :: "'stage"
    and office remedy corruption good :: "'stage \<Rightarrow> bool"
  assumes beginning: "office eden"
    and innocence: "\<not> corruption eden"
    and remedialEnd: "\<forall>t. remedy t \<longrightarrow> corruption t"
    and subsequent: "remedy later"
    and goodOffice: "\<forall>t. office t \<longrightarrow> good t"
  shows "good eden \<and> \<not> remedy eden \<and> remedy later"
proof -
  have stages: "office eden \<and> \<not> remedy eden \<and> remedy later"
    by (rule an_institution_can_acquire_a_remedial_end_after_its_original_office[where innocence=eden and fallen=later and office=office and remedy=remedy and corruption=corruption, OF beginning innocence remedialEnd subsequent])
  show ?thesis using goodOffice stages by blast
qed

lemma a_true_marriage_can_signify_the_union_of_charity_without_the_full_double_figure:
  fixes holyFamily :: "'union"
    and married signifiesCharity bodily fullFigure :: "'union \<Rightarrow> bool"
  assumes marriage: "married holyFamily"
    and agreement: "signifiesCharity holyFamily"
    and continence: "\<not> bodily holyFamily"
    and doubleFigure: "\<forall>x. fullFigure x \<longrightarrow> bodily x"
  shows "(married holyFamily \<and> signifiesCharity holyFamily) \<and> \<not> (\<forall>x. married x \<longrightarrow> fullFigure x)"
  using assms by metis

lemma a_future_marital_promise_alone_cannot_supply_the_present_personal_consent_that_constitutes_a_marriage:
  fixes promise presentPact :: "'pact"
    and future presentConsent married :: "'pact \<Rightarrow> bool"
  assumes prospective: "future promise"
    and noAcceptance: "\<not> presentConsent promise"
    and needed: "\<forall>x. married x \<longrightarrow> presentConsent x"
    and accepted: "presentConsent presentPact"
    and constitutes: "\<forall>x. presentConsent x \<longrightarrow> married x"
  shows "(future promise \<and> \<not> married promise) \<and> married presentPact"
  using assms by metis

lemma different_obligations_after_betrothal_can_follow_from_different_kinds_of_consent:
  fixes futurePact presentPact :: "'pact"
    and calledBetrothal leavesAlone requiresAgreement :: "'pact \<Rightarrow> bool"
  assumes firstName: "calledBetrothal futurePact"
    and secondName: "calledBetrothal presentPact"
    and freedom: "leavesAlone futurePact"
    and claim: "requiresAgreement presentPact"
    and duty: "\<forall>x. requiresAgreement x \<longrightarrow> \<not> leavesAlone x"
  shows "calledBetrothal futurePact \<and> calledBetrothal presentPact \<and> futurePact \<noteq> presentPact"
  using assms by metis

lemma the_death_of_a_prospective_spouse_does_not_always_leave_a_widow:
  fixes survivor :: "'person"
    and betrothed wasMarried widow :: "'person \<Rightarrow> bool"
  assumes pledge: "betrothed survivor"
    and futureOnly: "\<not> wasMarried survivor"
    and loss: "\<forall>p. widow p \<longrightarrow> wasMarried p"
  shows "betrothed survivor \<and> \<not> widow survivor"
  using assms by metis

lemma a_sworn_future_marriage_can_bind_the_promisor_without_constituting_a_present_marriage:
  fixes oath contract :: "'pact"
    and future presentConsent married binds :: "'pact \<Rightarrow> bool"
  assumes prospective: "future oath"
    and noAcceptance: "\<not> presentConsent oath"
    and needed: "\<forall>x. married x \<longrightarrow> presentConsent x"
    and accepted: "presentConsent contract"
    and constitutes: "\<forall>x. presentConsent x \<longrightarrow> married x"
    and pledge: "binds oath"
  shows "(binds oath \<and> \<not> married oath) \<and> married contract"
proof -
  have earlier: "(future oath \<and> \<not> married oath) \<and> married contract"
    by (rule a_future_marital_promise_alone_cannot_supply_the_present_personal_consent_that_constitutes_a_marriage[where promise=oath and presentPact=contract and future=future and presentConsent=presentConsent and married=married, OF prospective noAcceptance needed accepted constitutes])
  show ?thesis using earlier pledge by blast
qed

lemma a_secret_present_pact_can_be_valid_while_its_public_proof_is_unavailable:
  fixes secret :: "'pact"
    and consent married evidence enforce :: "'pact \<Rightarrow> bool"
  assumes present: "consent secret"
    and validity: "\<forall>x. consent x \<longrightarrow> married x"
    and hidden: "\<not> evidence secret"
    and procedure: "\<forall>x. enforce x \<longrightarrow> evidence x"
  shows "married secret \<and> \<not> enforce secret"
  using assms by metis

lemma common_residence_and_intention_of_intercourse_do_not_define_conjugal_association:
  fixes household holyFamily :: "'union"
    and cohabit married intendIntercourse :: "'union \<Rightarrow> bool"
  assumes dwelling: "cohabit household"
    and kinship: "\<not> married household"
    and nuptials: "married holyFamily"
    and virginity: "\<not> intendIntercourse holyFamily"
  shows "\<not> (\<forall>x. cohabit x \<longrightarrow> married x) \<and> \<not> (\<forall>x. married x \<longrightarrow> intendIntercourse x)"
  using assms by metis

lemma being_allowed_can_cover_both_a_conceded_good_and_a_tolerated_fault:
  fixes marriage disorderedUse :: "'act"
    and allowed good :: "'act \<Rightarrow> bool"
  assumes concession: "allowed marriage \<and> good marriage"
    and toleration: "allowed disorderedUse \<and> \<not> good disorderedUse"
  shows "\<not> (\<forall>a. allowed a \<longrightarrow> good a) \<and> \<not> (\<forall>a. allowed a \<longrightarrow> \<not> good a)"
  using assms by metis

lemma an_unexpressed_intention_and_a_freely_expressed_present_formula_have_different_force_in_the_reported_cases:
  fixes silent uttered :: "'case"
    and expressed freeOfCoercion freeOfFraud presentFormula makesBond :: "'case \<Rightarrow> bool"
  assumes silence: "\<not> expressed silent"
    and publicWords: "presentFormula uttered"
    and freedom: "freeOfCoercion uttered"
    and honesty: "freeOfFraud uttered"
    and necessary: "\<forall>c. makesBond c \<longrightarrow> expressed c"
    and sufficient: "\<forall>c. presentFormula c \<longrightarrow> freeOfCoercion c \<longrightarrow> freeOfFraud c \<longrightarrow> makesBond c"
  shows "\<not> makesBond silent \<and> makesBond uttered \<and> silent \<noteq> uttered"
  using assms by metis

lemma bodily_intercourse_is_neither_necessary_nor_sufficient_for_the_marital_bond_on_the_consent_account:
  fixes merelyPhysical holyMarriage :: "'union"
    and consents joinedInBody trulyMarried :: "'union \<Rightarrow> bool"
  assumes withoutConsent: "\<not> consents merelyPhysical"
    and contact: "joinedInBody merelyPhysical"
    and criterion: "\<forall>u. trulyMarried u \<longleftrightarrow> consents u"
    and maritalConsent: "consents holyMarriage"
    and virginity: "\<not> joinedInBody holyMarriage"
  shows "\<not> (\<forall>u. joinedInBody u \<longrightarrow> trulyMarried u) \<and> \<not> (\<forall>u. trulyMarried u \<longrightarrow> joinedInBody u)"
  using assms by metis

lemma bodily_separation_can_leave_intact_the_bond_that_the_cited_author_attributes_to_the_will:
  fixes apart :: "'state"
    and separateInBody consentContinues bondContinues :: "'state \<Rightarrow> bool"
  assumes distance: "separateInBody apart"
    and will: "consentContinues apart"
    and endurance: "\<forall>s. consentContinues s \<longrightarrow> bondContinues s"
  shows "bondContinues apart \<and> \<not> (\<forall>s. separateInBody s \<longrightarrow> \<not> bondContinues s)"
  using assms by metis

lemma the_opponents_two_condition_model_delays_the_bond_until_both_agreement_and_intercourse_are_present:
  fixes pledge unionStage :: "'stage"
    and hasPact hasIntercourse married :: "'stage \<Rightarrow> bool"
  assumes engagement: "hasPact pledge"
    and notYet: "\<not> hasIntercourse pledge"
    and continuing: "hasPact unionStage"
    and laterUnion: "hasIntercourse unionStage"
    and school: "\<forall>t. married t \<longleftrightarrow> hasPact t \<and> hasIntercourse t"
  shows "\<not> married pledge \<and> married unionStage \<and> \<not> (\<forall>t. hasPact t \<longrightarrow> married t)"
  using assms by metis

lemma reciprocal_spousal_claims_exclude_a_unilateral_vow_of_continence_in_the_marriage_addressed_by_gregory:
  fixes spouse partner :: "'person"
    and otherConsents :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and mayDepart :: "'person \<Rightarrow> bool"
  assumes refusal: "\<not> otherConsents partner spouse"
    and claim: "\<forall>p. mayDepart p \<longrightarrow> otherConsents partner p"
  shows "\<not> mayDepart spouse \<and> \<not> (\<forall>p. mayDepart p)"
  using assms by metis

lemma tonsure_alone_does_not_authorize_remaining_in_the_monastery_when_the_earlier_marital_claim_stands:
  fixes husband :: "'person"
    and tonsured released otherGround mayRemain :: "'person \<Rightarrow> bool"
  assumes profession: "tonsured husband"
    and inquiry: "\<not> released husband"
    and noOtherGround: "\<not> otherGround husband"
    and alternatives: "\<forall>p. mayRemain p \<longrightarrow> released p \<or> otherGround p"
  shows "\<not> mayRemain husband \<and> \<not> (\<forall>p. tonsured p \<longrightarrow> mayRemain p)"
  using assms by metis

lemma a_spouse_by_present_pact_can_still_await_delivery_and_intercourse:
  fixes pledged :: "'case"
    and presentConsent wife delivered intercourse :: "'case \<Rightarrow> bool"
  assumes pact: "presentConsent pledged"
    and bond: "\<forall>c. presentConsent c \<longrightarrow> wife c"
    and notDelivered: "\<not> delivered pledged"
    and notConsummated: "\<not> intercourse pledged"
  shows "wife pledged \<and> \<not> (\<forall>c. wife c \<longrightarrow> delivered c) \<and> \<not> (\<forall>c. wife c \<longrightarrow> intercourse c)"
  using assms by metis

lemma permission_to_marry_another_while_the_first_promised_partner_lives_excludes_a_prior_present_bond:
  fixes caseAtIssue :: "'case"
    and presentPact priorBond mayMarryAnother :: "'case \<Rightarrow> bool"
  assumes permission: "mayMarryAnother caseAtIssue"
    and formation: "\<forall>c. presentPact c \<longrightarrow> priorBond c"
    and exclusion: "\<forall>c. priorBond c \<longrightarrow> \<not> mayMarryAnother c"
  shows "\<not> priorBond caseAtIssue \<and> \<not> presentPact caseAtIssue"
  using assms by metis

lemma the_first_present_pact_excludes_a_later_competing_bond_even_if_the_later_pair_has_bodily_union:
  fixes firstUnion laterUnion :: "'union"
    and presentPact binding laterBodilyUnion permitted :: "'union \<Rightarrow> bool"
  assumes earlier: "presentPact firstUnion"
    and formation: "\<forall>u. presentPact u \<longrightarrow> binding u"
    and competition: "binding firstUnion \<longrightarrow> \<not> permitted laterUnion"
    and contact: "laterBodilyUnion laterUnion"
  shows "binding firstUnion \<and> \<not> permitted laterUnion \<and> \<not> (\<forall>u. laterBodilyUnion u \<longrightarrow> permitted u)"
  using assms by metis

lemma the_spouse_of_christs_mother_can_be_named_father_under_the_marital_description_without_begetting_christ:
  fixes joseph mary :: "'person"
    and marriedTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and namedFather begotChrist :: "'person \<Rightarrow> bool"
  assumes marriage: "marriedTo joseph mary"
    and designation: "\<forall>p. marriedTo p mary \<longrightarrow> namedFather p"
    and virginBirth: "\<not> begotChrist joseph"
  shows "namedFather joseph \<and> \<not> (\<forall>p. namedFather p \<longrightarrow> begotChrist p)"
  using assms by metis

lemma the_betrothed_womans_own_permission_to_enter_religion_differs_from_parental_permission_to_pledge_her_to_another:
  fixes entry reassignment :: "'act"
    and allowed :: "'act \<Rightarrow> bool"
  assumes personalChoice: "allowed entry"
    and parentalBar: "\<not> allowed reassignment"
  shows "entry \<noteq> reassignment \<and> \<not> (\<forall>a. allowed a)"
  using assms by metis

lemma a_civil_permission_does_not_settle_the_divine_rule_on_unilateral_dissolution_for_religion:
  fixes departure :: "'course"
    and civillyPermitted permittedByDivineRule :: "'course \<Rightarrow> bool"
  assumes civil: "civillyPermitted departure"
    and divine: "\<not> permittedByDivineRule departure"
  shows "\<not> (\<forall>a. civillyPermitted a \<longrightarrow> permittedByDivineRule a) \<and> (\<exists>a. civillyPermitted a \<and> \<not> permittedByDivineRule a)"
  using assms by metis

lemma extension_of_affinity_to_the_family_of_a_deceased_spouse_can_precede_bodily_union:
  fixes betrothal :: "'union"
    and presentPact bodilyJoined affinityRecognized :: "'union \<Rightarrow> bool"
  assumes pact: "presentPact betrothal"
    and deathBefore: "\<not> bodilyJoined betrothal"
    and canon: "\<forall>u. presentPact u \<longrightarrow> affinityRecognized u"
  shows "affinityRecognized betrothal \<and> \<not> (\<forall>u. affinityRecognized u \<longrightarrow> bodilyJoined u)"
  using assms by metis

lemma the_survivor_of_an_exclusively_future_pledge_does_not_trigger_the_widowhood_impediment_to_orders:
  fixes survivor husband :: "'person"
    and betrothed wasMarried widow :: "'person \<Rightarrow> bool"
    and barredThroughMarriageTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes promise: "betrothed survivor"
    and futureOnly: "\<not> wasMarried survivor"
    and widowhood: "\<forall>p. widow p \<longrightarrow> wasMarried p"
    and requirement: "\<forall>h w. barredThroughMarriageTo h w \<longrightarrow> widow w"
  shows "\<not> widow survivor \<and> \<not> barredThroughMarriageTo husband survivor"
proof -
  have result: "betrothed survivor \<and> \<not> widow survivor" by (rule the_death_of_a_prospective_spouse_does_not_always_leave_a_widow[where survivor=survivor and betrothed=betrothed and wasMarried=wasMarried and widow=widow, OF promise futureOnly widowhood])
  with requirement show ?thesis by blast
qed

lemma the_case_of_the_queens_requested_withdrawal_requires_the_same_choice_from_her_spouse:
  fixes queen king :: "'person"
    and choosesRetirement :: "'person \<Rightarrow> bool"
    and permitted :: "'person \<Rightarrow> bool"
    and mutual :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes petition: "choosesRetirement queen"
    and independent: "\<not> choosesRetirement king"
    and condition: "\<forall>x. permitted x \<longrightarrow> mutual king x"
    and sameLife: "\<forall>x. mutual king x \<longrightarrow> choosesRetirement king"
  shows "(choosesRetirement queen \<and> \<not> permitted queen) \<and> \<not> (\<forall>p. choosesRetirement p \<longrightarrow> permitted p)"
proof -
 have lacking: "\<not> mutual king queen" using sameLife independent by blast
 have restricted: "\<not> permitted queen \<and> \<not> (\<forall>p. permitted p)"
   by (rule reciprocal_spousal_claims_exclude_a_unilateral_vow_of_continence_in_the_marriage_addressed_by_gregory[where spouse=queen and partner=king and otherConsents=mutual and mayDepart=permitted, OF lacking condition])
 show ?thesis using restricted petition by blast
qed

lemma the_counterfactual_prelapsarian_marital_office_is_distinguished_from_the_later_need_for_a_remedy:
  fixes innocence :: "'stage"
    and office corruptDesire goodExercise rewardable :: "'stage \<Rightarrow> bool"
  assumes vocation: "office innocence"
    and integrity: "\<not> corruptDesire innocence"
    and good: "\<forall>s. office s \<longrightarrow> \<not> corruptDesire s \<longrightarrow> goodExercise s"
    and recompense: "\<forall>s. goodExercise s \<longrightarrow> rewardable s"
  shows "(goodExercise innocence \<and> rewardable innocence) \<and> \<not> (\<forall>s. office s \<longrightarrow> corruptDesire s)"
  using assms by metis

lemma a_concession_to_marry_is_distinct_from_a_precept_binding_every_person_in_the_later_condition:
  fixes continent :: "'person"
    and marries underPrecept transgressesByOmission :: "'person \<Rightarrow> bool"
  assumes choice: "\<not> marries continent"
    and innocent: "\<not> transgressesByOmission continent"
    and binding: "\<forall>p. underPrecept p \<longrightarrow> \<not> marries p \<longrightarrow> transgressesByOmission p"
  shows "\<not> underPrecept continent \<and> \<not> (\<forall>p. underPrecept p)"
  using assms by metis

lemma a_good_but_conceded_state_and_a_tolerated_fault_do_not_share_the_same_moral_classification:
  fixes marriage toleratedFault :: "'act"
    and permitted good evil :: "'act \<Rightarrow> bool"
  assumes state: "permitted marriage \<and> good marriage"
    and second: "permitted toleratedFault \<and> \<not> good toleratedFault"
    and opposed: "\<forall>x. evil x \<longrightarrow> \<not> good x"
  shows "(\<not> (\<forall>x. permitted x \<longrightarrow> good x) \<and> \<not> (\<forall>x. permitted x \<longrightarrow> \<not> good x)) \<and> \<not> evil marriage"
proof -
 have distinction: "\<not> (\<forall>x. permitted x \<longrightarrow> good x) \<and> \<not> (\<forall>x. permitted x \<longrightarrow> \<not> good x)"
   by (rule being_allowed_can_cover_both_a_conceded_good_and_a_tolerated_fault[where marriage=marriage and disorderedUse=toleratedFault and allowed=permitted and good=good, OF state second])
 show ?thesis using distinction opposed state by blast
qed

lemma pauls_permitted_marriage_of_a_virgin_and_christs_commendation_at_cana_refute_the_universal_tatian_condemnation:
  fixes cana virginsUnion :: "'union"
    and marriage commended sinful :: "'union \<Rightarrow> bool"
  assumes wedding: "marriage cana"
    and event: "commended cana"
    and conduct: "\<forall>x. commended x \<longrightarrow> \<not> sinful x"
    and virgin: "marriage virginsUnion"
    and apostle: "\<not> sinful virginsUnion"
  shows "(marriage cana \<and> \<not> sinful cana) \<and> (marriage virginsUnion \<and> \<not> sinful virginsUnion) \<and> \<not> (\<forall>x. marriage x \<longrightarrow> sinful x)"
  using assms by metis

lemma the_negative_testimony_about_imperfect_marriage_can_be_restricted_to_fullness_of_the_twofold_figure:
  fixes marian other :: "'union"
    and married signifiesCharity bodily fullFigure lessHoly :: "'union \<Rightarrow> bool"
  assumes truth: "married marian"
    and unity: "signifiesCharity marian"
    and virginal: "\<not> bodily marian"
    and condition: "\<forall>u. fullFigure u \<longrightarrow> bodily u"
    and counter: "\<not> lessHoly marian"
    and otherMarriage: "married other"
    and completed: "fullFigure other"
  shows "(married marian \<and> \<not> fullFigure marian) \<and> \<not> (\<forall>u. married u \<longrightarrow> \<not> fullFigure u \<longrightarrow> lessHoly u) \<and> (married other \<and> fullFigure other)"
proof -
 have incomplete: "\<not> fullFigure marian" using virginal condition by blast
 have earlier: "(married marian \<and> signifiesCharity marian) \<and> \<not> (\<forall>x. married x \<longrightarrow> fullFigure x)"
  by (rule a_true_marriage_can_signify_the_union_of_charity_without_the_full_double_figure[where holyFamily=marian and married=married and signifiesCharity=signifiesCharity and bodily=bodily and fullFigure=fullFigure, OF truth unity virginal condition])
 show ?thesis using earlier incomplete counter otherMarriage completed by auto
qed

lemma the_goodness_of_marriage_also_follows_from_its_admitted_status_as_a_sacred_sign:
  fixes marriage :: "'institution"
    and sacrament sacredSign good :: "'institution \<Rightarrow> bool"
  assumes classification: "sacrament marriage"
    and sacramentalCharacter: "\<forall>r. sacrament r \<longrightarrow> sacredSign r"
    and worthy: "\<forall>r. sacredSign r \<longrightarrow> good r"
  shows "good marriage \<and> \<not> (sacrament marriage \<and> \<not> good marriage)"
  using assms by metis

lemma the_spouses_love_signified_by_marriage_is_presented_as_an_obligation_without_presuming_its_fulfilment:
  fixes caseInView :: "'union"
    and marital commandedLove owesLove fulfilsLove :: "'union \<Rightarrow> bool"
  assumes marriage: "marital caseInView"
    and pauline: "\<forall>u. marital u \<longrightarrow> commandedLove u"
    and imperative: "\<forall>u. commandedLove u \<longrightarrow> owesLove u"
  shows "owesLove caseInView \<and> (\<not> fulfilsLove caseInView \<longrightarrow> (\<exists>u. owesLove u \<and> \<not> fulfilsLove u))"
  using assms by metis

lemma the_synodal_rule_requires_episcopal_knowledge_even_when_both_spouses_choose_the_religious_separation:
  fixes proposal :: "'course"
    and bothConsent bishopInformed permitted :: "'course \<Rightarrow> bool"
  assumes common: "bothConsent proposal"
    and properRule: "\<forall>a. permitted a \<longrightarrow> bothConsent a \<and> bishopInformed a"
  shows "(\<not> bishopInformed proposal \<longrightarrow> \<not> permitted proposal) \<and> (\<not> bishopInformed proposal \<longrightarrow> \<not> (\<forall>a. bothConsent a \<longrightarrow> permitted a))"
  using assms by metis

lemma the_conciliar_examples_distinguish_a_personal_penalty_from_the_status_of_an_earlier_marital_pledge:
  fixes innocent offender :: "'person"
    and mayMarry presentPact priorBond penalBar :: "'person \<Rightarrow> bool"
  assumes permission: "mayMarry innocent"
    and formation: "\<forall>x. presentPact x \<longrightarrow> priorBond x"
    and existing: "\<forall>x. priorBond x \<longrightarrow> \<not> mayMarry x"
    and sanction: "penalBar offender"
    and effect: "\<forall>x. penalBar x \<longrightarrow> \<not> mayMarry x"
  shows "(\<not> priorBond innocent \<and> \<not> presentPact innocent) \<and> \<not> mayMarry offender \<and> innocent \<noteq> offender"
proof -
 have prior: "\<not> priorBond innocent \<and> \<not> presentPact innocent"
   by (rule permission_to_marry_another_while_the_first_promised_partner_lives_excludes_a_prior_present_bond[where caseAtIssue=innocent and presentPact=presentPact and priorBond=priorBond and mayMarryAnother=mayMarry, OF permission formation existing])
 show ?thesis using prior effect sanction permission by blast
qed

lemma pelagiuss_answer_removes_the_widowhood_impediment_without_deciding_every_requirement_for_orders:
  fixes survivor husband :: "'person"
    and betrothed wasMarried widow otherBar eligible :: "'person \<Rightarrow> bool"
    and barredThroughMarriageTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes pledge: "betrothed survivor"
    and futureOnly: "\<not> wasMarried survivor"
    and widowhood: "\<forall>p. widow p \<longrightarrow> wasMarried p"
    and requirement: "\<forall>h w. barredThroughMarriageTo h w \<longrightarrow> widow w"
    and independent: "\<forall>h. otherBar h \<longrightarrow> \<not> eligible h"
  shows "\<not> barredThroughMarriageTo husband survivor \<and> (otherBar husband \<longrightarrow> \<not> eligible husband)"
proof -
 have particular: "\<not> widow survivor \<and> \<not> barredThroughMarriageTo husband survivor"
  by (rule the_survivor_of_an_exclusively_future_pledge_does_not_trigger_the_widowhood_impediment_to_orders[where survivor=survivor and husband=husband and betrothed=betrothed and wasMarried=wasMarried and widow=widow and barredThroughMarriageTo=barredThroughMarriageTo, OF pledge futureOnly widowhood requirement])
 show ?thesis using particular independent by blast
qed

lemma breach_of_an_earlier_oath_calls_for_penance_while_a_later_valid_marriage_stands:
  fixes oath later :: "'pact"
    and future present married binds broken requiresPenance dissoluble :: "'pact \<Rightarrow> bool"
  assumes promise: "future oath"
    and futureOnly: "\<not> present oath"
    and condition: "\<forall>x. married x \<longrightarrow> present x"
    and accepted: "present later"
    and contract: "\<forall>x. present x \<longrightarrow> married x"
    and binding: "binds oath"
    and breach: "broken oath"
    and penance: "\<forall>x. binds x \<longrightarrow> broken x \<longrightarrow> requiresPenance x"
    and permanence: "\<forall>x. married x \<longrightarrow> \<not> dissoluble x"
  shows "(requiresPenance oath \<and> \<not> married oath) \<and> (married later \<and> \<not> dissoluble later)"
proof -
 have stages: "(binds oath \<and> \<not> married oath) \<and> married later"
  by (rule a_sworn_future_marriage_can_bind_the_promisor_without_constituting_a_present_marriage[where oath=oath and contract=later and future=future and presentConsent=present and married=married and binds=binds, OF promise futureOnly condition accepted contract binding])
 show ?thesis using stages penance permanence breach by blast
qed

lemma the_legal_oath_formula_admits_a_reading_as_future_duty_and_a_reading_as_present_acceptance:
  fixes vow acceptance :: "'pact"
    and onlyFuture presentlyAccepts owesPerformance isMarried :: "'pact \<Rightarrow> bool"
  assumes future: "onlyFuture vow"
    and perform: "\<forall>p. onlyFuture p \<longrightarrow> owesPerformance p"
    and laterOnly: "\<forall>p. onlyFuture p \<longrightarrow> \<not> presentlyAccepts p"
    and needed: "\<forall>p. isMarried p \<longrightarrow> presentlyAccepts p"
    and agreement: "presentlyAccepts acceptance"
    and forms: "\<forall>p. presentlyAccepts p \<longrightarrow> isMarried p"
  shows "(owesPerformance vow \<and> \<not> isMarried vow) \<and> isMarried acceptance"
  using assms by metis

lemma evaristuss_marriage_solemnities_can_be_owed_even_when_their_absence_leaves_a_marriage_substantially_valid:
  fixes privatePact :: "'pact"
    and present married publicSolemnity dulyCelebrated illicitInSubstance :: "'pact \<Rightarrow> bool"
  assumes acceptance: "present privatePact"
    and substance: "\<forall>p. present p \<longrightarrow> married p"
    and hidden: "\<not> publicSolemnity privatePact"
    and decorum: "\<forall>p. dulyCelebrated p \<longrightarrow> publicSolemnity p"
    and contrary: "\<forall>p. married p \<longrightarrow> \<not> illicitInSubstance p"
  shows "married privatePact \<and> \<not> dulyCelebrated privatePact \<and> \<not> illicitInSubstance privatePact"
  using assms by metis

lemma public_acknowledgment_can_change_the_courts_competence_while_the_earlier_secret_marriage_remains_the_same:
  fixes pact :: "'pact"
    and earlier later :: "'stage"
    and present married :: "'pact \<Rightarrow> bool"
    and evidence mayJudge :: "'stage \<Rightarrow> 'pact \<Rightarrow> bool"
  assumes consent: "present pact"
    and formation: "\<forall>p. present p \<longrightarrow> married p"
    and hidden: "\<not> evidence earlier pact"
    and procedure: "\<forall>p. mayJudge earlier p \<longrightarrow> evidence earlier p"
    and acknowledged: "evidence later pact"
    and admission: "\<forall>p. evidence later p \<longrightarrow> mayJudge later p"
  shows "married pact \<and> \<not> mayJudge earlier pact \<and> mayJudge later pact"
proof -
 have atFirst: "married pact \<and> \<not> mayJudge earlier pact"
  by (rule a_secret_present_pact_can_be_valid_while_its_public_proof_is_unavailable[where secret=pact and consent=present and married=married and evidence="evidence earlier" and enforce="mayJudge earlier", OF consent formation hidden procedure])
 show ?thesis using atFirst acknowledged admission by blast
qed

lemma a_requirement_of_intended_intercourse_would_make_marys_marital_consent_conflict_with_her_professed_purpose:
  fixes mary :: "'person"
    and married purpose intendsIntercourse faithfulToPurpose :: "'person \<Rightarrow> bool"
  assumes union: "married mary"
    and intention: "purpose mary"
    and fidelity: "faithfulToPurpose mary"
    and contradiction: "\<forall>x. purpose x \<longrightarrow> intendsIntercourse x \<longrightarrow> \<not> faithfulToPurpose x"
  shows "\<not> intendsIntercourse mary \<and> \<not> (\<forall>x. married x \<longrightarrow> intendsIntercourse x)"
  using assms by metis

lemma the_genesis_sign_of_the_side_supplies_the_partnership_reading_of_the_present_marital_formula:
  fixes head foot side selected :: "'part"
    and rule servitude partnership :: "'part \<Rightarrow> bool"
  assumes alternatives: "selected = head \<or> selected = foot \<or> selected = side"
    and headSign: "rule head"
    and footSign: "servitude foot"
    and companionship: "\<not> rule selected \<and> \<not> servitude selected"
    and typology: "partnership side"
  shows "selected = side \<and> partnership selected"
proof -
 have choice: "selected = side"
  by (rule the_side_is_the_fitting_sign_when_rule_and_servitude_are_both_excluded[where head=head and foot=foot and side=side and selected=selected and rule=rule and servitude=servitude, OF alternatives headSign footSign companionship])
 show ?thesis using choice typology by simp
qed

lemma a_joint_religious_separation_qualifies_the_ordinary_duty_of_cohabitation_without_erasing_the_partnership:
  fixes caseInView :: "'union"
    and presentPartnership married jointReligiousSeparation owesResidence :: "'union \<Rightarrow> bool"
  assumes acceptance: "presentPartnership caseInView"
    and formation: "\<forall>u. presentPartnership u \<longrightarrow> married u"
    and regular: "\<forall>u. married u \<longrightarrow> \<not> jointReligiousSeparation u \<longrightarrow> owesResidence u"
    and exceptional: "\<forall>u. jointReligiousSeparation u \<longrightarrow> \<not> owesResidence u"
  shows "married caseInView \<and> (\<not> jointReligiousSeparation caseInView \<longrightarrow> owesResidence caseInView) \<and> (jointReligiousSeparation caseInView \<longrightarrow> \<not> owesResidence caseInView)"
  using assms by metis

lemma the_definition_by_indivisible_life_entails_exclusivity_within_its_stated_scope:
  fixes within beyond :: "'union"
    and described eligible faithful :: "'union \<Rightarrow> bool"
    and bothLive bond admitsAnother :: "'union \<Rightarrow> 'time \<Rightarrow> bool"
  assumes included: "described within"
    and restriction: "\<forall>u. described u \<longrightarrow> eligible u \<and> faithful u"
    and continuity: "\<forall>u t. described u \<longrightarrow> bothLive u t \<longrightarrow> bond u t"
    and exclusivity: "\<forall>u t. bond u t \<longrightarrow> \<not> admitsAnother u t"
    and outside: "\<not> faithful beyond"
  shows "(eligible within \<and> faithful within) \<and> (\<forall>t. bothLive within t \<longrightarrow> bond within t \<and> \<not> admitsAnother within t) \<and> \<not> described beyond"
  using assms by blast

lemma the_consent_of_the_parties_and_the_presence_of_the_rites_answer_different_questions_in_nicholass_response:
  fixes solemn humble :: "'union"
    and consents allRites joinedInBody trulyMarried :: "'union \<Rightarrow> bool"
  assumes withoutConsent: "\<not> consents solemn"
    and ritual: "allRites solemn"
    and contact: "joinedInBody solemn"
    and personal: "\<forall>u. trulyMarried u \<longleftrightarrow> consents u"
    and agreement: "consents humble"
    and poverty: "\<not> allRites humble"
  shows "(allRites solemn \<and> joinedInBody solemn \<and> \<not> trulyMarried solemn) \<and> (trulyMarried humble \<and> \<not> allRites humble) \<and> \<not> (\<forall>u. allRites u \<and> joinedInBody u \<longrightarrow> trulyMarried u) \<and> \<not> (\<forall>u. trulyMarried u \<longrightarrow> allRites u)"
  using assms by blast

lemma the_outward_judgment_and_the_bond_in_conscience_can_diverge_in_the_later_gloss_on_lombards_words:
  fixes silent uttered :: "'case"
    and expressed freeOfCoercion noOutwardFraud presentFormula outwardBond inwardConsent bondInConscience :: "'case \<Rightarrow> bool"
  assumes silence: "\<not> expressed silent"
    and words: "presentFormula uttered"
    and freedom: "freeOfCoercion uttered"
    and appearance: "noOutwardFraud uttered"
    and evidence: "\<forall>c. outwardBond c \<longrightarrow> expressed c"
    and decision: "\<forall>c. presentFormula c \<longrightarrow> freeOfCoercion c \<longrightarrow> noOutwardFraud c \<longrightarrow> outwardBond c"
    and simulation: "\<not> inwardConsent uttered"
    and intention: "\<forall>c. bondInConscience c \<longrightarrow> inwardConsent c"
  shows "(\<not> outwardBond silent \<and> outwardBond uttered) \<and> \<not> bondInConscience uttered \<and> \<not> (\<forall>c. outwardBond c \<longrightarrow> bondInConscience c)"
proof -
  have ext: "\<not> outwardBond silent \<and> outwardBond uttered \<and> silent \<noteq> uttered"
    by (rule an_unexpressed_intention_and_a_freely_expressed_present_formula_have_different_force_in_the_reported_cases[where silent=silent and uttered=uttered and expressed=expressed and freeOfCoercion=freeOfCoercion and freeOfFraud=noOutwardFraud and presentFormula=presentFormula and makesBond=outwardBond, OF silence words freedom appearance evidence decision])
  show ?thesis using ext simulation intention by blast
qed

lemma deferred_delivery_can_accompany_either_a_future_pledge_or_an_already_effective_present_pact:
  fixes promised accepted :: "'case"
    and future presentConsent wife delivered intercourse :: "'case \<Rightarrow> bool"
  assumes promise: "future promised"
    and noPresent: "\<not> presentConsent promised"
    and necessary: "\<forall>c. wife c \<longrightarrow> presentConsent c"
    and acceptance: "presentConsent accepted"
    and formation: "\<forall>c. presentConsent c \<longrightarrow> wife c"
    and custom: "\<not> delivered promised"
    and awaits: "\<not> delivered accepted"
    and virgin: "\<not> intercourse accepted"
  shows "(\<not> delivered promised \<and> \<not> wife promised) \<and> (\<not> delivered accepted \<and> wife accepted) \<and> \<not> (\<forall>c. \<not> delivered c \<longrightarrow> wife c) \<and> \<not> (\<forall>c. \<not> delivered c \<longrightarrow> \<not> wife c)"
proof -
  have kinds: "(future promised \<and> \<not> wife promised) \<and> wife accepted"
    by (rule a_future_marital_promise_alone_cannot_supply_the_present_personal_consent_that_constitutes_a_marriage[where promise=promised and presentPact=accepted and future=future and presentConsent=presentConsent and married=wife, OF promise noPresent necessary acceptance formation])
  have spouse: "wife accepted \<and> \<not> (\<forall>c. wife c \<longrightarrow> delivered c) \<and> \<not> (\<forall>c. wife c \<longrightarrow> intercourse c)"
    by (rule a_spouse_by_present_pact_can_still_await_delivery_and_intercourse[where pledged=accepted and presentConsent=presentConsent and wife=wife and delivered=delivered and intercourse=intercourse, OF acceptance formation awaits virgin])
  from kinds have absent: "\<not> wife promised" by blast
  from spouse have real: "wife accepted" by blast
  show ?thesis using absent real custom awaits by blast
qed

lemma the_two_possible_findings_on_agathosas_petition_call_for_opposite_decisions_about_the_husband_despite_the_same_tonsure:
  fixes confirmed unfounded :: "'finding"
    and tonsured consent promise exception mayRemain returnDue :: "'finding \<Rightarrow> bool"
  assumes sameTonsure: "tonsured confirmed \<and> tonsured unfounded"
    and first: "promise confirmed"
    and second: "\<not> consent unfounded \<and> \<not> promise unfounded \<and> \<not> exception unfounded"
    and approval: "\<forall>x. consent x \<or> promise x \<longrightarrow> mayRemain x"
    and grounds: "\<forall>x. mayRemain x \<longrightarrow> (consent x \<or> promise x) \<or> exception x"
    and remedy: "\<forall>x. \<not> mayRemain x \<longrightarrow> returnDue x"
  shows "(mayRemain confirmed \<and> \<not> mayRemain unfounded \<and> returnDue unfounded) \<and> (tonsured confirmed \<and> tonsured unfounded \<and> confirmed \<noteq> unfounded) \<and> \<not> (\<forall>x. tonsured x \<longrightarrow> mayRemain x)"
proof -
 have absent: "\<not> (consent unfounded \<or> promise unfounded)" and noOther: "\<not> exception unfounded" using second by blast+
 have tonsure: "tonsured unfounded" using sameTonsure by blast
 note negative = tonsure_alone_does_not_authorize_remaining_in_the_monastery_when_the_earlier_marital_claim_stands[where husband=unfounded and tonsured=tonsured and released="\<lambda>x. consent x \<or> promise x" and otherGround=exception and mayRemain=mayRemain, OF tonsure absent noOther grounds]
 have positive: "mayRemain confirmed" using first approval by blast
 show ?thesis using sameTonsure positive negative remedy by blast
qed

lemma the_wifes_own_promise_and_her_permission_for_her_husbands_departure_are_two_different_matters_to_establish:
  fixes pledged consentOnly :: "'finding"
    and allowsDeparture promisesChange hasGround owedByPromise :: "'finding \<Rightarrow> bool"
  assumes promise: "promisesChange pledged"
    and consent: "allowsDeparture consentOnly"
    and noPromise: "\<not> promisesChange consentOnly"
    and inquiry: "\<forall>f. hasGround f \<longleftrightarrow> allowsDeparture f \<or> promisesChange f"
    and obligation: "\<forall>f. owedByPromise f \<longleftrightarrow> promisesChange f"
  shows "(hasGround pledged \<and> owedByPromise pledged) \<and> (hasGround consentOnly \<and> \<not> owedByPromise consentOnly) \<and> \<not> (\<forall>f. hasGround f \<longrightarrow> owedByPromise f)"
  using assms by metis

lemma a_shared_commitment_to_continence_and_the_risk_imposed_by_unilateral_departure_bear_different_judgments_in_gregorys_letters:
  fixes husband wife :: "'person"
    and joint unilateral :: "'course"
    and chosenBy :: "'course \<Rightarrow> 'person \<Rightarrow> bool"
    and shared :: "'course \<Rightarrow> bool"
    and consents :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and mayDepart :: "'person \<Rightarrow> bool"
    and exposed alreadyFell :: "'person \<Rightarrow> bool"
  assumes common: "chosenBy joint husband \<and> chosenBy joint wife"
    and oneSide: "chosenBy unilateral husband \<and> \<not> chosenBy unilateral wife"
    and union: "\<forall>c. shared c \<longleftrightarrow> chosenBy c husband \<and> chosenBy c wife"
    and refusal: "\<not> consents wife husband"
    and claim: "\<forall>x. mayDepart x \<longrightarrow> consents wife x"
    and danger: "exposed wife"
    and openCase: "\<not> alreadyFell wife"
  shows "(shared joint \<and> \<not> shared unilateral \<and> joint \<noteq> unilateral) \<and> \<not> mayDepart husband \<and> (exposed wife \<and> \<not> alreadyFell wife) \<and> \<not> (\<forall>p. exposed p \<longrightarrow> alreadyFell p)"
proof -
 note blocked = reciprocal_spousal_claims_exclude_a_unilateral_vow_of_continence_in_the_marriage_addressed_by_gregory[where spouse=husband and partner=wife and otherConsents=consents and mayDepart=mayDepart, OF refusal claim]
 have together: "shared joint" and denied: "\<not> shared unilateral" using common oneSide union by blast+
 show ?thesis using together denied blocked danger openCase by blast
qed

end
