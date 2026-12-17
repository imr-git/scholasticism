theory Lombard_Oath_Obligation_And_Grace_Arguments
  imports Lombard_Decalogue_And_Veracity_Arguments
begin

lemma a_rash_false_oath_can_be_perjury_without_an_intention_to_speak_against_ones_mind:
  fixes rash :: "'oath"
    and falseSworn contraryToMind perjury :: "'oath \<Rightarrow> bool"
  assumes error: "falseSworn rash"
    and honestBelief: "\<not> contraryToMind rash"
    and ruleOfOaths: "\<forall>x. falseSworn x \<longrightarrow> perjury x"
  shows "perjury rash \<and> \<not> (\<forall>x. perjury x \<longrightarrow> contraryToMind x)"
  using assms by metis

lemma a_sincere_promise_can_incur_liability_at_breach_without_initial_fraud:
  fixes promise deadline :: "'stage"
    and sincere breached liable fraudulent :: "'stage \<Rightarrow> bool"
  assumes first: "sincere promise"
    and honesty: "\<forall>t. sincere t \<longrightarrow> \<not> fraudulent t"
    and later: "breached deadline"
    and forfeit: "\<forall>t. breached t \<longrightarrow> liable t"
  shows "\<not> fraudulent promise \<and> liable deadline"
  using assms by metis

lemma reliance_on_a_faithfully_kept_pact_does_not_require_approval_of_the_improper_invocation:
  fixes pact invocation :: "'aspect"
    and good improper approved relyOn :: "'aspect \<Rightarrow> bool"
  assumes performance: "good pact"
    and wrong: "improper invocation"
    and useGood: "\<forall>x. good x \<longrightarrow> relyOn x"
    and reject: "\<forall>x. improper x \<longrightarrow> \<not> approved x"
  shows "relyOn pact \<and> \<not> approved invocation"
  using assms by metis

lemma refusal_to_perform_a_wrongful_oath_does_not_remove_fault_in_having_sworn_it:
  fixes oath :: "'oath"
    and forbidden taken guiltySwearing dutyToPerform :: "'oath \<Rightarrow> bool"
  assumes bad: "forbidden oath"
    and undertaken: "taken oath"
    and fault: "\<forall>x. taken x \<longrightarrow> forbidden x \<longrightarrow> guiltySwearing x"
    and right: "\<forall>x. dutyToPerform x \<longrightarrow> \<not> forbidden x"
  shows "guiltySwearing oath \<and> \<not> dutyToPerform oath"
  using assms by metis

lemma prohibiting_an_internal_desire_reaches_a_case_without_the_corresponding_external_act:
  fixes desire :: "'case"
    and covets takes forbiddenByLast :: "'case \<Rightarrow> bool"
  assumes interior: "covets desire"
    and unperformed: "\<not> takes desire"
    and command: "\<forall>x. covets x \<longrightarrow> forbiddenByLast x"
  shows "forbiddenByLast desire \<and> \<not> (\<forall>x. forbiddenByLast x \<longrightarrow> takes x)"
  using assms by metis

lemma a_good_command_can_add_transgression_when_its_observance_requires_grace:
  fixes hearer :: "'person"
    and bound grace fulfills transgresses :: "'person \<Rightarrow> bool"
    and goodLaw :: "bool"
  assumes good: "goodLaw"
    and command: "bound hearer"
    and unaided: "\<not> grace hearer"
    and required: "\<forall>p. fulfills p \<longrightarrow> grace p"
    and failure: "\<forall>p. bound p \<longrightarrow> \<not> fulfills p \<longrightarrow> transgresses p"
  shows "goodLaw \<and> transgresses hearer"
  using assms by metis

lemma an_oath_needed_because_of_anothers_weakness_need_not_be_wrong_in_the_speaker:
  fixes hearer :: "'subject"
    and oath :: "'act"
    and weak :: "'subject \<Rightarrow> bool"
    and occasionedBy :: "'act \<Rightarrow> 'subject \<Rightarrow> bool"
    and sinful :: "'act \<Rightarrow> bool"
  assumes infirm: "weak hearer"
    and occasion: "occasionedBy oath hearer"
    and permitted: "\<not> sinful oath"
  shows "\<not> (\<forall>a p. occasionedBy a p \<longrightarrow> weak p \<longrightarrow> sinful a)"
  using assms by metis

lemma different_oath_formulas_can_invoke_the_same_witness:
  fixes byGod godIsWitness :: "'formula"
    and divine :: "'witness"
    and invokes :: "'formula \<Rightarrow> 'witness"
  assumes words: "byGod \<noteq> godIsWitness"
    and first: "invokes byGod = divine"
    and second: "invokes godIsWitness = divine"
  shows "\<exists>x y. x \<noteq> y \<and> invokes x = invokes y"
  using assms by metis

lemma knowledge_of_impending_perjury_changes_the_assessment_of_exacting_an_oath:
  fixes honestInquiry trap :: "'demand"
    and requests knowsFalse culpable :: "'demand \<Rightarrow> bool"
  assumes sameKind: "requests honestInquiry \<and> requests trap"
    and inquiry: "\<not> culpable honestInquiry"
    and foreknowledge: "knowsFalse trap"
    and incites: "\<forall>x. requests x \<longrightarrow> knowsFalse x \<longrightarrow> culpable x"
  shows "(\<exists>x. requests x \<and> culpable x) \<and> (\<exists>x. requests x \<and> \<not> culpable x)"
  using assms by metis

lemma creation_can_be_pledged_to_god_in_an_oath_without_becoming_its_divine_witness:
  fixes byGod byChild :: "'formula"
    and god child :: "'reality"
    and witness pledged :: "'formula \<Rightarrow> 'reality \<Rightarrow> bool"
    and toGod :: "'formula \<Rightarrow> bool"
  assumes invokes: "witness byGod god"
    and pledge: "pledged byChild child"
    and address: "toGod byChild"
    and distinction: "\<not> witness byChild child"
  shows "(\<exists>f x. pledged f x \<and> toGod f \<and> \<not> witness f x) \<and> (\<exists>f x. witness f x) \<and> \<not> (\<forall>f x. pledged f x \<longrightarrow> witness f x)"
  using assms by metis

lemma the_gospel_derives_its_holiness_from_the_creator_in_the_comparison_of_oaths:
  fixes god gospel creature :: "'object"
    and sanctifiedBy :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
    and solemnity :: "'object \<Rightarrow> nat"
  assumes scripture: "sanctifiedBy gospel god"
    and other: "sanctifiedBy creature god"
    and sourcePriority: "\<forall>x y. sanctifiedBy x y \<longrightarrow> solemnity x < solemnity y"
  shows "solemnity gospel < solemnity god \<and> solemnity creature < solemnity god \<and> \<not> sanctifiedBy god gospel \<and> \<not> (solemnity god \<le> solemnity gospel)"
proof -
 have gospel_rank: "solemnity gospel < solemnity god" using scripture sourcePriority by blast
 have creature_rank: "solemnity creature < solemnity god" using other sourcePriority by blast
 have no_reverse: "\<not> sanctifiedBy god gospel" using sourcePriority gospel_rank by (metis less_asym)
 show ?thesis using gospel_rank creature_rank no_reverse by simp
qed

lemma a_private_true_construction_cannot_cancel_the_two_wrongs_in_a_deliberately_equivocal_oath:
  fixes oath :: "'oath"
    and reserved heard sworn :: "'oath \<Rightarrow> 'meaning"
    and trueContent :: "'meaning \<Rightarrow> bool"
    and deceptiveIntent misusesName wrongsNeighbor :: "'oath \<Rightarrow> bool"
  assumes reservation: "trueContent (reserved oath)"
    and audience: "\<not> trueContent (heard oath)"
    and judgedByHearer: "sworn oath = heard oath"
    and intent: "deceptiveIntent oath"
    and name: "\<forall>v. \<not> trueContent (sworn v) \<longrightarrow> misusesName v"
    and fraud: "\<forall>v. deceptiveIntent v \<longrightarrow> reserved v \<noteq> heard v \<longrightarrow> wrongsNeighbor v"
  shows "reserved oath \<noteq> heard oath \<and> \<not> trueContent (sworn oath) \<and> misusesName oath \<and> wrongsNeighbor oath"
  using assms by metis

lemma a_true_report_of_rain_sworn_against_ones_belief_and_a_rash_false_report_supply_distinct_cases_of_perjury:
  fixes mistake calculated rain :: "'oath"
    and trueContent contrary swornRashly perjury :: "'oath \<Rightarrow> bool"
  assumes first: "\<not> trueContent mistake \<and> swornRashly mistake \<and> \<not> contrary mistake"
    and second: "\<not> trueContent calculated \<and> contrary calculated"
    and weather: "trueContent rain \<and> contrary rain"
    and recklessness: "\<forall>report. (\<not> trueContent report \<and> swornRashly report) \<longrightarrow> perjury report"
    and insincerity: "\<forall>report. contrary report \<longrightarrow> perjury report"
  shows "(perjury mistake \<and> perjury calculated \<and> perjury rain) \<and> \<not> (\<forall>report. perjury report \<longrightarrow> \<not> trueContent report) \<and> \<not> (\<forall>report. perjury report \<longrightarrow> contrary report) \<and> (mistake \<noteq> rain \<and> calculated \<noteq> rain)"
proof -
 have care: "(\<lambda>report. \<not> trueContent report \<and> swornRashly report) mistake" using first by simp
 have honest: "\<not> contrary mistake" using first by blast
 note rash = a_rash_false_oath_can_be_perjury_without_an_intention_to_speak_against_ones_mind[where rash=mistake and falseSworn="\<lambda>report. \<not> trueContent report \<and> swornRashly report" and contraryToMind=contrary and perjury=perjury, OF care honest recklessness]
 show ?thesis using rash first second weather insincerity by metis
qed

lemma pauls_sincere_announced_journey_is_not_by_that_fact_a_counterexample_to_the_rule_for_a_rash_assertory_oath:
  fixes undertaking change :: "'occasion"
    and sincere fraudulent currentAssertion breached liable :: "'occasion \<Rightarrow> bool"
  assumes intent: "sincere undertaking"
    and honesty: "\<forall>t. sincere t \<longrightarrow> \<not> fraudulent t"
    and promissory: "\<not> currentAssertion undertaking"
    and failure: "breached change"
    and forfeit: "\<forall>t. breached t \<longrightarrow> liable t"
    and initial: "\<not> liable undertaking"
  shows "(\<not> fraudulent undertaking \<and> \<not> currentAssertion undertaking \<and> \<not> liable undertaking) \<and> liable change \<and> undertaking \<noteq> change \<and> \<not> (\<forall>t. liable t \<longrightarrow> liable undertaking)"
proof -
 note time = a_sincere_promise_can_incur_liability_at_breach_without_initial_fraud[where promise=undertaking and deadline=change and sincere=sincere and breached=breached and liable=liable and fraudulent=fraudulent, OF intent honesty failure forfeit]
 show ?thesis using time promissory initial by metis
qed

lemma the_ruler_named_in_josephs_oath_can_differ_from_the_source_of_authority_revered_in_him:
  fixes attestation :: "'reading"
    and ruler creator :: "'reality"
    and names reveres :: "'reading \<Rightarrow> 'reality"
  assumes name: "names attestation = ruler"
    and honor: "reveres attestation = creator"
    and distinct: "ruler \<noteq> creator"
  shows "(names attestation \<noteq> reveres attestation \<and> reveres attestation = creator) \<and> \<not> (\<forall>r. names r = reveres r)"
  using assms by metis

lemma naming_pharaohs_life_can_revere_the_divine_source_of_his_office_without_giving_the_ruler_divine_honor:
  fixes joseph misguided careless :: "'formula"
    and pharaoh creator :: "'referent"
    and names reveres :: "'formula \<Rightarrow> 'referent"
    and believesUnbound :: "'formula \<Rightarrow> bool"
  assumes name: "names joseph = pharaoh"
    and honor: "reveres joseph = creator"
    and distinct: "pharaoh \<noteq> creator"
    and abuse: "names misguided = pharaoh \<and> reveres misguided = pharaoh"
    and levity: "believesUnbound careless"
    and fidelity: "\<not> believesUnbound joseph"
  shows "(names joseph \<noteq> reveres joseph \<and> \<not> believesUnbound joseph) \<and> \<not> (\<forall>f. names f = reveres f) \<and> (joseph \<noteq> misguided \<and> joseph \<noteq> careless)"
proof -
 note roles = the_ruler_named_in_josephs_oath_can_differ_from_the_source_of_authority_revered_in_him[where attestation=joseph and ruler=pharaoh and creator=creator and names=names and reveres=reveres, OF name honor distinct]
 show ?thesis using roles abuse fidelity levity by metis
qed

lemma counting_the_faults_in_a_false_oath_and_ranking_the_holiness_of_what_is_named_can_give_opposite_orders:
  fixes creator gospel creature :: "'object"
    and sanctifiedBy :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
    and solemnity faults :: "'object \<Rightarrow> nat"
  assumes scripture: "sanctifiedBy gospel creator"
    and dependent: "sanctifiedBy creature creator"
    and priority: "\<forall>x y. sanctifiedBy x y \<longrightarrow> solemnity x < solemnity y"
    and doubleFault: "faults creator < faults creature"
  shows "(solemnity creature < solemnity creator \<and> faults creator < faults creature) \<and> \<not> (\<forall>x y. faults x < faults y \<longrightarrow> solemnity x < solemnity y) \<and> \<not> sanctifiedBy creator gospel"
proof -
 note ranks = the_gospel_derives_its_holiness_from_the_creator_in_the_comparison_of_oaths[where god=creator and gospel=gospel and creature=creature and sanctifiedBy=sanctifiedBy and solemnity=solemnity, OF scripture dependent priority]
 show ?thesis using ranks doubleFault by (metis less_asym)
qed

lemma the_conditional_pledge_of_health_in_an_execratory_oath_does_not_assert_that_the_penalty_has_already_occurred:
  fixes witnessOath truthfulOath :: "'formula"
    and god health :: "'reality"
    and witness pledged :: "'formula \<Rightarrow> 'reality \<Rightarrow> bool"
    and toGod falsehood penalty :: "'formula \<Rightarrow> bool"
  assumes invokes: "witness witnessOath god"
    and security: "pledged truthfulOath health"
    and address: "toGod truthfulOath"
    and created: "\<not> witness truthfulOath health"
    and trueOath: "\<not> falsehood truthfulOath"
    and condition: "\<forall>f. penalty f \<longrightarrow> falsehood f"
  shows "(\<exists>f x. pledged f x \<and> toGod f \<and> \<not> witness f x) \<and> (pledged truthfulOath health \<and> \<not> penalty truthfulOath) \<and> \<not> (\<forall>f x. pledged f x \<longrightarrow> penalty f)"
proof -
 note roles = creation_can_be_pledged_to_god_in_an_oath_without_becoming_its_divine_witness[where byGod=witnessOath and byChild=truthfulOath and god=god and child=health and witness=witness and pledged=pledged and toGod=toGod, OF invokes security address created]
 show ?thesis using roles security trueOath condition by blast
qed

lemma condemning_the_known_trap_and_withholding_a_verdict_on_the_uncertain_request_leaves_the_scholastic_acquittal_as_a_further_claim:
  fixes honestInquiry trap :: "'demand"
    and requests knowsFalse :: "'demand \<Rightarrow> bool"
  assumes sameKind: "requests honestInquiry \<and> requests trap"
    and ignorance: "\<not> knowsFalse honestInquiry"
    and foreknowledge: "knowsFalse trap"
  shows "\<exists>narrow::'demand \<Rightarrow> bool. \<exists>broader::'demand \<Rightarrow> bool. (\<forall>x. requests x \<longrightarrow> knowsFalse x \<longrightarrow> narrow x \<and> broader x) \<and> (\<not> narrow honestInquiry \<and> broader honestInquiry) \<and> ((\<exists>x. requests x \<and> narrow x) \<and> (\<exists>x. requests x \<and> \<not> narrow x))"
proof -
 let ?narrow = "\<lambda>x. requests x \<and> knowsFalse x"
 let ?broader = "\<lambda>x. ?narrow x \<or> x = honestInquiry"
 have clear: "\<not> ?narrow honestInquiry" using ignorance by simp
 have incites: "\<forall>x. requests x \<longrightarrow> knowsFalse x \<longrightarrow> ?narrow x" by simp
 note comparison = knowledge_of_impending_perjury_changes_the_assessment_of_exacting_an_oath[where honestInquiry=honestInquiry and trap=trap and requests=requests and knowsFalse=knowsFalse and culpable="?narrow", OF sameKind clear foreknowledge incites]
 show ?thesis
  apply (rule exI[of _ ?narrow])
  apply (rule exI[of _ ?broader])
  using comparison clear by blast
qed

lemma the_two_persons_complicit_in_the_false_oath_can_be_distinguished_from_the_property_loss_that_occasioned_the_demand:
  fixes claimant debtor :: "'person"
    and demandsFalse swearsFalse hasJustClaim liable :: "'person \<Rightarrow> bool"
  assumes persons: "claimant \<noteq> debtor"
    and demand: "demandsFalse claimant"
    and perjury: "swearsFalse debtor"
    and property: "hasJustClaim claimant"
    and provocation: "\<forall>p. demandsFalse p \<longrightarrow> liable p"
    and falseOath: "\<forall>p. swearsFalse p \<longrightarrow> liable p"
  shows "(claimant \<noteq> debtor \<and> liable claimant \<and> liable debtor) \<and> \<not> (\<forall>p. hasJustClaim p \<longrightarrow> \<not> liable p)"
  using assms by metis

lemma the_peacemaking_exception_concerns_the_fast_and_does_not_remove_the_fault_of_knowingly_procuring_a_false_oath:
  fixes settlement :: "'occasion"
    and peace fasting demandsKnownFalse meetsFastRule morallyLicit :: "'occasion \<Rightarrow> bool"
  assumes aim: "peace settlement"
    and ate: "\<not> fasting settlement"
    and trap: "demandsKnownFalse settlement"
    and fastRule: "\<forall>x. meetsFastRule x \<longleftrightarrow> (peace x \<or> fasting x)"
    and truthRule: "\<forall>x. demandsKnownFalse x \<longrightarrow> \<not> morallyLicit x"
  shows "(meetsFastRule settlement \<and> \<not> fasting settlement \<and> \<not> morallyLicit settlement) \<and> \<not> (\<forall>x. meetsFastRule x \<longrightarrow> morallyLicit x)"
  using assms by metis

lemma the_law_against_coveting_is_a_moral_instance_of_the_killing_letter_even_without_a_ceremonial_command:
  fixes hearer :: "'person"
    and coveting :: "'command"
    and bound fulfills violates :: "'person \<Rightarrow> 'command \<Rightarrow> bool"
    and grace :: "'person \<Rightarrow> bool"
    and good moral ceremonial :: "'command \<Rightarrow> bool"
  assumes precept: "good coveting"
    and obligation: "bound hearer coveting"
    and unaided: "\<not> grace hearer"
    and required: "\<forall>p. fulfills p coveting \<longrightarrow> grace p"
    and failure: "\<forall>p. bound p coveting \<longrightarrow> \<not> fulfills p coveting \<longrightarrow> violates p coveting"
    and matter: "moral coveting"
    and distinction: "\<forall>c. moral c \<longrightarrow> \<not> ceremonial c"
  shows "(good coveting \<and> moral coveting \<and> violates hearer coveting) \<and> \<not> (\<forall>c. good c \<longrightarrow> violates hearer c \<longrightarrow> ceremonial c) \<and> \<not> (\<forall>c. violates hearer c \<longrightarrow> \<not> good c)"
proof -
 note effect = a_good_command_can_add_transgression_when_its_observance_requires_grace[where hearer=hearer and bound="\<lambda>p. bound p coveting" and grace=grace and fulfills="\<lambda>p. fulfills p coveting" and transgresses="\<lambda>p. violates p coveting" and goodLaw="good coveting", OF precept obligation unaided required failure]
 have outside: "\<not> ceremonial coveting" using matter distinction by blast
 show ?thesis using effect matter outside by blast
qed

lemma the_same_moral_command_can_bind_under_both_covenants_without_identity_of_their_promises_or_sacramental_effects:
  fixes old new :: "'covenant"
    and prohibition :: "'rule"
    and giver :: "'donor"
    and moral :: "'rule \<Rightarrow> bool"
    and binding :: "'covenant \<Rightarrow> 'rule \<Rightarrow> bool"
    and promise :: "'covenant \<Rightarrow> 'gift"
    and rite :: "'covenant \<Rightarrow> 'rite"
    and confers :: "'rite \<Rightarrow> bool"
    and source :: "'covenant \<Rightarrow> 'donor"
  assumes command: "moral prohibition"
    and continuity: "\<forall>r. moral r \<longrightarrow> binding old r \<and> binding new r"
    and promiseDiff: "promise old \<noteq> promise new"
    and oldSign: "\<not> confers (rite old)"
    and newGift: "confers (rite new)"
    and oldGiver: "source old = giver"
    and newGiver: "source new = giver"
  shows "(binding old prohibition \<and> binding new prohibition) \<and> (promise old \<noteq> promise new \<and> rite old \<noteq> rite new) \<and> source old = source new \<and> \<not> (\<forall>x y. source x = source y \<longrightarrow> rite x = rite y)"
  using assms by metis

lemma the_ten_strings_bind_both_spouses_while_the_love_with_which_they_are_played_distinguishes_two_ways_of_performing_the_same_deed:
  fixes husband wife :: "'person"
    and fearful loving :: "'act"
    and firstTable secondTable godLove neighborLove :: "'command \<Rightarrow> bool"
    and bound :: "'person \<Rightarrow> 'command \<Rightarrow> bool"
    and outward fromLove plays :: "'act \<Rightarrow> bool"
  assumes table: "\<forall>c. firstTable c \<or> secondTable c"
    and first: "\<forall>c. firstTable c \<longrightarrow> godLove c"
    and second: "\<forall>c. secondTable c \<longrightarrow> neighborLove c"
    and applies: "\<forall>c. (godLove c \<or> neighborLove c) \<longrightarrow> bound husband c \<and> bound wife c"
    and acts: "outward fearful \<and> outward loving"
    and fear: "\<not> fromLove fearful"
    and love: "fromLove loving"
    and performance: "\<forall>x. plays x \<longleftrightarrow> outward x \<and> fromLove x"
  shows "(\<forall>c. bound husband c \<and> bound wife c) \<and> (outward fearful \<and> \<not> plays fearful \<and> plays loving) \<and> \<not> (\<forall>x. outward x \<longrightarrow> plays x)"
proof -
 note ends = two_tables_refer_each_command_to_one_of_the_loves[where firstTable=firstTable and secondTable=secondTable and servedByGodLove=godLove and servedByNeighborLove=neighborLove, OF table first second]
 have both: "\<forall>c. bound husband c \<and> bound wife c" using ends applies by blast
 have no: "\<not> plays fearful" using performance fear by blast
 have yes: "plays loving" using performance acts love by blast
 show ?thesis using both no yes acts by blast
qed

end
