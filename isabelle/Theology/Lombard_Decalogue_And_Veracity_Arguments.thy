theory Lombard_Decalogue_And_Veracity_Arguments
  imports Lombard_Wisdom_And_Connected_Virtues_Arguments
begin

lemma a_real_artifact_can_come_from_created_matter_while_its_idolatrous_use_is_disordered:
  fixes idol :: "'artifact"
    and hasForm made setForWorship disorder :: "'artifact \<Rightarrow> bool"
  assumes matter: "hasForm idol"
    and creation: "\<forall>x. hasForm x \<longrightarrow> made x"
    and setting: "setForWorship idol"
    and perversion: "\<forall>x. setForWorship x \<longrightarrow> disorder x"
  shows "(made idol \<and> disorder idol) \<and> \<not> (\<forall>x. made x \<longrightarrow> \<not> disorder x)"
  using assms by metis

lemma the_unqualified_reciprocity_rule_would_condemn_even_a_just_judgment:
  fixes sentence :: "'act"
    and wouldDislike authorized justified unjust :: "'act \<Rightarrow> bool"
  assumes unwelcome: "wouldDislike sentence"
    and judicial: "authorized sentence"
    and valid: "\<forall>a. authorized a \<longrightarrow> justified a"
    and opposed: "\<forall>a. justified a \<longrightarrow> \<not> unjust a"
  shows "justified sentence \<and> \<not> (\<forall>a. wouldDislike a \<longrightarrow> unjust a)"
  using assms by metis

lemma a_saving_effect_can_be_rewarded_without_making_the_falsehood_rewardable:
  fixes rescue lie :: "'act"
    and rewarded faulty :: "'act \<Rightarrow> bool"
    and contributes :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes mercy: "rewarded rescue"
    and means: "contributes lie rescue"
    and fault: "faulty lie"
    and quaFault: "\<forall>a. faulty a \<longrightarrow> \<not> rewarded a"
  shows "(rewarded rescue \<and> \<not> rewarded lie) \<and> \<not> (\<forall>x y. contributes x y \<longrightarrow> rewarded y \<longrightarrow> rewarded x)"
  using assms by metis

lemma a_true_statement_can_be_insincere_and_a_false_statement_can_be_sincerely_believed:
  fixes insincere mistaken :: "'utterance"
    and trueContent accords :: "'utterance \<Rightarrow> bool"
  assumes first: "trueContent insincere \<and> \<not> accords insincere"
    and second: "\<not> trueContent mistaken \<and> accords mistaken"
  shows "\<not> (\<forall>u. trueContent u \<longrightarrow> accords u) \<and> \<not> (\<forall>u. accords u \<longrightarrow> trueContent u)"
  using assms by metis

lemma ignorance_does_not_of_itself_commit_the_judgment_to_a_false_proposition:
  fixes hearer :: "'person"
    and ignorant approvesFalse errs :: "'person \<Rightarrow> bool"
  assumes lacksKnowledge: "ignorant hearer"
    and suspension: "\<not> approvesFalse hearer"
    and condition: "\<forall>p. errs p \<longrightarrow> approvesFalse p"
  shows "ignorant hearer \<and> \<not> (\<forall>p. ignorant p \<longrightarrow> errs p)"
  using assms by metis

lemma a_figurative_reference_can_be_true_where_the_literal_identification_is_false:
  fixes jacob :: "'speaker"
    and elder fulfillment :: "'referent"
    and literal intended :: "'speaker \<Rightarrow> 'referent"
    and trueOf :: "'referent \<Rightarrow> bool"
  assumes wording: "literal jacob = elder"
    and prophetic: "intended jacob = fulfillment"
    and literalFalse: "\<not> trueOf elder"
    and figurativeTrue: "trueOf fulfillment"
  shows "literal jacob \<noteq> intended jacob \<and> trueOf (intended jacob)"
  using assms by metis

lemma a_command_named_for_one_offense_can_cover_distinct_cases_of_the_interpreted_kind:
  fixes theft robbery :: "'act"
    and illicitTaking forbidden :: "'act \<Rightarrow> bool"
  assumes named: "illicitTaking theft"
    and violent: "illicitTaking robbery"
    and different: "theft \<noteq> robbery"
    and reading: "\<forall>x. illicitTaking x \<longrightarrow> forbidden x"
  shows "forbidden theft \<and> forbidden robbery \<and> (\<exists>x. forbidden x \<and> x \<noteq> theft)"
  using assms by metis

lemma appropriating_remission_to_the_spirit_does_not_confine_its_operation_to_him:
  fixes father spirit :: "'person"
    and remission :: "'work"
    and operates speciallyNamed :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
  assumes persons: "father \<noteq> spirit"
    and common: "operates father remission \<and> operates spirit remission"
    and adoption: "speciallyNamed spirit remission"
  shows "speciallyNamed spirit remission \<and> (\<exists>p. p \<noteq> spirit \<and> operates p remission) \<and> \<not> (\<forall>p. operates p remission \<longrightarrow> p = spirit)"
  using assms by metis

lemma a_fault_can_be_named_nothing_in_a_privative_sense_without_erasing_the_agent_or_the_act:
  fixes act defect :: "'aspect"
    and positive fallsShort calledNothing :: "'aspect \<Rightarrow> bool"
  assumes action: "positive act"
    and privation: "fallsShort defect"
    and deficiency: "\<forall>a. fallsShort a \<longrightarrow> \<not> positive a"
    and usage: "\<forall>a. fallsShort a \<longrightarrow> calledNothing a"
  shows "calledNothing defect \<and> act \<noteq> defect"
  using assms by metis

lemma different_degrees_of_gravity_among_lies_do_not_supply_a_permissible_kind:
  fixes grave protective :: "'kind"
    and gravity :: "'kind \<Rightarrow> nat"
    and lie excuse :: "'kind \<Rightarrow> bool"
  assumes serious: "lie grave"
    and protects: "lie protective"
    and less: "gravity protective < gravity grave"
    and moral: "\<forall>k. lie k \<longrightarrow> \<not> excuse k"
  shows "\<not> excuse protective \<and> (\<exists>x y. lie x \<and> lie y \<and> gravity x < gravity y \<and> \<not> excuse x)"
  using assms by metis

lemma origens_image_and_likeness_distinction_depends_on_a_model_while_augustines_prohibition_covers_both:
  fixes invention portrait :: "'artifact"
    and hasModel madeForWorship prohibited :: "'artifact \<Rightarrow> bool"
  assumes imagined: "\<not> hasModel invention"
    and observed: "hasModel portrait"
    and firstUse: "madeForWorship invention"
    and secondUse: "madeForWorship portrait"
    and commandment: "\<forall>a. madeForWorship a \<longrightarrow> prohibited a"
  shows "invention \<noteq> portrait \<and> prohibited invention \<and> prohibited portrait"
  using assms by metis

lemma using_words_against_ones_judgment_fails_the_end_of_assertion_even_without_an_injured_hearer:
  fixes statement :: "'utterance"
    and said judged :: "'utterance \<Rightarrow> 'content"
    and oughtInThisUse injures :: "'utterance \<Rightarrow> bool"
  assumes deception: "said statement \<noteq> judged statement"
    and purpose: "\<forall>u. oughtInThisUse u \<longrightarrow> said u = judged u"
    and noInjury: "\<not> injures statement"
  shows "\<not> oughtInThisUse statement \<and> \<not> (\<forall>u. \<not> injures u \<longrightarrow> oughtInThisUse u)"
  using assms by metis

lemma the_benefit_of_a_lie_cannot_supply_a_universal_permission_any_more_than_the_benefit_of_theft:
  fixes theft falsehood :: "'act"
    and forbiddenKind benefits permitted :: "'act \<Rightarrow> bool"
  assumes theftKind: "forbiddenKind theft"
    and helpfulTheft: "benefits theft"
    and limit: "\<forall>a. forbiddenKind a \<longrightarrow> \<not> permitted a"
    and helpfulLie: "benefits falsehood"
    and dishonesty: "forbiddenKind falsehood"
  shows "\<not> (\<forall>a. benefits a \<longrightarrow> permitted a) \<and> (benefits falsehood \<and> \<not> permitted falsehood)"
proof -
 have insufficient: "\<not> (\<forall>a. benefits a \<longrightarrow> permitted a)"
   by (rule a_proposed_good_end_does_not_permit_every_act[where exampleAct=theft and forbiddenByObject=forbiddenKind and apparentGoodEnd=benefits and permitted=permitted, OF theftKind helpfulTheft limit])
 show ?thesis using insufficient helpfulLie dishonesty limit by blast
qed

lemma three_cases_of_sacrilege_exhaust_takings_involving_a_sacred_object_or_a_sacred_place:
  fixes sacredObject sacredPlace sacrilege :: "'taking \<Rightarrow> bool"
  assumes classification: "\<forall>t. sacrilege t \<longleftrightarrow> (sacredObject t \<or> sacredPlace t)"
  shows "\<forall>t. sacrilege t \<longleftrightarrow> ((sacredObject t \<and> sacredPlace t) \<or> (\<not> sacredObject t \<and> sacredPlace t) \<or> (sacredObject t \<and> \<not> sacredPlace t))"
  using assms by blast

lemma the_surplus_of_five_measures_in_jeromes_grain_loan_falls_under_the_prohibition_of_rapine:
  fixes theft grainLoan :: "'act"
    and lent demanded :: "'act \<Rightarrow> nat"
    and money usury rapine illicitTaking forbidden :: "'act \<Rightarrow> bool"
  assumes winter: "lent grainLoan = 10"
    and harvest: "demanded grainLoan = 15"
    and grain: "\<not> money grainLoan"
    and surplus: "\<forall>a. lent a < demanded a \<longrightarrow> usury a"
    and rapacity: "\<forall>a. usury a \<longrightarrow> rapine a"
    and illicit: "\<forall>a. rapine a \<longrightarrow> illicitTaking a"
    and named: "illicitTaking theft"
    and different: "theft \<noteq> grainLoan"
    and reading: "\<forall>a. illicitTaking a \<longrightarrow> forbidden a"
  shows "demanded grainLoan = lent grainLoan + 5 \<and> usury grainLoan \<and> forbidden grainLoan \<and> \<not> (\<forall>a. usury a \<longrightarrow> money a)"
proof -
  have more: "lent grainLoan < demanded grainLoan" using winter harvest by simp
  have excess: "demanded grainLoan = lent grainLoan + 5" using winter harvest by simp
  have unjust: "usury grainLoan" using surplus more by blast
  have taking: "illicitTaking grainLoan" using illicit rapacity unjust by blast
  have covered: "forbidden theft \<and> forbidden grainLoan \<and> (\<exists>x. forbidden x \<and> x \<noteq> theft)"
    by (rule a_command_named_for_one_offense_can_cover_distinct_cases_of_the_interpreted_kind[where theft=theft and robbery=grainLoan and illicitTaking=illicitTaking and forbidden=forbidden, OF named taking different reading])
  show ?thesis using excess unjust covered grain by blast
qed

lemma the_second_reply_excludes_the_idol_from_natural_forms_by_its_relation_to_justice:
  fixes image liveForm :: "'form"
    and servesJustice harmsCreatedNature natural :: "'form \<Rightarrow> bool"
  assumes account: "\<forall>x. natural x \<longleftrightarrow> servesJustice x \<and> \<not> harmsCreatedNature x"
    and idolUse: "\<not> servesJustice image"
    and ordered: "servesJustice liveForm"
    and integrity: "\<not> harmsCreatedNature liveForm"
  shows "\<not> natural image \<and> natural liveForm \<and> (\<exists>fromGod::'form \<Rightarrow> bool. (\<forall>x. natural x \<longrightarrow> fromGod x) \<and> fromGod image) \<and> (\<exists>fromGod::'form \<Rightarrow> bool. (\<forall>x. natural x \<longrightarrow> fromGod x) \<and> \<not> fromGod image)"
proof -
 have excluded: "\<not> natural image" using account idolUse by blast
 have included: "natural liveForm" using account ordered integrity by blast
 have yes_case: "\<exists>fromGod. (\<forall>x. natural x \<longrightarrow> fromGod x) \<and> fromGod image"
   by (rule exI[where x="\<lambda>_. True"]; simp)
 have no_case: "\<exists>fromGod. (\<forall>x. natural x \<longrightarrow> fromGod x) \<and> \<not> fromGod image"
   by (rule exI[where x=natural]; use excluded in blast)
 show ?thesis using excluded included yes_case no_case by blast
qed

lemma the_allegory_of_the_second_commandment_excludes_a_created_divinity_without_replacing_the_rule_on_oaths:
  fixes son :: "'being"
    and vainOath :: "'act"
    and created subjectToVanity :: "'being \<Rightarrow> bool"
    and invokesInVain prohibited :: "'act \<Rightarrow> bool"
  assumes creatures: "\<forall>x. created x \<longrightarrow> subjectToVanity x"
    and divineEquality: "\<not> subjectToVanity son"
    and exampleOath: "invokesInVain vainOath"
    and letter: "\<forall>act. invokesInVain act \<longrightarrow> prohibited act"
  shows "\<not> created son \<and> prohibited vainOath \<and> (\<forall>x. \<not> subjectToVanity x \<longrightarrow> \<not> created x)"
  using assms by metis

lemma the_two_spiritual_sabbaths_are_related_to_the_spirit_without_excluding_father_or_son:
  fixes father son spirit :: "'person"
    and restNow visionLater :: "'work"
    and operates speciallyNamed :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
  assumes persons: "father \<noteq> spirit"
    and stages: "restNow \<noteq> visionLater"
    and shared: "\<forall>w. (w = restNow \<or> w = visionLater) \<longrightarrow> operates father w \<and> operates son w \<and> operates spirit w"
    and gift: "\<forall>w. (w = restNow \<or> w = visionLater) \<longrightarrow> speciallyNamed spirit w"
  shows "restNow \<noteq> visionLater \<and> (\<forall>w. (w = restNow \<or> w = visionLater) \<longrightarrow> speciallyNamed spirit w \<and> operates son w \<and> \<not> (\<forall>p. operates p w \<longrightarrow> p = spirit))"
proof -
 have one: "\<And>w. w = restNow \<or> w = visionLater \<Longrightarrow> speciallyNamed spirit w \<and> operates son w \<and> \<not> (\<forall>p. operates p w \<longrightarrow> p = spirit)"
 proof -
  fix w assume which: "w = restNow \<or> w = visionLater"
  have co: "operates father w \<and> operates son w \<and> operates spirit w" using shared which by blast
  have ap: "speciallyNamed spirit w \<and> (\<exists>p. p \<noteq> spirit \<and> operates p w) \<and> \<not> (\<forall>p. operates p w \<longrightarrow> p = spirit)"
   by (rule appropriating_remission_to_the_spirit_does_not_confine_its_operation_to_him[where father=father and spirit=spirit and remission=w and operates=operates and speciallyNamed=speciallyNamed]; use persons co gift which in blast)
  show "speciallyNamed spirit w \<and> operates son w \<and> \<not> (\<forall>p. operates p w \<longrightarrow> p = spirit)" using co ap by blast
 qed
 show ?thesis using one stages by blast
qed

lemma the_gospel_makes_an_inward_prohibition_explicit_while_preserving_the_spiritual_reading_of_the_law:
  fixes outward inward :: "'case"
    and lawLetter lawSpiritual gospelLetter :: "'case \<Rightarrow> bool"
  assumes written: "lawLetter outward"
    and unexpressed: "\<not> lawLetter inward"
    and innerRule: "lawSpiritual inward"
    and gospel: "\<forall>x. lawSpiritual x \<longrightarrow> gospelLetter x"
  shows "(lawLetter outward \<and> \<not> lawLetter inward) \<and> (lawSpiritual inward \<and> gospelLetter inward) \<and> \<not> (\<forall>x. gospelLetter x \<longrightarrow> lawLetter x) \<and> outward \<noteq> inward"
  using assms by metis

lemma a_recognized_joke_can_fit_the_earlier_threefold_list_while_failing_the_definition_with_deceptive_intention:
  fixes joke :: "'utterance"
    and calledLie falseSign intendsDeceit strictLie receivedAsJoke takenLiterally :: "'utterance \<Rightarrow> bool"
  assumes classified: "calledLie joke"
    and untrue: "falseSign joke"
    and openPlay: "receivedAsJoke joke \<and> \<not> intendsDeceit joke"
    and hearing: "\<forall>x. receivedAsJoke x \<longrightarrow> \<not> takenLiterally x"
    and criterion: "\<forall>x. strictLie x \<longleftrightarrow> (falseSign x \<and> intendsDeceit x)"
  shows "(calledLie joke \<and> falseSign joke \<and> \<not> takenLiterally joke) \<and> \<not> strictLie joke \<and> \<not> (\<forall>x. calledLie x \<longrightarrow> strictLie x)"
  using assms by metis

lemma withholding_disclosure_allows_protection_without_a_false_assertion:
  fixes silence :: "'response"
    and asserts givesAway falseAssertion protects :: "'response \<Rightarrow> bool"
  assumes withheld: "\<not> asserts silence"
    and withDiscretion: "\<not> givesAway silence"
    and falseRequiresSpeech: "\<forall>r. falseAssertion r \<longrightarrow> asserts r"
    and safety: "\<forall>r. \<not> givesAway r \<longrightarrow> protects r"
  shows "(protects silence \<and> \<not> falseAssertion silence) \<and> \<not> (\<forall>r. protects r \<longrightarrow> falseAssertion r) \<and> (\<exists>r. \<not> givesAway r \<and> \<not> falseAssertion r)"
  using assms by metis

lemma the_reported_false_witness_restriction_excludes_a_case_without_injury_to_the_hearer_or_with_benefit_to_that_hearer:
  fixes harms benefits withinPrecept :: "'utterance \<Rightarrow> bool"
  assumes restriction: "\<forall>u. withinPrecept u \<longrightarrow> harms u \<and> \<not> benefits u"
  shows "(\<forall>u. \<not> harms u \<longrightarrow> \<not> withinPrecept u) \<and> (\<forall>u. benefits u \<longrightarrow> \<not> withinPrecept u)"
  using assms by metis

lemma general_fault_in_lying_and_the_reported_scope_of_false_witness_do_not_coincide:
  fixes protective :: "'utterance"
    and said judged :: "'utterance \<Rightarrow> 'content"
    and proper harms benefits fallsUnderPrecept :: "'utterance \<Rightarrow> bool"
  assumes discrepancy: "said protective \<noteq> judged protective"
    and purpose: "\<forall>u. proper u \<longrightarrow> said u = judged u"
    and noInjury: "\<not> harms protective"
    and restricted: "\<forall>u. fallsUnderPrecept u \<longrightarrow> harms u \<and> \<not> benefits u"
  shows "(\<not> proper protective \<and> \<not> fallsUnderPrecept protective) \<and> \<not> (\<forall>u. \<not> proper u \<longrightarrow> fallsUnderPrecept u)"
proof -
 have fault: "\<not> proper protective \<and> \<not> (\<forall>u. \<not> harms u \<longrightarrow> proper u)"
  by (rule using_words_against_ones_judgment_fails_the_end_of_assertion_even_without_an_injured_hearer[where statement=protective and said=said and judged=judged and oughtInThisUse=proper and injures=harms, OF discrepancy purpose noInjury])
 have narrow: "(\<forall>u. \<not> harms u \<longrightarrow> \<not> fallsUnderPrecept u) \<and> (\<forall>u. benefits u \<longrightarrow> \<not> fallsUnderPrecept u)"
  by (rule the_reported_false_witness_restriction_excludes_a_case_without_injury_to_the_hearer_or_with_benefit_to_that_hearer[where harms=harms and benefits=benefits and withinPrecept=fallsUnderPrecept, OF restricted])
 show ?thesis using fault narrow noInjury by blast
qed

lemma honor_of_parents_requires_both_due_reverence_and_provision_of_necessities:
  fixes courteous provider :: "'child"
    and reverence supplies honors :: "'child \<Rightarrow> bool"
  assumes meaning: "\<forall>x. honors x \<longleftrightarrow> reverence x \<and> supplies x"
    and courtesy: "reverence courteous"
    and unprovided: "\<not> supplies courteous"
    and maintenance: "supplies provider"
    and disrespect: "\<not> reverence provider"
  shows "(\<not> honors courteous \<and> \<not> honors provider) \<and> \<not> (\<forall>x. reverence x \<longrightarrow> honors x) \<and> \<not> (\<forall>x. supplies x \<longrightarrow> honors x)"
  using assms by blast

lemma the_promise_read_of_the_land_of_the_living_can_hold_for_a_child_whose_temporal_life_is_short:
  fixes child :: "'person"
    and living present :: "'land"
    and honors :: "'person \<Rightarrow> bool"
    and hasPromise :: "'person \<Rightarrow> 'land \<Rightarrow> bool"
    and livesLongHere :: "'person \<Rightarrow> bool"
  assumes land: "living \<noteq> present"
    and obedience: "honors child"
    and promise: "\<forall>p. honors p \<longrightarrow> hasPromise p living"
    and shortLife: "\<not> livesLongHere child"
  shows "(hasPromise child living \<and> living \<noteq> present) \<and> \<not> (\<forall>p. hasPromise p living \<longrightarrow> livesLongHere p)"
  using assms by blast

lemma the_suggested_verdict_on_a_perfect_speakers_helpful_lie_leaves_the_repeated_joke_for_a_further_judgment:
  fixes helpfulAct repeatedJoke :: "'act"
    and perfect benefits jokes repeats :: "'act \<Rightarrow> bool"
  assumes first: "perfect helpfulAct \<and> benefits helpfulAct"
    and second: "perfect repeatedJoke \<and> jokes repeatedJoke \<and> repeats repeatedJoke"
    and distinctPurpose: "\<not> benefits repeatedJoke"
  shows "(\<exists>grave::'act \<Rightarrow> bool. (\<forall>x. perfect x \<longrightarrow> benefits x \<longrightarrow> grave x) \<and> (\<forall>x. \<not> perfect x \<longrightarrow> \<not> grave x) \<and> grave helpfulAct \<and> \<not> grave repeatedJoke) \<and> (\<exists>grave::'act \<Rightarrow> bool. (\<forall>x. perfect x \<longrightarrow> benefits x \<longrightarrow> grave x) \<and> (\<forall>x. \<not> perfect x \<longrightarrow> \<not> grave x) \<and> grave helpfulAct \<and> grave repeatedJoke)"
proof
 show "\<exists>grave. (\<forall>x. perfect x \<longrightarrow> benefits x \<longrightarrow> grave x) \<and> (\<forall>x. \<not> perfect x \<longrightarrow> \<not> grave x) \<and> grave helpfulAct \<and> \<not> grave repeatedJoke"
   apply (rule exI[where x="\<lambda>x. perfect x \<and> benefits x"]) using first distinctPurpose by auto
 show "\<exists>grave. (\<forall>x. perfect x \<longrightarrow> benefits x \<longrightarrow> grave x) \<and> (\<forall>x. \<not> perfect x \<longrightarrow> \<not> grave x) \<and> grave helpfulAct \<and> grave repeatedJoke"
   apply (rule exI[where x="\<lambda>x. perfect x \<and> (benefits x \<or> (jokes x \<and> repeats x))"]) using first second by auto
qed

lemma a_recognized_joke_a_benevolent_deception_and_a_malicious_deception_do_not_have_the_same_reasons_for_their_classification:
  fixes play rescue malicious :: "'utterance"
    and calledLie falseSign intendsDeceit strictLie receivedAsJoke takenLiterally illWill :: "'utterance \<Rightarrow> bool"
  assumes first: "calledLie play \<and> falseSign play"
    and openPlay: "receivedAsJoke play \<and> \<not> intendsDeceit play"
    and hearing: "\<forall>x. receivedAsJoke x \<longrightarrow> \<not> takenLiterally x"
    and criterion: "\<forall>x. strictLie x \<longleftrightarrow> (falseSign x \<and> intendsDeceit x)"
    and rescueCase: "falseSign rescue \<and> intendsDeceit rescue \<and> \<not> illWill rescue"
    and harmfulCase: "falseSign malicious \<and> intendsDeceit malicious \<and> illWill malicious"
  shows "(calledLie play \<and> \<not> strictLie play) \<and> (strictLie rescue \<and> \<not> illWill rescue) \<and> (strictLie malicious \<and> illWill malicious) \<and> \<not> (\<forall>x. strictLie x \<longrightarrow> illWill x)"
proof -
 note playful = a_recognized_joke_can_fit_the_earlier_threefold_list_while_failing_the_definition_with_deceptive_intention[where joke=play and calledLie=calledLie and falseSign=falseSign and intendsDeceit=intendsDeceit and strictLie=strictLie and receivedAsJoke=receivedAsJoke and takenLiterally=takenLiterally, OF first[THEN conjunct1] first[THEN conjunct2] openPlay hearing criterion]
 show ?thesis using playful criterion rescueCase harmfulCase by blast
qed

lemma what_money_life_and_bodily_integrity_have_in_common_as_protective_ends_does_not_fix_the_degree_of_every_protective_lie:
  fixes money life integrity :: "'act"
    and gravity :: "'act \<Rightarrow> nat"
    and helpsOther harmsOther lies innocent :: "'act \<Rightarrow> bool"
  assumes cases: "(lies money \<and> helpsOther money \<and> \<not> harmsOther money) \<and> (lies life \<and> helpsOther life \<and> \<not> harmsOther life) \<and> (lies integrity \<and> helpsOther integrity \<and> \<not> harmsOther integrity)"
    and ordered: "gravity integrity < gravity life \<and> gravity life < gravity money"
    and fault: "\<forall>x. lies x \<longrightarrow> \<not> innocent x"
  shows "(gravity integrity < gravity money \<and> \<not> innocent integrity) \<and> \<not> (\<forall>x y. helpsOther x \<longrightarrow> \<not> harmsOther x \<longrightarrow> helpsOther y \<longrightarrow> \<not> harmsOther y \<longrightarrow> gravity x = gravity y)"
proof -
 note graded = different_degrees_of_gravity_among_lies_do_not_supply_a_permissible_kind[where grave=life and protective=integrity and gravity=gravity and lie=lies and excuse=innocent]
 have "lies life" "lies integrity" "gravity integrity < gravity life" using cases ordered by blast+
 then have last: "\<not> innocent integrity" using graded fault by blast
 show ?thesis using cases ordered last by (metis less_trans less_irrefl)
qed

lemma the_traveler_misdirected_in_his_route_and_the_person_misdirected_in_his_way_of_life_supply_distinct_measures_of_harm:
  fixes travel doctrine :: "'act"
    and lies harmsInResult :: "'act \<Rightarrow> bool"
    and harm :: "'act \<Rightarrow> nat"
  assumes cases: "lies travel \<and> lies doctrine"
    and orientation: "harm travel < harm doctrine"
    and present: "harmsInResult travel \<and> harmsInResult doctrine"
  shows "(\<exists>x y. lies x \<and> lies y \<and> harmsInResult x \<and> harmsInResult y \<and> harm x < harm y) \<and> \<not> (\<forall>x y. lies x \<longrightarrow> lies y \<longrightarrow> (harmsInResult x \<longleftrightarrow> harmsInResult y) \<longrightarrow> harm x = harm y)"
  using cases orientation present by (metis less_irrefl)

lemma an_error_about_a_road_that_happens_to_spare_a_traveler_does_not_make_false_judgment_a_rule_of_good_conduct:
  fixes turn moralMistake :: "'judgment"
    and wrong protects rightConduct :: "'judgment \<Rightarrow> bool"
  assumes detour: "wrong turn \<and> protects turn"
    and wrongCourse: "wrong moralMistake \<and> \<not> protects moralMistake"
    and prudence: "\<not> rightConduct moralMistake"
  shows "(\<exists>x. wrong x \<and> protects x) \<and> \<not> (\<forall>x. wrong x \<longrightarrow> \<not> protects x) \<and> \<not> (\<forall>x. wrong x \<longrightarrow> protects x) \<and> \<not> (\<forall>x. wrong x \<longrightarrow> rightConduct x)"
  using assms by metis

lemma the_prohibition_on_setting_up_images_for_worship_does_not_forbid_every_representation_made_by_command:
  fixes invention portrait sanctuaryImage :: "'artifact"
    and hasModel madeForWorship prohibited represented commanded :: "'artifact \<Rightarrow> bool"
  assumes imagined: "\<not> hasModel invention"
    and observed: "hasModel portrait"
    and firstCult: "madeForWorship invention"
    and secondCult: "madeForWorship portrait"
    and commandment: "\<forall>x. madeForWorship x \<longrightarrow> prohibited x"
    and ark: "commanded sanctuaryImage"
    and figured: "represented sanctuaryImage"
    and consistent: "\<forall>x. commanded x \<longrightarrow> \<not> prohibited x"
  shows "(invention \<noteq> portrait \<and> prohibited invention \<and> prohibited portrait) \<and> (\<not> madeForWorship sanctuaryImage \<and> \<not> (\<forall>x. represented x \<longrightarrow> prohibited x))"
proof -
 note cases = origens_image_and_likeness_distinction_depends_on_a_model_while_augustines_prohibition_covers_both[where invention=invention and portrait=portrait and hasModel=hasModel and madeForWorship=madeForWorship and prohibited=prohibited, OF imagined observed firstCult secondCult commandment]
 show ?thesis using cases commandment ark figured consistent by blast
qed

lemma separating_the_image_clause_and_joining_the_two_desires_can_leave_unchanged_which_acts_the_commandments_exclude:
  fixes otherGod imageCult covetsSpouse covetsGoods keepsFourSix keepsThreeSeven :: "'agent \<Rightarrow> bool"
  assumes fourSix: "\<forall>p. keepsFourSix p \<longleftrightarrow> ((\<not> otherGod p \<and> \<not> imageCult p) \<and> \<not> (covetsSpouse p \<or> covetsGoods p))"
    and threeSeven: "\<forall>p. keepsThreeSeven p \<longleftrightarrow> (\<not> (otherGod p \<or> imageCult p) \<and> (\<not> covetsSpouse p \<and> \<not> covetsGoods p))"
  shows "(\<forall>p. keepsFourSix p \<longleftrightarrow> keepsThreeSeven p) \<and> (\<forall>p. imageCult p \<or> covetsGoods p \<longrightarrow> \<not> keepsFourSix p \<and> \<not> keepsThreeSeven p)"
  using assms by metis

lemma the_real_parts_of_an_imagined_idol_need_not_have_one_natural_original_with_the_combined_form:
  fixes human dog :: "'original"
    and humanBody canineHead :: "'original \<Rightarrow> bool"
  assumes body: "humanBody human"
    and head: "canineHead dog"
    and noWhole: "\<forall>x. humanBody x \<longrightarrow> \<not> canineHead x"
  shows "(\<exists>x. humanBody x) \<and> (\<exists>x. canineHead x) \<and> human \<noteq> dog \<and> \<not> (\<exists>x. humanBody x \<and> canineHead x)"
  using assms by metis

lemma the_exclusion_of_any_form_structure_or_concord_without_the_word_implies_the_positive_universal_for_each:
  fixes form structured concord measurableSubstance throughWord :: "'being \<Rightarrow> bool"
  assumes exclusion: "\<not> (\<exists>x. (form x \<or> structured x \<or> concord x \<or> measurableSubstance x) \<and> \<not> throughWord x)"
  shows "(\<forall>x. form x \<longrightarrow> throughWord x) \<and> (\<forall>x. structured x \<longrightarrow> throughWord x) \<and> (\<forall>x. concord x \<longrightarrow> throughWord x) \<and> (\<forall>x. measurableSubstance x \<longrightarrow> throughWord x)"
  using assms by metis

lemma the_gloss_on_the_creatures_made_through_the_word_excludes_the_word_from_that_class_even_where_an_artifact_is_misused:
  fixes word idol :: "'being"
    and created divine formed setForWorship disordered :: "'being \<Rightarrow> bool"
    and makes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes throughWord: "\<forall>x. created x \<longrightarrow> makes word x"
    and noSelf: "\<forall>x. \<not> makes x x"
    and division: "\<forall>x. created x \<or> divine x"
    and form: "formed idol"
    and natural: "\<forall>x. formed x \<longrightarrow> created x"
    and use: "setForWorship idol"
    and perversion: "\<forall>x. setForWorship x \<longrightarrow> disordered x"
  shows "(divine word \<and> \<not> created word) \<and> (makes word idol \<and> disordered idol) \<and> word \<noteq> idol \<and> \<not> (\<forall>x. makes word x \<longrightarrow> \<not> disordered x)"
proof -
 note wordStatus = the_word_through_whom_every_creature_is_made_is_not_one_of_his_creatures[where word=word and created=created and divine=divine and makes=makes, OF throughWord noSelf division]
 note artifact = a_real_artifact_can_come_from_created_matter_while_its_idolatrous_use_is_disordered[where idol=idol and hasForm=formed and made=created and setForWorship=setForWorship and disorder=disordered, OF form natural use perversion]
 show ?thesis using wordStatus artifact throughWord by metis
qed

lemma a_shaped_object_originating_from_created_nature_and_the_worship_assigned_to_it_cannot_be_substituted_for_one_another:
  fixes idol :: "'object"
    and physicalShape culticOrdering :: "'aspect"
    and realForm assignedForWorship fromWord :: "'object \<Rightarrow> 'aspect \<Rightarrow> bool"
  assumes shape: "realForm idol physicalShape"
    and assignment: "assignedForWorship idol culticOrdering"
    and origin: "\<forall>x a. realForm x a \<longrightarrow> fromWord x a"
    and misuse: "\<forall>x a. assignedForWorship x a \<longrightarrow> \<not> fromWord x a"
  shows "(fromWord idol physicalShape \<and> \<not> fromWord idol culticOrdering) \<and> physicalShape \<noteq> culticOrdering \<and> \<not> (\<forall>x a b. fromWord x a \<longrightarrow> fromWord x b)"
  using assms by metis

lemma pardoning_the_falsehood_and_rewarding_the_rescue_do_not_assign_the_same_status_to_the_two_acts_in_rahabs_case:
  fixes rescue lie :: "'act"
    and rewarded pardoned faulty :: "'act \<Rightarrow> bool"
    and contributes :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes deliverance: "rewarded rescue"
    and speech: "contributes lie rescue"
    and mercy: "pardoned lie"
    and forgivenFault: "\<forall>x. pardoned x \<longrightarrow> faulty x"
    and quaFault: "\<forall>x. faulty x \<longrightarrow> \<not> rewarded x"
  shows "(rewarded rescue \<and> pardoned lie \<and> faulty lie \<and> \<not> rewarded lie) \<and> rescue \<noteq> lie \<and> \<not> (\<forall>x y. contributes x y \<longrightarrow> rewarded y \<longrightarrow> rewarded x)"
proof -
  have realFault: "faulty lie" using mercy forgivenFault by blast
  note order = a_saving_effect_can_be_rewarded_without_making_the_falsehood_rewardable[where rescue=rescue and lie=lie and rewarded=rewarded and faulty=faulty and contributes=contributes, OF deliverance speech realFault quaFault]
  show ?thesis using order mercy realFault deliverance by blast
qed

lemma a_real_benefit_and_the_owners_failure_to_notice_a_loss_do_not_by_themselves_make_a_taking_just:
  fixes poor owner :: "'person"
    and taking :: "'act"
    and benefits noticesLoss hasTitle :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
    and unauthorized sinful :: "'act \<Rightarrow> bool"
  assumes receives: "benefits poor taking"
    and unnoticed: "\<not> noticesLoss owner taking"
    and right: "hasTitle owner taking"
    and noTitle: "\<not> hasTitle poor taking"
    and againstRight: "unauthorized taking"
    and theft: "\<forall>x. unauthorized x \<longrightarrow> sinful x"
  shows "(poor \<noteq> owner \<and> benefits poor taking \<and> \<not> noticesLoss owner taking \<and> sinful taking) \<and> \<not> (\<forall>a. benefits poor a \<longrightarrow> \<not> noticesLoss owner a \<longrightarrow> \<not> sinful a)"
  using assms by metis

lemma the_hope_of_anothers_repentance_does_not_extend_the_suggested_mitigation_of_a_helpful_falsehood_to_every_rescue:
  fixes helpfulLie adultery :: "'act"
    and aimsToSave pardonableInExample grave sinful leavesRepentancePossible :: "'act \<Rightarrow> bool"
  assumes first: "aimsToSave helpfulLie \<and> pardonableInExample helpfulLie"
    and proposal: "aimsToSave adultery \<and> leavesRepentancePossible adultery"
    and moralClass: "grave adultery"
    and serious: "\<forall>x. grave x \<longrightarrow> sinful x \<and> \<not> pardonableInExample x"
  shows "(aimsToSave helpfulLie \<and> pardonableInExample helpfulLie) \<and> (aimsToSave adultery \<and> leavesRepentancePossible adultery \<and> sinful adultery \<and> \<not> pardonableInExample adultery) \<and> \<not> (\<forall>x. aimsToSave x \<longrightarrow> pardonableInExample x)"
  using assms by metis

end
