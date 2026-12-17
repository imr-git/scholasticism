theory Lombard_Signs_And_Permission_Arguments
  imports Lombard_Active_Power_Arguments
begin

lemma a_work_can_be_willed_without_being_identical_to_the_will_that_wills_it:
  fixes god work :: "'thing"
    and willed created :: "'thing \<Rightarrow> bool"
  assumes intended: "willed work"
    and temporal: "created work"
    and uncreated: "\<not> created god"
  shows "willed work \<and> work \<noteq> god"
  using assms by metis

lemma a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle:
  fixes will :: "'being"
    and causes greater :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes priority: "\<forall>a b. causes a b \<longrightarrow> greater a b"
    and supreme: "\<forall>a. \<not> greater a will"
  shows "\<not> (\<exists>a. causes a will)"
  using assms by metis

lemma a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct:
  fixes sign goodPleasure :: "'reality"
    and eternal :: "'reality \<Rightarrow> bool"
    and signifies :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes reference: "signifies sign goodPleasure"
    and temporal: "\<not> eternal sign"
    and lasting: "eternal goodPleasure"
  shows "signifies sign goodPleasure \<and> sign \<noteq> goodPleasure"
  using assms by metis

lemma every_salvation_requires_the_divine_will_without_every_person_being_saved:
  fixes unsaved :: "'person"
    and saved willed :: "'person \<Rightarrow> bool"
  assumes dependence: "\<forall>p. saved p \<longrightarrow> willed p"
    and efficacy: "\<forall>p. willed p \<longrightarrow> saved p"
    and loss: "\<not> saved unsaved"
  shows "(\<forall>p. saved p \<longrightarrow> willed p) \<and> \<not> (\<forall>p. willed p)"
  using assms by metis

lemma a_will_to_permit_an_event_need_not_be_a_will_to_cause_it:
  fixes evil :: "'action"
    and occurs positiveWill prevents authors permits :: "'action \<Rightarrow> bool"
  assumes actual: "occurs evil"
    and notAuthor: "\<not> authors evil"
    and creation: "\<forall>a. positiveWill a \<longrightarrow> authors a"
    and prevention: "\<forall>a. prevents a \<longrightarrow> \<not> occurs a"
    and permission: "permits evil"
  shows "permits evil \<and> \<not> positiveWill evil \<and> \<not> prevents evil"
proof (rule conjI)
  show "permits evil" by (rule permission)
  show "\<not> positiveWill evil \<and> \<not> prevents evil"
    by (rule permission_excludes_authorship_and_effective_prevention[where evil=evil and occurs=occurs and wills=positiveWill and prevents=prevents and authors=authors, OF actual notAuthor creation prevention])
qed

lemma a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself:
  fixes fault :: "'act"
    and fruit :: "'benefit"
    and occasions :: "'act \<Rightarrow> 'benefit \<Rightarrow> bool"
    and goodFruit :: "'benefit \<Rightarrow> bool"
    and goodInItself :: "'act \<Rightarrow> bool"
  assumes occasion: "occasions fault fruit"
    and profit: "goodFruit fruit"
    and evil: "\<not> goodInItself fault"
  shows "(\<exists>benefit. occasions fault benefit \<and> goodFruit benefit) \<and> \<not> goodInItself fault"
  using assms by metis

lemma truth_about_a_fault_and_authorship_of_the_fault_have_distinct_objects:
  fixes report :: "'statement"
    and fault :: "'act"
    and describes :: "'statement \<Rightarrow> 'act \<Rightarrow> bool"
    and trueReport divineTruth :: "'statement \<Rightarrow> bool"
    and authored :: "'act \<Rightarrow> bool"
  assumes reference: "describes report fault"
    and truth: "trueReport report"
    and illumination: "\<forall>s. trueReport s \<longrightarrow> divineTruth s"
    and privation: "\<not> authored fault"
  shows "divineTruth report \<and> \<not> (\<forall>s a. divineTruth s \<longrightarrow> describes s a \<longrightarrow> authored a)"
  using assms by metis

lemma a_gift_can_benefit_the_needy_recipient_without_making_the_givers_intention_good:
  fixes alms :: "'act"
    and helpsRecipient rightIntention goodForAgent :: "'act \<Rightarrow> bool"
  assumes relief: "helpsRecipient alms"
    and defect: "\<not> rightIntention alms"
    and criterion: "\<forall>act. goodForAgent act \<longrightarrow> rightIntention act"
  shows "\<exists>act. helpsRecipient act \<and> \<not> goodForAgent act"
  using assms by metis

lemma a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator:
  fixes creature fault :: "'aspect"
    and madeByGod positive lacksDueGood :: "'aspect \<Rightarrow> bool"
  assumes creation: "madeByGod creature"
    and produces: "\<forall>x. madeByGod x \<longrightarrow> positive x"
    and defection: "lacksDueGood fault"
    and privation: "\<forall>x. lacksDueGood x \<longrightarrow> \<not> positive x"
  shows "creature \<noteq> fault \<and> \<not> madeByGod fault"
  using assms by metis

lemma jerusalems_opposition_need_not_frustrate_the_gathering_that_god_effectively_wills:
  fixes child :: "'child"
    and divinelyWilled welcomedByCity gathered :: "'child \<Rightarrow> bool"
  assumes purpose: "divinelyWilled child"
    and doesNotWant: "\<not> welcomedByCity child"
    and efficacy: "\<forall>c. divinelyWilled c \<longrightarrow> gathered c"
  shows "(\<exists>c. gathered c \<and> \<not> welcomedByCity c) \<and> \<not> (\<forall>c. \<not> welcomedByCity c \<longrightarrow> \<not> gathered c)"
  using assms by metis

lemma the_prohibition_of_theft_cannot_be_transferred_to_the_truthful_assertion_that_it_occurs:
  fixes theft :: "'act"
    and report :: "'assertion"
    and reports :: "'assertion \<Rightarrow> 'act \<Rightarrow> bool"
    and forbiddenAct :: "'act \<Rightarrow> bool"
    and trueAssertion forbiddenAssertion :: "'assertion \<Rightarrow> bool"
  assumes reference: "reports report theft"
    and prohibition: "forbiddenAct theft"
    and fact: "trueAssertion report"
    and truthful: "\<forall>s. trueAssertion s \<longrightarrow> \<not> forbiddenAssertion s"
  shows "\<not> (\<forall>a s. forbiddenAct a \<longrightarrow> reports s a \<longrightarrow> forbiddenAssertion s) \<and> (trueAssertion report \<and> forbiddenAct theft)"
  using assms by metis

lemma the_first_schools_inference_to_willing_an_actual_evil_requires_an_exhaustive_disjunction_of_volitions:
  fixes fault :: "'event"
    and occurs willsOccurrence willsAbsence :: "'event \<Rightarrow> bool"
  assumes actual: "occurs fault"
    and efficacy: "\<forall>x. willsAbsence x \<longrightarrow> \<not> occurs x"
  shows "\<not> willsAbsence fault \<and> ((willsOccurrence fault \<or> willsAbsence fault) \<longleftrightarrow> willsOccurrence fault)"
  using assms by metis

lemma the_counterposition_rejects_exhaustivity_without_leaving_either_of_the_positive_volitions_frustrated:
  fixes fault :: "'event"
    and occurs willsOccurrence willsAbsence authors permits :: "'event \<Rightarrow> bool"
  assumes actual: "occurs fault"
    and noAuthor: "\<not> authors fault"
    and production: "\<forall>e. willsOccurrence e \<longrightarrow> authors e"
    and prevention: "\<forall>e. willsAbsence e \<longrightarrow> \<not> occurs e"
    and leave: "permits fault"
  shows "(permits fault \<and> occurs fault) \<and> \<not> (willsOccurrence fault \<or> willsAbsence fault)"
proof -
  have middle: "permits fault \<and> \<not> willsOccurrence fault \<and> \<not> willsAbsence fault"
    by (rule a_will_to_permit_an_event_need_not_be_a_will_to_cause_it[where evil=fault and occurs=occurs and positiveWill=willsOccurrence and prevents=willsAbsence and authors=authors and permits=permits, OF actual noAuthor production prevention leave])
  show ?thesis using middle actual by blast
qed

lemma the_argument_from_the_wise_person_excludes_divine_authorship_of_a_persons_moral_deterioration:
  fixes wise god :: "'agent"
    and fall :: "'event"
    and causes willsAsAuthor :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
  assumes humanWisdom: "\<not> causes wise fall"
    and comparison: "causes god fall \<longrightarrow> causes wise fall"
    and authorship: "\<forall>a e. willsAsAuthor a e \<longleftrightarrow> causes a e"
  shows "\<not> causes god fall \<and> \<not> willsAsAuthor god fall"
  using assms by metis

lemma a_true_proximate_cause_of_an_event_does_not_exclude_its_higher_cause_while_a_false_conjecture_explains_neither:
  fixes will proximate conjecture eclipse :: "'being"
    and causes prior :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes supreme: "\<forall>x. \<not> prior x will"
    and ordering: "\<forall>x y. causes x y \<longrightarrow> prior x y"
    and governance: "causes will eclipse"
    and localCause: "causes proximate eclipse"
    and mistake: "\<not> causes conjecture eclipse"
    and different: "proximate \<noteq> will"
  shows "(causes will eclipse \<and> causes proximate eclipse \<and> proximate \<noteq> will) \<and> proximate \<noteq> conjecture \<and> \<not> causes proximate will"
proof -
 have first: "\<not> (\<exists>x. causes x will)"
   by (rule a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle[where will=will and causes=causes and greater=prior, OF ordering supreme])
 show ?thesis using first governance localCause mistake different by metis
qed

lemma a_rare_eclipse_can_arouse_wonder_and_yet_belong_to_the_same_natural_order_as_familiar_changes:
  fixes eclipse ordinary :: "'event"
    and ordered frequent astonishes investigated :: "'event \<Rightarrow> bool"
  assumes rare: "\<not> frequent eclipse"
    and familiar: "frequent ordinary"
    and natural: "ordered ordinary \<and> ordered eclipse"
    and surprise: "astonishes eclipse"
    and study: "investigated eclipse"
  shows "(ordered eclipse \<and> astonishes eclipse \<and> investigated eclipse) \<and> eclipse \<noteq> ordinary \<and> \<not> (\<forall>x. astonishes x \<longrightarrow> \<not> ordered x) \<and> \<not> (\<forall>x. ordered x \<longrightarrow> frequent x)"
  using assms by metis

lemma two_distinct_temporal_signs_can_bear_the_plural_name_of_wills_while_both_signify_one_good_pleasure:
  fixes precept counsel will :: "'reality"
    and eternal :: "'reality \<Rightarrow> bool"
    and signifies :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes commandSign: "signifies precept will"
    and counselSign: "signifies counsel will"
    and commandTemporal: "\<not> eternal precept"
    and counselTemporal: "\<not> eternal counsel"
    and abiding: "eternal will"
    and different: "precept \<noteq> counsel"
  shows "(precept \<noteq> will \<and> counsel \<noteq> will) \<and> (\<exists>x y. x \<noteq> y \<and> signifies x will \<and> signifies y will) \<and> \<not> (\<forall>x y. signifies x will \<longrightarrow> signifies y will \<longrightarrow> x = y)"
proof -
 have first: "signifies precept will \<and> precept \<noteq> will"
   by (rule a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct[where sign=precept and goodPleasure=will and eternal=eternal and signifies=signifies, OF commandSign commandTemporal abiding])
 have other: "signifies counsel will \<and> counsel \<noteq> will"
   by (rule a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct[where sign=counsel and goodPleasure=will and eternal=eternal and signifies=signifies, OF counselSign counselTemporal abiding])
 show ?thesis using first other different by blast
qed

lemma an_external_sign_of_wrath_can_be_truthfully_named_without_postulating_a_divine_passion:
  fixes effect :: "'event"
    and externalSign namedWrath intrinsicPassion :: "'event \<Rightarrow> bool"
  assumes manifestation: "externalSign effect"
    and figure: "\<forall>x. externalSign x \<longrightarrow> namedWrath x"
    and divineImpassibility: "\<forall>x. externalSign x \<longrightarrow> \<not> intrinsicPassion x"
  shows "(namedWrath effect \<and> \<not> intrinsicPassion effect) \<and> \<not> (\<forall>x. namedWrath x \<longrightarrow> intrinsicPassion x)"
  using assms by blast

lemma the_servant_can_disobey_the_vineyard_command_and_still_fall_under_the_masters_unchanged_provision_for_disobedience:
  fixes worker :: "'servant"
    and commanded complies subjectToProvision :: "'servant \<Rightarrow> bool"
  assumes precept: "commanded worker"
    and refusal: "\<not> complies worker"
    and secondClause: "\<forall>p. commanded p \<longrightarrow> \<not> complies p \<longrightarrow> subjectToProvision p"
  shows "(commanded worker \<and> \<not> complies worker \<and> subjectToProvision worker) \<and> \<not> (\<forall>p. commanded p \<and> \<not> complies p \<longrightarrow> \<not> subjectToProvision p)"
  using assms by blast

lemma the_command_at_moriah_and_the_prohibition_after_the_healing_each_have_a_pedagogical_end_distinct_from_the_surface_outcome:
  fixes sacrifice proclamation :: "'act"
    and commanded decreed occurs prohibited divinelyPrevented :: "'act \<Rightarrow> bool"
  assumes testing: "commanded sacrifice"
    and spared: "\<not> occurs sacrifice"
    and efficacy: "\<forall>x. decreed x \<longrightarrow> occurs x"
    and warning: "prohibited proclamation"
    and published: "occurs proclamation"
    and prevention: "\<forall>x. divinelyPrevented x \<longrightarrow> \<not> occurs x"
  shows "(\<exists>x. commanded x \<and> \<not> decreed x) \<and> (prohibited proclamation \<and> \<not> divinelyPrevented proclamation) \<and> \<not> (\<forall>x. prohibited x \<longrightarrow> divinelyPrevented x)"
proof -
 have test: "(\<exists>x. commanded x \<and> \<not> decreed x) \<and> \<not> (\<forall>x. commanded x \<longrightarrow> decreed x)"
   by (rule command_to_abraham_is_not_a_decree_of_completion[where immolation=sacrifice and commands=commanded and decrees=decreed and occurs=occurs, OF testing spared efficacy])
 show ?thesis using test warning published prevention by blast
qed

lemma eliminating_divine_authorship_leaves_the_agent_other_creatures_and_the_no_cause_reading_distinguishable:
  fixes fall :: "'event"
    and inSelf inAnotherHuman inGod inOther inNothing hasCause good :: "'event \<Rightarrow> bool"
  assumes division: "inSelf fall \<or> (inGod fall \<or> inAnotherHuman fall \<or> inOther fall) \<or> inNothing fall"
    and onlyGood: "\<forall>e. inGod e \<longrightarrow> good e"
    and deterioration: "\<not> good fall"
    and literalNothing: "\<forall>e. inNothing e \<longrightarrow> \<not> hasCause e"
  shows "\<not> inGod fall \<and> (inSelf fall \<or> inAnotherHuman fall \<or> inOther fall \<or> \<not> hasCause fall)"
  using assms by blast

lemma the_inference_from_divine_nonauthorship_to_the_absence_of_goodness_uses_the_divine_origin_of_every_good:
  fixes fall deed :: "'event"
    and good divinelyProduced willedAsGood :: "'event \<Rightarrow> bool"
  assumes notProduced: "\<not> divinelyProduced fall"
    and everyGood: "\<forall>x. good x \<longrightarrow> divinelyProduced x"
    and deterioration: "good deed \<longrightarrow> good fall"
    and willing: "\<forall>x. willedAsGood x \<longrightarrow> good x"
  shows "(\<not> good fall \<and> \<not> good deed) \<and> \<not> willedAsGood deed"
  using assms by blast

lemma a_persuader_who_cannot_force_the_unwilling_leaves_consent_as_a_condition_of_the_fall:
  fixes subject outsider :: "'agent"
    and induced :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and forced persuaded :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and consents :: "'agent \<Rightarrow> bool"
  assumes external: "induced outsider subject"
    and alternatives: "\<forall>a b. induced a b \<longrightarrow> forced a b \<or> persuaded a b"
    and freedom: "\<forall>a. \<not> forced a subject"
    and persuasion: "\<forall>a b. persuaded a b \<longrightarrow> (\<not> consents b \<longrightarrow> \<not> induced a b)"
  shows "persuaded outsider subject \<and> consents subject \<and> \<not> (\<exists>a. induced a subject \<and> \<not> consents subject)"
  using assms by blast

lemma the_fallible_soul_cannot_be_the_truth_from_which_it_receives_its_being:
  fixes soul truth god :: "'being"
    and trulySoul liableToError :: "'being \<Rightarrow> bool"
    and ground :: "'being \<Rightarrow> 'being"
  assumes existsAsSoul: "trulySoul soul"
    and fromTruth: "\<forall>x. trulySoul x \<longrightarrow> ground x = truth"
    and fallible: "liableToError soul"
    and infallible: "\<not> liableToError truth"
    and identification: "truth = god"
  shows "(ground soul = god \<and> soul \<noteq> truth) \<and> ground soul \<noteq> soul"
  using assms by metis

lemma calling_christ_lord_and_giving_an_idol_a_divine_name_share_a_form_of_address_but_differ_in_truth:
  fixes confession acclaim :: "'utterance"
    and assignsDivineTitle corresponds trueSaying fromSpirit :: "'utterance \<Rightarrow> bool"
  assumes address: "assignsDivineTitle confession \<and> assignsDivineTitle acclaim"
    and objects: "corresponds confession \<and> \<not> corresponds acclaim"
    and veracity: "\<forall>u. assignsDivineTitle u \<longrightarrow> (trueSaying u \<longleftrightarrow> corresponds u)"
    and maxim: "\<forall>u. trueSaying u \<longrightarrow> fromSpirit u"
  shows "(fromSpirit confession \<and> \<not> trueSaying acclaim) \<and> confession \<noteq> acclaim \<and> \<not> (\<forall>u. assignsDivineTitle u \<longrightarrow> trueSaying u)"
  using assms by metis

lemma the_report_of_a_moral_defect_can_derive_its_truth_from_god_while_its_object_is_excluded_from_creative_authorship:
  fixes creature defect :: "'aspect"
    and report :: "'assertion"
    and madeByGod positive lacksGood :: "'aspect \<Rightarrow> bool"
    and describes :: "'assertion \<Rightarrow> 'aspect \<Rightarrow> bool"
    and trueSaying truthFromGod :: "'assertion \<Rightarrow> bool"
  assumes creation: "madeByGod creature"
    and being: "\<forall>x. madeByGod x \<longrightarrow> positive x"
    and lack: "lacksGood defect"
    and privation: "\<forall>x. lacksGood x \<longrightarrow> \<not> positive x"
    and reference: "describes report defect"
    and accuracy: "trueSaying report"
    and illumination: "\<forall>s. trueSaying s \<longrightarrow> truthFromGod s"
  shows "(truthFromGod report \<and> \<not> madeByGod defect) \<and> \<not> (\<forall>s x. truthFromGod s \<longrightarrow> describes s x \<longrightarrow> madeByGod x)"
proof -
 have causal: "creature \<noteq> defect \<and> \<not> madeByGod defect"
  by (rule a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator[where creature=creature and fault=defect and madeByGod=madeByGod and positive=positive and lacksDueGood=lacksGood, OF creation being lack privation])
 have semantic: "truthFromGod report \<and> \<not> (\<forall>s x. truthFromGod s \<longrightarrow> describes s x \<longrightarrow> madeByGod x)"
  by (rule truth_about_a_fault_and_authorship_of_the_fault_have_distinct_objects[where report=report and fault=defect and describes=describes and trueReport=trueSaying and divineTruth=truthFromGod and authored=madeByGod, OF reference accuracy illumination]; use causal in blast)
 show ?thesis using causal semantic by blast
qed

lemma an_actual_defect_of_will_excludes_both_effective_volitions_without_excluding_permission:
  fixes creature defect :: "'aspect"
    and occurs willsOccurrence willsAbsence authors permits positive lacksDueGood :: "'aspect \<Rightarrow> bool"
  assumes actual: "occurs defect"
    and created: "authors creature"
    and positiveEffect: "\<forall>x. authors x \<longrightarrow> positive x"
    and lack: "lacksDueGood defect"
    and privation: "\<forall>x. lacksDueGood x \<longrightarrow> \<not> positive x"
    and production: "\<forall>x. willsOccurrence x \<longrightarrow> authors x"
    and prevention: "\<forall>x. willsAbsence x \<longrightarrow> \<not> occurs x"
    and leave: "permits defect"
  shows "(permits defect \<and> occurs defect) \<and> \<not> (willsOccurrence defect \<or> willsAbsence defect)"
proof -
 have excluded: "creature \<noteq> defect \<and> \<not> authors defect"
  by (rule a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator[where creature=creature and fault=defect and madeByGod=authors and positive=positive and lacksDueGood=lacksDueGood, OF created positiveEffect lack privation])
 show ?thesis
  by (rule the_counterposition_rejects_exhaustivity_without_leaving_either_of_the_positive_volitions_frustrated[where fault=defect and occurs=occurs and willsOccurrence=willsOccurrence and willsAbsence=willsAbsence and authors=authors and permits=permits, OF actual _ production prevention leave]; use excluded in blast)
qed

lemma the_essential_act_of_willing_remains_the_same_while_the_created_object_can_cease_to_be_present:
  fixes god effect :: "'thing"
    and first later :: "'time"
    and act :: "'time \<Rightarrow> 'thing"
    and present :: "'thing \<Rightarrow> 'time \<Rightarrow> bool"
    and created willed known :: "'thing \<Rightarrow> bool"
  assumes intended: "willed effect"
    and made: "created effect"
    and uncreated: "\<not> created god"
    and stable: "\<forall>t. act t = god"
    and begun: "present effect first"
    and passed: "\<not> present effect later"
    and knowledge: "\<forall>x. known x"
  shows "(known effect \<and> willed effect \<and> effect \<noteq> god) \<and> act first = act later \<and> first \<noteq> later"
proof -
  note p = a_work_can_be_willed_without_being_identical_to_the_will_that_wills_it[where god=god and work=effect and willed=willed and created=created, OF intended made uncreated]
  show ?thesis using p stable begun passed knowledge by metis
qed

lemma augustines_universal_claim_about_causes_uses_the_further_premise_that_every_cause_in_question_is_efficient:
  fixes will endObject workObject :: "'being"
    and candidate efficient greater reasonFor :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes priority: "\<forall>x y. efficient x y \<longrightarrow> greater x y"
    and supreme: "\<forall>x. \<not> greater x will"
    and scope: "\<forall>x. candidate x will \<longrightarrow> efficient x will"
    and ordering: "reasonFor endObject workObject"
  shows "(\<not> (\<exists>x. efficient x will) \<and> \<not> (\<exists>x. candidate x will)) \<and> reasonFor endObject workObject \<and> \<not> efficient endObject will"
proof -
  note p = a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle[where will=will and causes=efficient and greater=greater, OF priority supreme]
  show ?thesis using p scope ordering by blast
qed

lemma an_interval_of_waiting_before_the_first_time_and_an_efficient_cause_before_the_highest_will_are_excluded_on_different_grounds:
  fixes beginning :: "'time"
    and will world :: "'being"
    and prior waitsBefore :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
    and causes greater :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes first: "\<forall>t. \<not> prior t beginning"
    and delay: "\<forall>t. waitsBefore t beginning \<longrightarrow> prior t beginning"
    and made: "causes will world"
    and priority: "\<forall>x y. causes x y \<longrightarrow> greater x y"
    and supreme: "\<forall>x. \<not> greater x will"
  shows "(\<not> (\<exists>t. waitsBefore t beginning)) \<and> (causes will world \<and> \<not> (\<exists>x. causes x will))"
proof -
  note p = a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle[where will=will and causes=causes and greater=greater, OF priority supreme]
  show ?thesis using p first delay made by blast
qed

lemma the_work_of_mercy_and_the_true_medical_diagnosis_explain_one_illness_at_different_stages_of_the_causal_order:
  fixes will labor dryness moisture illness :: "'being"
    and direct explains :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes workOfMercy: "direct will labor"
    and exertion: "direct labor dryness"
    and diagnosis: "direct dryness illness"
    and mistaken: "\<not> direct moisture illness"
    and oneStep: "\<forall>x y. direct x y \<longrightarrow> explains x y"
    and chain: "\<forall>x y z. explains x y \<longrightarrow> explains y z \<longrightarrow> explains x z"
  shows "(explains labor illness \<and> explains will illness) \<and> (direct dryness illness \<and> \<not> direct moisture illness) \<and> dryness \<noteq> moisture"
using assms by metis

lemma hughs_five_items_include_good_pleasure_while_lombards_five_signs_include_counsel:
  fixes pleasure counsel :: "'item"
    and isShared inHugh lombardSign eternal :: "'item \<Rightarrow> bool"
    and signifies :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes hughList: "\<forall>x. inHugh x \<longleftrightarrow> x = pleasure \<or> isShared x"
    and masterList: "\<forall>x. lombardSign x \<longleftrightarrow> x = counsel \<or> isShared x"
    and proper: "\<not> isShared pleasure"
    and additional: "\<not> isShared counsel"
    and points: "signifies counsel pleasure"
    and temporal: "\<not> eternal counsel"
    and lasting: "eternal pleasure"
  shows "(inHugh pleasure \<and> \<not> lombardSign pleasure) \<and> (lombardSign counsel \<and> \<not> inHugh counsel) \<and> (\<forall>x. isShared x \<longrightarrow> inHugh x \<and> lombardSign x)"
proof -
  note p = a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct[where sign=counsel and goodPleasure=pleasure and eternal=eternal and signifies=signifies, OF points temporal lasting]
  show ?thesis using p hughList masterList proper additional by metis
qed

lemma the_two_cases_of_repentance_and_persistence_after_disobedience_explain_the_masters_psalm_reading:
  fixes penitent persistent :: "'person"
    and broke repents receivesMercy judged covered :: "'person \<Rightarrow> bool"
  assumes breach: "broke penitent \<and> broke persistent"
    and responses: "repents penitent \<and> \<not> repents persistent"
    and mercy: "\<forall>p. broke p \<longrightarrow> repents p \<longrightarrow> receivesMercy p"
    and justResponse: "\<forall>p. broke p \<longrightarrow> \<not> repents p \<longrightarrow> judged p"
    and provision: "\<forall>p. receivesMercy p \<or> judged p \<longrightarrow> covered p"
  shows "(receivesMercy penitent \<and> judged persistent) \<and> (covered penitent \<and> covered persistent) \<and> \<not> (\<forall>p. broke p \<longrightarrow> \<not> covered p)"
using assms by blast

lemma the_two_plural_names_for_mercy_and_justice_can_refer_to_distinct_effects_of_one_essence:
  fixes pardon sentence :: "'effect"
    and mercy justice essence :: "'origin"
    and fromOrigin :: "'effect \<Rightarrow> 'origin \<Rightarrow> bool"
  assumes merciful: "fromOrigin pardon mercy"
    and just: "fromOrigin sentence justice"
    and first: "mercy = essence"
    and second: "justice = essence"
    and distinct: "pardon \<noteq> sentence"
  shows "(mercy = justice \<and> fromOrigin pardon essence \<and> fromOrigin sentence essence) \<and> \<not> (\<forall>x y. fromOrigin x essence \<longrightarrow> fromOrigin y essence \<longrightarrow> x = y)"
using assms by metis

lemma willingly_permitting_an_evil_act_under_a_just_judgment_does_not_make_the_permitted_act_a_good_deed:
  fixes permission deed :: "'act"
    and permits :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
    and willing just good bad performed :: "'act \<Rightarrow> bool"
  assumes allows: "permits permission deed"
    and choice: "willing permission"
    and justResponse: "just permission"
    and justiceGood: "\<forall>x. just x \<longrightarrow> good x"
    and fault: "bad deed"
    and incompatible: "\<forall>x. bad x \<longrightarrow> \<not> good x"
    and authorship: "\<forall>x. performed x \<longrightarrow> good x"
  shows "(willing permission \<and> good permission) \<and> (\<not> good deed \<and> \<not> performed deed) \<and> permission \<noteq> deed \<and> \<not> (\<forall>x y. willing x \<longrightarrow> permits x y \<longrightarrow> good y)"
using assms by blast

lemma public_knowledge_of_the_healing_can_benefit_others_while_the_healer_declines_to_seek_praise_for_himself:
  fixes healer recipient :: "'person"
    and reported soughtPraise benefitToHearers revealed :: "'person \<Rightarrow> bool"
  assumes speech: "reported recipient"
    and publicity: "reported recipient \<longrightarrow> revealed healer"
    and instruction: "\<not> soughtPraise healer"
    and benefit: "revealed healer \<longrightarrow> benefitToHearers healer"
  shows "(reported recipient \<and> revealed healer \<and> benefitToHearers healer) \<and> \<not> (\<forall>p. revealed p \<longrightarrow> soughtPraise p)"
using assms by blast

lemma failure_to_follow_a_counsel_is_compatible_with_the_efficacy_of_both_positive_and_negative_good_pleasure:
  fixes advice offense :: "'act"
    and counseled prohibited occurs willed excluded :: "'act \<Rightarrow> bool"
  assumes recommendation: "counseled advice"
    and omission: "\<not> occurs advice"
    and ban: "prohibited offense"
    and commission: "occurs offense"
    and positive: "\<forall>x. willed x \<longrightarrow> occurs x"
    and negative: "\<forall>x. excluded x \<longrightarrow> \<not> occurs x"
  shows "(counseled advice \<and> \<not> willed advice) \<and> (prohibited offense \<and> \<not> excluded offense) \<and> \<not> (\<forall>x. counseled x \<longrightarrow> willed x) \<and> \<not> (\<forall>x. prohibited x \<longrightarrow> excluded x)"
using assms by blast

lemma the_gloss_on_romans_distinguishes_recognizing_the_good_will_from_imputing_to_it_the_bad_action_it_foreknows:
  fixes deed :: "'event"
    and occurs good approved excluded foreknown :: "'event \<Rightarrow> bool"
  assumes actual: "occurs deed"
    and fault: "\<not> good deed"
    and goodness: "\<forall>x. approved x \<longrightarrow> good x"
    and efficacy: "\<forall>x. excluded x \<longrightarrow> \<not> occurs x"
    and sight: "\<forall>x. occurs x \<longrightarrow> foreknown x"
  shows "(foreknown deed \<and> \<not> approved deed \<and> \<not> excluded deed) \<and> \<not> (\<forall>x. foreknown x \<longrightarrow> approved x \<or> excluded x)"
using assms by blast

lemma the_prayer_for_an_enemys_conversion_and_the_prayer_for_just_judgment_have_different_conditions_of_fulfillment:
  fixes enemy :: "'person"
    and obeys converted punished judicialOrder :: "'person \<Rightarrow> bool"
  assumes refusal: "\<not> obeys enemy"
    and conversion: "\<forall>p. converted p \<longrightarrow> obeys p"
    and verdict: "\<forall>p. \<not> obeys p \<longrightarrow> punished p"
    and justOrder: "\<forall>p. punished p \<longrightarrow> judicialOrder p"
  shows "(\<not> converted enemy \<and> punished enemy \<and> judicialOrder enemy) \<and> \<not> (\<forall>p. judicialOrder p \<longrightarrow> obeys p)"
using assms by blast

lemma representation_of_each_class_among_the_saved_does_not_entail_the_salvation_of_each_person_in_those_classes:
  fixes lost :: "'person"
    and kind :: "'person \<Rightarrow> 'kind"
    and willed saved :: "'person \<Rightarrow> bool"
  assumes coverage: "\<forall>k. \<exists>p. kind p = k \<and> saved p"
    and loss: "\<not> saved lost"
    and sourceOf: "\<forall>p. saved p \<longrightarrow> willed p"
    and effective: "\<forall>p. willed p \<longrightarrow> saved p"
  shows "(\<exists>p. kind p = kind lost \<and> saved p \<and> p \<noteq> lost) \<and> (\<forall>p. saved p \<longrightarrow> willed p) \<and> \<not> (\<forall>p. willed p)"
proof -
  obtain p where member: "kind p = kind lost" and safe: "saved p" using coverage[rule_format, of "kind lost"] by blast
  note limit = every_salvation_requires_the_divine_will_without_every_person_being_saved[where unsaved=lost and saved=saved and willed=willed, OF sourceOf effective loss]
  show ?thesis using member safe loss limit by metis
qed

lemma prayer_for_a_persons_salvation_and_the_exclusive_source_of_illumination_do_not_assert_that_every_person_receives_the_effect:
  fixes dark petitioner :: "'person"
    and illuminated fromWord prayedFor willed saved :: "'person \<Rightarrow> bool"
  assumes unlit: "\<not> illuminated dark"
    and light: "\<forall>p. illuminated p \<longrightarrow> fromWord p"
    and prayer: "prayedFor petitioner"
    and effective: "\<forall>p. willed p \<longrightarrow> saved p"
  shows "(\<forall>p. illuminated p \<longrightarrow> fromWord p) \<and> \<not> (\<forall>p. illuminated p) \<and> (prayedFor petitioner \<and> (willed petitioner \<longrightarrow> saved petitioner))"
using assms by blast

lemma the_good_of_an_order_permitting_an_evil_does_not_transfer_to_the_bad_deed_considered_in_itself:
  fixes whole deed :: "'object"
    and occurs good willed :: "'object \<Rightarrow> bool"
  assumes orderGood: "good whole"
    and realized: "occurs whole"
    and faulty: "\<not> good deed"
    and approve: "\<forall>x. occurs x \<longrightarrow> good x \<longrightarrow> willed x"
    and quality: "\<forall>x. willed x \<longrightarrow> good x"
  shows "(willed whole \<and> \<not> willed deed) \<and> whole \<noteq> deed \<and> \<not> (\<forall>x y. willed x \<longrightarrow> occurs x \<longrightarrow> willed y)"
using assms by blast

lemma treating_nothing_as_the_name_of_a_second_created_substance_misreads_the_negative_clause_in_john:
  fixes nature sin :: "'aspect"
    and made positive lacksDue :: "'aspect \<Rightarrow> bool"
  assumes created: "made nature"
    and proper: "\<forall>x. made x \<longrightarrow> positive x"
    and universal: "\<forall>x. positive x \<longrightarrow> made x"
    and faulty: "lacksDue sin"
    and privation: "\<forall>x. lacksDue x \<longrightarrow> \<not> positive x"
  shows "(nature \<noteq> sin \<and> \<not> made sin) \<and> \<not> positive sin \<and> \<not> (\<exists>x. positive x \<and> \<not> made x)"
proof -
  note p = a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator[where creature=nature and fault=sin and madeByGod=made and positive=positive and lacksDueGood=lacksDue, OF created proper faulty privation]
  show ?thesis using p faulty privation universal by blast
qed

lemma the_two_hearers_of_one_sincere_preacher_separate_goodness_for_the_preacher_from_goodness_for_the_hearer:
  fixes alms sermon :: "'act"
    and believer refuser :: "'person"
    and helps rightIntention goodForAgent :: "'act \<Rightarrow> bool"
    and faith benefits :: "'person \<Rightarrow> bool"
  assumes relief: "helps alms"
    and badMotive: "\<not> rightIntention alms"
    and criterion: "\<forall>x. goodForAgent x \<longrightarrow> rightIntention x"
    and sincere: "goodForAgent sermon"
    and hearing: "faith believer \<and> \<not> faith refuser"
    and fruit: "\<forall>p. benefits p \<longleftrightarrow> faith p"
  shows "(\<exists>x. helps x \<and> \<not> goodForAgent x) \<and> (goodForAgent sermon \<and> benefits believer \<and> \<not> benefits refuser) \<and> believer \<noteq> refuser"
proof -
  note p = a_gift_can_benefit_the_needy_recipient_without_making_the_givers_intention_good[where alms=alms and helpsRecipient=helps and rightIntention=rightIntention and goodForAgent=goodForAgent, OF relief badMotive criterion]
  show ?thesis using p sincere hearing fruit by metis
qed

lemma a_sin_may_harm_its_author_while_a_later_return_to_humility_is_good_for_that_same_person:
  fixes fall :: "'act"
    and learning :: "'fruit"
    and occasions :: "'act \<Rightarrow> 'fruit \<Rightarrow> bool"
    and forAgent isGood :: "'fruit \<Rightarrow> bool"
    and goodInItself harms :: "'act \<Rightarrow> bool"
  assumes earlier: "harms fall"
    and evil: "\<not> goodInItself fall"
    and returning: "occasions fall learning"
    and humility: "forAgent learning"
    and goodFruit: "\<forall>x. forAgent x \<longrightarrow> isGood x"
  shows "(harms fall \<and> \<not> goodInItself fall) \<and> (\<exists>x. occasions fall x \<and> isGood x) \<and> \<not> (\<forall>x. (\<exists>y. occasions x y \<and> isGood y) \<longrightarrow> goodInItself x)"
proof -
  note p = a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself[where fault=fall and fruit=learning and occasions=occasions and goodFruit=isGood and goodInItself=goodInItself, OF returning goodFruit[rule_format, OF humility] evil]
  show ?thesis using p earlier by blast
qed

lemma the_three_uses_of_a_suffering_do_not_require_that_the_sufferer_still_owes_what_has_been_forgiven:
  fixes patient :: "'person"
    and forgiven guilty suffers corrects exercises reveals desires helps :: "'person \<Rightarrow> bool"
  assumes remitted: "forgiven patient"
    and noGuilt: "\<forall>p. forgiven p \<longrightarrow> \<not> guilty p"
    and trial: "suffers patient"
    and uses: "corrects patient \<or> exercises patient \<or> reveals patient"
    and first: "\<forall>p. corrects p \<longrightarrow> helps p"
    and second: "\<forall>p. exercises p \<longrightarrow> helps p"
    and third: "\<forall>p. reveals p \<longrightarrow> desires p"
    and endGood: "\<forall>p. desires p \<longrightarrow> helps p"
  shows "(suffers patient \<and> helps patient \<and> \<not> guilty patient) \<and> \<not> (\<forall>p. suffers p \<longrightarrow> guilty p)"
using assms by blast

lemma the_contrast_that_makes_a_good_more_appreciated_does_not_give_positive_moral_goodness_to_the_fault:
  fixes goodThing fault :: "'object"
    and goodInItself praisedMore :: "'object \<Rightarrow> bool"
    and inContrast :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes positive: "goodInItself goodThing"
    and defect: "\<not> goodInItself fault"
    and paired: "inContrast fault goodThing"
    and attention: "\<forall>x y. inContrast x y \<longrightarrow> goodInItself y \<longrightarrow> praisedMore y"
  shows "(praisedMore goodThing \<and> goodThing \<noteq> fault) \<and> \<not> (\<forall>x y. inContrast x y \<longrightarrow> praisedMore y \<longrightarrow> goodInItself x)"
using assms by blast

lemma receiving_a_good_from_the_betrayal_does_not_make_the_betrayer_the_author_of_the_good_as_such:
  fixes betrayal :: "'act"
    and salvation :: "'fruit"
    and occasions :: "'act \<Rightarrow> 'fruit \<Rightarrow> bool"
    and goodFruit intended procuredAsEnd :: "'fruit \<Rightarrow> bool"
    and goodInItself :: "'act \<Rightarrow> bool"
  assumes occasion: "occasions betrayal salvation"
    and benefit: "goodFruit salvation"
    and evil: "\<not> goodInItself betrayal"
    and intention: "\<not> intended salvation"
    and endTest: "\<forall>y. procuredAsEnd y \<longrightarrow> intended y"
  shows "((\<exists>y. occasions betrayal y \<and> goodFruit y) \<and> \<not> goodInItself betrayal) \<and> \<not> procuredAsEnd salvation"
proof -
  note p = a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself[where fault=betrayal and fruit=salvation and occasions=occasions and goodFruit=goodFruit and goodInItself=goodInItself, OF occasion benefit evil]
  show ?thesis using p intention endTest by blast
qed

lemma the_will_to_permit_a_deed_differs_from_both_determining_its_occurrence_and_ordering_its_prevention:
  fixes advice fault :: "'act"
    and counseled prohibited occurs willsOccurrence willsAbsence authors permitted :: "'act \<Rightarrow> bool"
  assumes recommendation: "counseled advice"
    and omission: "\<not> occurs advice"
    and ban: "prohibited fault"
    and actual: "occurs fault"
    and positive: "\<forall>x. willsOccurrence x \<longrightarrow> occurs x"
    and negative: "\<forall>x. willsAbsence x \<longrightarrow> \<not> occurs x"
    and authorship: "\<forall>x. willsOccurrence x \<longrightarrow> authors x"
    and noAuthor: "\<not> authors fault"
    and leave: "permitted fault"
  shows "(permitted fault \<and> \<not> willsOccurrence fault \<and> \<not> willsAbsence fault) \<and> \<not> (\<forall>x. prohibited x \<longrightarrow> willsAbsence x) \<and> \<not> (\<forall>x. counseled x \<longrightarrow> willsOccurrence x)"
proof -
  note p = failure_to_follow_a_counsel_is_compatible_with_the_efficacy_of_both_positive_and_negative_good_pleasure[where advice=advice and offense=fault and counseled=counseled and prohibited=prohibited and occurs=occurs and willed=willsOccurrence and excluded=willsAbsence, OF recommendation omission ban actual positive negative]
  show ?thesis using p authorship noAuthor leave by blast
qed

lemma the_first_schools_inference_from_divine_permission_uses_the_goodness_of_the_order_as_its_middle_term:
  fixes orderAsWhole badDeed :: "'subject"
    and allowed present good willed :: "'subject \<Rightarrow> bool"
  assumes permission: "allowed badDeed"
    and test: "\<not> good orderAsWhole \<longrightarrow> \<not> allowed badDeed"
    and existsNow: "present orderAsWhole"
    and willsGood: "\<forall>x. good x \<longrightarrow> present x \<longrightarrow> willed x"
    and intrinsic: "\<not> good badDeed"
  shows "(good orderAsWhole \<and> willed orderAsWhole) \<and> \<not> good badDeed \<and> orderAsWhole \<noteq> badDeed"
using assms by metis

lemma the_power_to_convert_a_bad_will_at_a_chosen_time_does_not_assert_conversion_at_every_time:
  fixes person :: "'person"
    and early late :: "'time"
    and opposed intends canConvert converted :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes before: "opposed person early \<and> \<not> converted person early"
    and later: "intends person late"
    and power: "\<forall>p t. intends p t \<longrightarrow> canConvert p t"
    and effective: "\<forall>p t. intends p t \<longrightarrow> converted p t"
  shows "(opposed person early \<and> \<not> intends person early) \<and> (canConvert person late \<and> converted person late) \<and> early \<noteq> late"
using assms by metis

lemma the_warning_of_condemnation_if_the_doer_does_not_repent_cannot_be_reversed_to_exclude_every_later_return:
  fixes stubborn returning :: "'person"
    and sinned repents harmed condemned pardoned :: "'person \<Rightarrow> bool"
  assumes acts: "sinned stubborn \<and> sinned returning"
    and difference: "\<not> repents stubborn \<and> repents returning"
    and cost: "\<forall>p. sinned p \<longrightarrow> harmed p"
    and warning: "\<forall>p. sinned p \<longrightarrow> \<not> repents p \<longrightarrow> condemned p"
    and mercy: "\<forall>p. sinned p \<longrightarrow> repents p \<longrightarrow> pardoned p"
    and release: "\<forall>p. pardoned p \<longrightarrow> \<not> condemned p"
  shows "(harmed stubborn \<and> condemned stubborn) \<and> (harmed returning \<and> \<not> condemned returning) \<and> \<not> (\<forall>p. harmed p \<longrightarrow> condemned p)"
using assms by blast

lemma the_failure_of_the_betrayer_to_profit_does_not_by_itself_establish_the_masters_further_claim_about_the_good_received_by_others:
  fixes betrayer beneficiary :: "'person"
    and receives alternative :: "'person \<Rightarrow> bool"
  assumes noProfit: "\<not> receives betrayer"
    and benefit: "receives beneficiary"
    and emptyCase: "\<forall>p. \<not> alternative p"
  shows "(\<not> receives betrayer \<and> \<not> alternative betrayer) \<and> ((\<exists>p. receives p) \<and> \<not> (\<exists>p. alternative p)) \<and> betrayer \<noteq> beneficiary"
using assms by metis

end
