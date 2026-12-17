theory Lombard_Election_And_Immutable_Knowledge_Arguments
  imports Lombard_Presence_And_Foresight_Arguments
begin

lemma a_wider_possible_range_does_not_require_learning_in_that_history:
  fixes extra :: "'object"
    and actualRange possibleRange :: "'object \<Rightarrow> bool"
    and knownThere :: "'time \<Rightarrow> 'object \<Rightarrow> bool"
  assumes additional: "possibleRange extra"
    and absent: "\<not> actualRange extra"
    and timeless: "\<forall>t x. possibleRange x \<longrightarrow> knownThere t x"
  shows "(\<exists>x. possibleRange x \<and> \<not> actualRange x) \<and> \<not> (\<exists>t. \<not> knownThere t extra)"
  using assms by metis

lemma universal_care_can_include_oxen_without_giving_them_the_rational_law:
  fixes ox :: "'being"
    and creature governed lawReceiver rational :: "'being \<Rightarrow> bool"
  assumes beast: "creature ox"
    and care: "\<forall>x. creature x \<longrightarrow> governed x"
    and irrational: "\<not> rational ox"
    and precepts: "\<forall>x. lawReceiver x \<longrightarrow> rational x"
  shows "governed ox \<and> \<not> lawReceiver ox"
  using assms by metis

lemma foreknowledge_has_a_wider_range_than_the_preparation_of_grace:
  fixes fault :: "'event"
    and future foreknown prepared good :: "'event \<Rightarrow> bool"
  assumes occurrence: "future fault"
    and evil: "\<not> good fault"
    and foresight: "\<forall>x. future x \<longrightarrow> foreknown x"
    and preparation: "\<forall>x. prepared x \<longrightarrow> good x"
    and presupposes: "\<forall>x. prepared x \<longrightarrow> foreknown x"
  shows "(\<forall>x. prepared x \<longrightarrow> foreknown x) \<and> \<not> (\<forall>x. foreknown x \<longrightarrow> prepared x)"
proof -
  have witness: "foreknown fault \<and> \<not> prepared fault"
    by (rule foreknown_evil_exceeds_the_scope_of_predestined_goods[where fault=fault and future=future and knownAsFuture=foreknown and preparedGood=prepared and good=good, OF occurrence evil foresight preparation])
  show ?thesis using witness presupposes by blast
qed

lemma the_foreknowledge_distinction_separates_alternative_loss_from_loss_while_elect:
  fixes actual :: "'order"
    and elect saved lost :: "'order \<Rightarrow> bool"
  assumes chosen: "elect actual"
    and secures: "\<forall>w. elect w \<longrightarrow> saved w"
    and alternative: "\<exists>w. \<not> saved w"
    and incompatible: "\<forall>w. saved w \<longrightarrow> \<not> lost w"
  shows "(\<exists>w. \<not> saved w \<and> \<not> elect w) \<and> \<not> lost actual"
proof -
  have divided: "saved actual \<and> (\<exists>w. \<not> saved w \<and> \<not> elect w)"
    by (rule foreknowledge_is_infallible_in_each_circumstance[where actual=actual and foreknown=elect and occurs=saved, OF secures chosen alternative])
  show ?thesis using divided incompatible by blast
qed

lemma withheld_grace_need_not_be_a_positive_impulse_to_fault:
  fixes person :: "'person"
    and withheld hardened impelled :: "'person \<Rightarrow> bool"
  assumes omission: "withheld person"
    and reading: "\<forall>p. withheld p \<longrightarrow> hardened p"
    and noCoercion: "\<not> impelled person"
  shows "hardened person \<and> \<not> (\<forall>p. hardened p \<longrightarrow> impelled p)"
  using assms by metis

lemma absence_of_prior_deeds_excludes_a_prenatal_merit_of_choice:
  fixes jacob esau :: "'person"
    and didBefore meritsBy :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
  assumes beforeJacob: "\<forall>a. \<not> didBefore jacob a"
    and beforeEsau: "\<forall>a. \<not> didBefore esau a"
    and desert: "\<forall>p a. meritsBy p a \<longrightarrow> didBefore p a"
  shows "(\<forall>a. \<not> meritsBy jacob a) \<and> (\<forall>a. \<not> meritsBy esau a)"
  using assms by metis

lemma foreseen_evil_and_uncompelled_hardening_limit_the_analogy_with_mercy:
  fixes person :: "'person"
    and withheld hardened impelled culpable :: "'person \<Rightarrow> bool"
  assumes omission: "withheld person"
    and reading: "\<forall>p. withheld p \<longrightarrow> hardened p"
    and noCoercion: "\<not> impelled person"
    and fault: "culpable person"
  shows "(hardened person \<and> culpable person) \<and> \<not> (\<forall>p. hardened p \<longrightarrow> impelled p)"
proof -
  have earlier: "hardened person \<and> \<not> (\<forall>p. hardened p \<longrightarrow> impelled p)"
    by (rule withheld_grace_need_not_be_a_positive_impulse_to_fault[where person=person and withheld=withheld and hardened=hardened and impelled=impelled, OF omission reading noCoercion])
  show ?thesis using earlier fault by blast
qed

lemma earlier_and_later_tense_descriptions_can_designate_the_same_known_event:
  fixes futureWords pastWords :: "'expression"
    and event :: "'event"
    and designates :: "'expression \<Rightarrow> 'event"
  assumes first: "designates futureWords = event"
    and later: "designates pastWords = event"
    and words: "futureWords \<noteq> pastWords"
  shows "futureWords \<noteq> pastWords \<and> designates futureWords = designates pastWords"
  using assms by metis

lemma gratuitous_justifying_grace_cannot_make_a_prior_claim_to_predestination_out_of_its_own_effect:
  fixes believes :: "'act"
    and dependsOnGrace priorMerit :: "'act \<Rightarrow> bool"
  assumes received: "dependsOnGrace believes"
    and precedes: "\<forall>a. priorMerit a \<longrightarrow> \<not> dependsOnGrace a"
  shows "\<not> priorMerit believes"
  using assms by metis

lemma the_words_perfect_expression_excludes_both_omission_and_excess_in_knowledge:
  fixes fatherKnows wordKnows :: "'truth \<Rightarrow> bool"
    and perfect :: "bool"
  assumes expression: "perfect"
    and omission: "\<forall>x. fatherKnows x \<longrightarrow> \<not> wordKnows x \<longrightarrow> \<not> perfect"
    and excess: "\<forall>x. wordKnows x \<longrightarrow> \<not> fatherKnows x \<longrightarrow> \<not> perfect"
  shows "\<forall>x. fatherKnows x \<longleftrightarrow> wordKnows x"
  using assms by metis

lemma the_human_word_born_of_knowledge_can_differ_from_the_divine_word_because_their_sources_have_different_modal_profiles:
  fixes before after :: "'time"
    and human god :: "'knower"
    and humanWord divineWord :: "'word"
    and knows :: "'knower \<Rightarrow> 'time \<Rightarrow> bool"
    and source :: "'word \<Rightarrow> 'knower"
  assumes first: "knows human before"
    and loss: "\<not> knows human after"
    and immutable: "\<forall>a b. knows god a \<longrightarrow> knows god b"
    and humanOrigin: "source humanWord = human"
    and divineOrigin: "source divineWord = god"
  shows "human \<noteq> god \<and> humanWord \<noteq> divineWord \<and> \<not> (\<forall>x a b. knows x a \<longrightarrow> knows x b)"
  using assms by metis

lemma faith_and_works_can_be_attributed_to_a_willing_recipient_and_to_the_giver_who_prepares_the_will:
  fixes faith goodWork :: "'act"
    and humanActs voluntary preparedByGrace :: "'act \<Rightarrow> bool"
  assumes believing: "humanActs faith"
    and working: "humanActs goodWork"
    and consent: "\<forall>a. humanActs a \<longrightarrow> voluntary a"
    and preparation: "\<forall>a. humanActs a \<longrightarrow> preparedByGrace a"
  shows "(voluntary faith \<and> preparedByGrace faith) \<and> (voluntary goodWork \<and> preparedByGrace goodWork) \<and> \<not> (\<forall>a. voluntary a \<longrightarrow> \<not> preparedByGrace a)"
  using assms by metis

lemma a_changing_series_of_created_events_can_be_known_without_a_change_in_the_knowledge_of_any_dated_event:
  fixes earlier later :: "'moment"
    and occurs :: "'moment \<Rightarrow> bool"
    and represented :: "'stage \<Rightarrow> 'moment \<Rightarrow> bool"
  assumes first: "occurs earlier"
    and last: "\<not> occurs later"
    and accuracy: "\<forall>s t. represented s t \<longleftrightarrow> occurs t"
  shows "(\<forall>s. represented s earlier \<and> \<not> represented s later) \<and> (\<forall>s u t. represented s t \<longleftrightarrow> represented u t)"
  using assms by metis

lemma preserving_every_crown_establishes_a_one_to_one_correspondence_of_its_holders_despite_a_substitution:
  fixes former later :: "'crown \<Rightarrow> 'person" and transferred :: "'crown"
  assumes beforeUnique: "inj former" and afterUnique: "inj later"
    and transfer: "former transferred \<noteq> later transferred"
  shows "\<exists>paired :: 'person \<Rightarrow> 'person \<Rightarrow> bool.
    (\<forall>x y. paired x y \<longleftrightarrow> (\<exists>c. former c = x \<and> later c = y)) \<and>
    (\<forall>c. \<exists>!p. paired (former c) p) \<and> (\<forall>c. \<exists>!p. paired p (later c)) \<and>
    paired (former transferred) (later transferred) \<and> former transferred \<noteq> later transferred"
proof -
  let ?pair = "\<lambda>x y. \<exists>c. former c = x \<and> later c = y"
  have forward: "\<And>c. \<exists>!p. ?pair (former c) p"
    by (rule ex1I[where a="later _"]; use beforeUnique in \<open>auto dest: injD\<close>)
  have backward: "\<And>c. \<exists>!p. ?pair p (later c)"
    by (rule ex1I[where a="former _"]; use afterUnique in \<open>auto dest: injD\<close>)
  show ?thesis by (rule exI[where x="?pair"]) (use forward backward transfer in blast)
qed

lemma a_condition_on_receiving_anothers_crown_alone_does_not_require_all_vacancies_to_be_filled:
  shows "\<exists>(before :: bool \<Rightarrow> bool) (after :: bool \<Rightarrow> bool).
    (\<forall>receiver. after receiver \<longrightarrow> \<not> before receiver \<longrightarrow>
      (\<exists>former. before former \<and> \<not> after former)) \<and>
    (\<exists>former. before former) \<and> \<not> (\<exists>receiver. after receiver)"
  by (rule exI[where x="\<lambda>p. p = True"], rule exI[where x="\<lambda>_. False"]) (simp; blast)

lemma a_fixed_eternal_decree_in_each_order_is_compatible_with_an_alternative_decree_and_an_irreversible_completed_deed:
  shows "\<exists>(elected :: bool \<Rightarrow> nat \<Rightarrow> bool) (completed :: bool \<Rightarrow> nat \<Rightarrow> bool).
      (\<forall>w t u. elected w t \<longleftrightarrow> elected w u) \<and>
      (\<forall>t. elected True t \<and> \<not> elected False t) \<and>
      (\<forall>w. \<not> completed w 0 \<and> completed w 1) \<and>
      (\<forall>w t u. t \<le> u \<longrightarrow> completed w t \<longrightarrow> completed w u)"
  by (rule exI[where x="\<lambda>w t. w = True"], rule exI[where x="\<lambda>w t. 1 \<le> t"]) auto

lemma concealment_of_a_supposed_merit_cannot_preserve_gratuity_if_that_merit_would_make_justification_a_debt:
  fixes claimed :: "'act"
    and hidden earnsFirstGrace dependsOnFirstGrace :: "'act \<Rightarrow> bool"
    and gift debt :: "bool"
  assumes concealed: "hidden claimed"
    and gratuity: "gift"
    and incompatible: "gift \<longrightarrow> \<not> debt"
    and desert: "\<forall>a. earnsFirstGrace a \<longrightarrow> debt"
    and received: "dependsOnFirstGrace claimed"
    and independent: "\<forall>a. earnsFirstGrace a \<longrightarrow> \<not> dependsOnFirstGrace a"
  shows "(hidden claimed \<and> \<not> earnsFirstGrace claimed) \<and> \<not> (\<exists>a. hidden a \<and> earnsFirstGrace a) \<and> \<not> debt"
proof -
 note dependent = gratuitous_justifying_grace_cannot_make_a_prior_claim_to_predestination_out_of_its_own_effect[where believes=claimed and dependsOnGrace=dependsOnFirstGrace and priorMerit=earnsFirstGrace, OF received independent]
 show ?thesis using dependent concealed gratuity incompatible desert by blast
qed

lemma mercy_responding_to_a_penitents_will_is_compatible_with_a_prior_call_preparing_that_very_will:
  fixes call response :: "'occasion"
    and mercy willAlreadyPresent :: "'occasion \<Rightarrow> bool"
  assumes prevenient: "mercy call \<and> \<not> willAlreadyPresent call"
    and subsequent: "mercy response \<and> willAlreadyPresent response"
  shows "(\<exists>t. mercy t \<and> \<not> willAlreadyPresent t) \<and> (\<exists>t. mercy t \<and> willAlreadyPresent t) \<and> call \<noteq> response \<and> \<not> (\<forall>t. mercy t \<longrightarrow> willAlreadyPresent t)"
  using assms by metis

lemma an_explicit_correction_of_the_following_statement_does_not_by_itself_document_a_retraction_of_every_preceding_statement:
  fixes merits peace :: "'statement"
    and comesBefore :: "'statement \<Rightarrow> 'statement \<Rightarrow> bool"
  assumes adjacent: "comesBefore merits peace"
    and irreflexive: "\<forall>t. \<not> comesBefore t t"
  shows "merits \<noteq> peace \<and> (\<exists>corrected::'statement \<Rightarrow> bool. corrected peace \<and> \<not> corrected merits) \<and> (\<exists>corrected::'statement \<Rightarrow> bool. corrected peace \<and> corrected merits)"
proof -
 have different: "merits \<noteq> peace" using adjacent irreflexive by metis
 have one: "\<exists>corrected. corrected peace \<and> \<not> corrected merits" apply (rule exI[where x="\<lambda>t. t = peace"]) using different by simp
 have both: "\<exists>corrected. corrected peace \<and> corrected merits" by (rule exI[where x="\<lambda>t. t = peace \<or> t = merits"]) simp
 show ?thesis using different one both by blast
qed

lemma not_deserving_total_rejection_and_deserving_justification_can_diverge_in_the_reconciliation_lombard_reports_and_rejects:
  fixes one another :: "'person"
    and earnsGrace deservesRejection :: "'person \<Rightarrow> bool"
  assumes free: "\<forall>p. \<not> earnsGrace p"
    and lesser: "\<not> deservesRejection one"
    and extreme: "deservesRejection another"
  shows "(\<not> deservesRejection one \<and> \<not> earnsGrace one) \<and> (deservesRejection another \<and> \<not> earnsGrace another) \<and> \<not> (\<forall>p. \<not> deservesRejection p \<longrightarrow> earnsGrace p) \<and> one \<noteq> another"
  using assms by metis

lemma the_loss_of_the_name_foreknown_begins_at_the_event_without_any_interruption_in_knowledge:
  fixes before present after :: "'time"
    and known future foreknown :: "'time \<Rightarrow> bool"
  assumes immutable: "\<forall>t. known t"
    and tense: "\<forall>t. foreknown t \<longleftrightarrow> known t \<and> future t"
    and first: "future before"
    and occurs: "\<not> future present"
    and completed: "\<not> future after"
  shows "(foreknown before \<and> known before) \<and> (known present \<and> \<not> foreknown present) \<and> (known after \<and> \<not> foreknown after) \<and> \<not> (\<forall>t. known t \<longrightarrow> foreknown t)"
proof -
 have restriction: "\<forall>t. foreknown t \<longrightarrow> future t" using tense by blast
 note now = past_event_remains_known_without_future_tense[where later=present and known=known and future=future and foreknown=foreknown, OF immutable occurs restriction]
 note past = past_event_remains_known_without_future_tense[where later=after and known=known and future=future and foreknown=foreknown, OF immutable completed restriction]
 have beginning: "foreknown before \<and> known before" using tense immutable first by blast
 show ?thesis using now past beginning by blast
qed

lemma the_two_objections_from_a_completed_birth_and_a_created_world_exchange_the_future_description_for_the_known_event:
  fixes birth creation :: "'event"
    and knownEarlier knownNow futureEarlier futureNow :: "'event \<Rightarrow> bool"
  assumes first: "futureEarlier birth \<and> futureEarlier creation"
    and occurred: "\<not> futureNow birth \<and> \<not> futureNow creation"
    and recognized: "knownEarlier birth \<and> knownEarlier creation"
    and unchanged: "\<forall>v. knownEarlier v \<longrightarrow> knownNow v"
  shows "((knownNow birth \<and> \<not> futureNow birth) \<and> (knownNow creation \<and> \<not> futureNow creation)) \<and> \<not> (\<forall>v. futureEarlier v \<longrightarrow> \<not> futureNow v \<longrightarrow> \<not> knownNow v) \<and> \<not> (\<exists>v. knownEarlier v \<and> \<not> knownNow v)"
  using assms by metis

lemma tomorrow_today_and_yesterday_name_one_day_from_three_different_speaking_positions:
  fixes earlier middle later :: "nat"
    and tomorrow today yesterday :: "nat \<Rightarrow> nat"
  assumes adjacent: "middle = earlier + 1 \<and> later = middle + 1"
    and nextDay: "\<forall>d. tomorrow d = d + 1"
    and present: "\<forall>d. today d = d"
    and previous: "\<forall>d. yesterday (d + 1) = d"
  shows "(tomorrow earlier = today middle \<and> today middle = yesterday later) \<and> tomorrow middle \<noteq> today middle \<and> \<not> (\<forall>t. tomorrow t = middle)"
proof -
 have same: "tomorrow earlier = today middle \<and> today middle = yesterday later" using adjacent nextDay present previous by auto
 have unequal: "tomorrow middle \<noteq> today middle" using nextDay[rule_format, of middle] present[rule_format, of middle] by simp
 show ?thesis using same unequal present by metis
qed

lemma the_fathers_prospective_confession_and_the_churches_retrospective_confession_can_agree_on_both_birth_and_death:
  fixes birthToCome birthPast deathToCome deathPast :: "'words"
    and birth death :: "'event"
    and designates :: "'words \<Rightarrow> 'event"
    and fathers church :: "'words \<Rightarrow> bool"
  assumes events: "birth \<noteq> death"
    and first: "designates birthToCome = birth \<and> designates deathToCome = death"
    and later: "designates birthPast = birth \<and> designates deathPast = death"
    and changed: "birthToCome \<noteq> birthPast \<and> deathToCome \<noteq> deathPast"
    and professed: "fathers birthToCome \<and> fathers deathToCome"
    and confessed: "church birthPast \<and> church deathPast"
  shows "(designates birthToCome = designates birthPast \<and> designates deathToCome = designates deathPast) \<and> (\<exists>x y. fathers x \<and> church y \<and> x \<noteq> y \<and> designates x = birth \<and> designates y = birth) \<and> (\<exists>x y. fathers x \<and> church y \<and> x \<noteq> y \<and> designates x = death \<and> designates y = death) \<and> designates birthToCome \<noteq> designates deathPast"
proof -
 note born = earlier_and_later_tense_descriptions_can_designate_the_same_known_event[where futureWords=birthToCome and pastWords=birthPast and event=birth and designates=designates, OF conjunct1[OF first] conjunct1[OF later] conjunct1[OF changed]]
 note died = earlier_and_later_tense_descriptions_can_designate_the_same_known_event[where futureWords=deathToCome and pastWords=deathPast and event=death and designates=designates, OF conjunct2[OF first] conjunct2[OF later] conjunct2[OF changed]]
 have witnessBirth: "\<exists>x y. fathers x \<and> church y \<and> x \<noteq> y \<and> designates x = birth \<and> designates y = birth" using professed confessed born first later by blast
 have witnessDeath: "\<exists>x y. fathers x \<and> church y \<and> x \<noteq> y \<and> designates x = death \<and> designates y = death" using professed confessed died first later by blast
 have distinguish: "designates birthToCome \<noteq> designates deathPast" using first later events by simp
 show ?thesis using witnessBirth witnessDeath distinguish born died by blast
qed

lemma the_two_possible_changes_in_todays_readers_imply_neither_an_acquisition_nor_a_loss_of_knowledge_in_time:
  fixes actual other :: "'order"
    and first second :: "'person"
    and reads :: "'order \<Rightarrow> 'person \<Rightarrow> bool"
    and known :: "'order \<Rightarrow> 'stage \<Rightarrow> 'person \<Rightarrow> bool"
  assumes here: "\<not> reads actual first \<and> reads actual second"
    and there: "reads other first \<and> \<not> reads other second"
    and truth: "\<forall>w t p. known w t p \<longleftrightarrow> reads w p"
  shows "(\<forall>t. \<not> known actual t first \<and> known other t first) \<and> (\<forall>t. known actual t second \<and> \<not> known other t second) \<and> \<not> (\<exists>w s t p. known w s p \<and> \<not> known w t p)"
using assms by blast

lemma an_asymmetry_of_generation_and_knowing_from_another_is_compatible_with_the_same_range_of_truth_in_father_and_word:
  fixes father son :: "'person"
    and knows :: "'person \<Rightarrow> 'truth \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and perfect :: "bool"
  assumes expresses: "perfect"
    and missing: "\<forall>x. knows father x \<longrightarrow> \<not> knows son x \<longrightarrow> \<not> perfect"
    and excess: "\<forall>x. knows son x \<longrightarrow> \<not> knows father x \<longrightarrow> \<not> perfect"
    and origin: "fromPerson son father"
    and unbegotten: "\<not> fromPerson father son"
  shows "(\<forall>x. knows father x \<longleftrightarrow> knows son x) \<and> father \<noteq> son \<and> \<not> (\<forall>p q. (\<forall>x. knows p x \<longleftrightarrow> knows q x) \<longrightarrow> (fromPerson q p \<longrightarrow> fromPerson p q))"
proof -
  note p = the_words_perfect_expression_excludes_both_omission_and_excess_in_knowledge[where fatherKnows="knows father" and wordKnows="knows son" and perfect=perfect, OF expresses missing excess]
  show ?thesis using p origin unbegotten by metis
qed

lemma identity_of_divine_knowledge_and_essence_carries_invariance_of_essence_over_to_knowledge_and_its_measure:
  fixes first second :: "'stage"
    and essence wisdom knowing :: "'stage \<Rightarrow> 'reality"
    and measure :: "'reality \<Rightarrow> nat"
  assumes art: "\<forall>t. knowing t = wisdom t"
    and simplicity: "\<forall>t. wisdom t = essence t"
    and stable: "essence first = essence second"
  shows "knowing first = knowing second \<and> measure (knowing first) = measure (knowing second) \<and> \<not> (measure (knowing first) < measure (knowing second)) \<and> \<not> (measure (knowing second) < measure (knowing first))"
using assms by (metis less_irrefl)

lemma the_unmade_possibility_can_be_known_as_possible_without_belonging_to_the_actual_range_of_the_knowledge_of_vision:
  fixes actual other :: "'order"
    and work :: "'work"
    and possible understood :: "'work \<Rightarrow> bool"
    and realized :: "'order \<Rightarrow> 'work \<Rightarrow> bool"
    and vision :: "'order \<Rightarrow> 'stage \<Rightarrow> 'work \<Rightarrow> bool"
  assumes power: "possible work"
    and intelligence: "\<forall>x. possible x \<longrightarrow> understood x"
    and unmade: "\<not> realized actual work"
    and alternative: "realized other work"
    and accuracy: "\<forall>w t x. vision w t x \<longleftrightarrow> realized w x"
  shows "(understood work \<and> (\<forall>t. \<not> vision actual t work)) \<and> (\<forall>t. vision other t work) \<and> actual \<noteq> other \<and> \<not> (\<exists>t. \<not> vision other t work)"
proof -
  have always: "\<forall>w. realized w work \<longrightarrow> (\<forall>t. vision w t work)" using accuracy by blast
  note p = counterfactual_knowledge_is_not_acquisition_in_time[where actual=actual and other=other and occurs="\<lambda>w. realized w work" and known="\<lambda>w t. vision w t work", OF unmade alternative always]
  show ?thesis using p power intelligence unmade alternative accuracy by blast
qed

lemma knowing_all_the_actual_works_and_one_additional_work_makes_the_alternative_range_properly_include_the_actual_range:
  fixes extra :: "'work"
    and actual other :: "'work \<Rightarrow> bool"
    and knownThere :: "'stage \<Rightarrow> 'work \<Rightarrow> bool"
  assumes retains: "\<forall>x. actual x \<longrightarrow> other x"
    and additional: "other extra"
    and absent: "\<not> actual extra"
    and eternal: "\<forall>t x. other x \<longrightarrow> knownThere t x"
  shows "(\<forall>x. actual x \<longrightarrow> other x) \<and> \<not> (\<forall>x. other x \<longrightarrow> actual x) \<and> (\<exists>x. other x \<and> \<not> actual x) \<and> \<not> (\<exists>t. \<not> knownThere t extra)"
proof -
  note p = a_wider_possible_range_does_not_require_learning_in_that_history[where extra=extra and actualRange=actual and possibleRange=other and knownThere=knownThere, OF additional absent eternal]
  show ?thesis using p retains absent additional by blast
qed

lemma a_general_order_for_each_kind_does_not_by_itself_assign_a_particular_guardian_to_every_animal:
  fixes animal person :: "'being"
    and kind :: "'being \<Rightarrow> 'kind"
    and order :: "'kind \<Rightarrow> bool"
    and governed specialGuardian :: "'being \<Rightarrow> bool"
  assumes care: "\<forall>k. order k"
    and ordinary: "\<forall>x. order (kind x) \<longrightarrow> governed x"
    and human: "specialGuardian person"
    and apocryphal: "\<not> specialGuardian animal"
  shows "(governed animal \<and> \<not> specialGuardian animal) \<and> (governed person \<and> specialGuardian person) \<and> \<not> (\<forall>x. order (kind x) \<longrightarrow> specialGuardian x)"
using assms by blast

lemma the_knowledge_of_different_dated_numbers_requires_neither_recounting_nor_the_same_recipient_of_the_moral_law:
  fixes ox :: "'being"
    and early late :: "'moment"
    and creature governed lawReceiver rational :: "'being \<Rightarrow> bool"
    and number :: "'moment \<Rightarrow> nat"
    and knownNumber :: "'stage \<Rightarrow> 'moment \<Rightarrow> nat"
  assumes beast: "creature ox"
    and care: "\<forall>x. creature x \<longrightarrow> governed x"
    and irrational: "\<not> rational ox"
    and address: "\<forall>x. lawReceiver x \<longrightarrow> rational x"
    and count: "\<forall>s t. knownNumber s t = number t"
    and change: "number early \<noteq> number late"
  shows "(governed ox \<and> \<not> lawReceiver ox) \<and> (\<forall>s t m. knownNumber s m = knownNumber t m) \<and> (\<forall>s. knownNumber s early \<noteq> knownNumber s late)"
proof -
  note p = universal_care_can_include_oxen_without_giving_them_the_rational_law[where ox=ox and creature=creature and governed=governed and lawReceiver=lawReceiver and rational=rational, OF beast care irrational address]
  show ?thesis using p count change by metis
qed

lemma knowing_all_temporal_goods_and_evils_does_not_make_every_known_evil_either_future_or_a_prepared_saving_good:
  fixes pastWrong futureWrong :: "'thing"
    and known future forecast prepared good :: "'thing \<Rightarrow> bool"
  assumes past: "known pastWrong \<and> \<not> future pastWrong"
    and later: "future futureWrong"
    and wrong: "\<not> good futureWrong"
    and range: "\<forall>x. forecast x \<longrightarrow> future x"
    and complete: "\<forall>x. future x \<longrightarrow> forecast x"
    and objects: "\<forall>x. prepared x \<longrightarrow> good x"
    and priority: "\<forall>x. prepared x \<longrightarrow> forecast x"
  shows "(known pastWrong \<and> \<not> forecast pastWrong) \<and> (forecast futureWrong \<and> \<not> prepared futureWrong) \<and> (\<forall>x. prepared x \<longrightarrow> forecast x) \<and> \<not> (\<forall>x. forecast x \<longrightarrow> prepared x)"
proof -
  note p = foreknowledge_has_a_wider_range_than_the_preparation_of_grace[where fault=futureWrong and future=future and foreknown=forecast and prepared=prepared and good=good, OF later wrong complete objects priority]
  show ?thesis using p past range complete later objects wrong by blast
qed

lemma foreseeing_another_persons_fault_unto_death_does_not_make_that_fault_a_saving_good_prepared_by_god:
  fixes chosen other :: "'person"
    and benefit fault :: "'act"
    and elect foreseenPerishing :: "'person \<Rightarrow> bool"
    and foresees prepared saving authored evilAct :: "'act \<Rightarrow> bool"
    and commits :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
  assumes beneficiary: "elect chosen"
    and gift: "elect chosen \<longrightarrow> prepared benefit"
    and condemned: "foreseenPerishing other"
    and event: "foreseenPerishing other \<longrightarrow> commits other fault \<and> foresees fault"
    and good: "\<forall>a. prepared a \<longrightarrow> saving a"
    and evil: "evilAct fault"
    and unsaving: "\<forall>a. evilAct a \<longrightarrow> \<not> saving a"
    and ownership: "\<forall>a. authored a \<longrightarrow> \<not> evilAct a"
  shows "(prepared benefit \<and> saving benefit) \<and> (commits other fault \<and> foresees fault \<and> \<not> prepared fault \<and> \<not> authored fault) \<and> \<not> (\<forall>a. foresees a \<longrightarrow> prepared a)"
using assms by blast

lemma augustines_appeal_to_the_promise_to_abraham_needs_the_preservation_of_the_number_as_well_as_the_possibility_of_replacement:
  fixes former :: "'person"
    and place :: "'place"
    and occupies :: "'person \<Rightarrow> 'place \<Rightarrow> bool"
    and promised :: "'place \<Rightarrow> bool"
  assumes allotted: "promised place"
    and fulfilment: "\<forall>p. promised p \<longrightarrow> (\<exists>who. occupies who p)"
    and excluded: "\<not> occupies former place"
  shows "(\<exists>other. occupies other place \<and> other \<noteq> former) \<and> \<not> (\<forall>p. promised p \<longrightarrow> (\<forall>who. occupies who p \<longrightarrow> who = former))"
using assms by metis

lemma the_increase_or_decrease_in_the_objection_from_grace_depends_on_what_happens_to_the_other_recipients:
  fixes countOthers original removed increased replaced :: "nat"
  assumes starting: "original = countOthers + 1"
    and removal: "removed = countOthers"
    and addition: "increased = original + 1"
    and substitution: "replaced = removed + 1"
  shows "(removed < original \<and> original < increased) \<and> (replaced = original \<and> removed \<noteq> replaced)"
using assms by arith

lemma the_renewed_objection_is_valid_on_its_necessity_premise_but_actual_eternal_election_does_not_supply_that_premise:
  fixes actual :: "'order"
    and elect saved lost :: "'order \<Rightarrow> bool"
  assumes chosen: "elect actual"
    and secures: "\<forall>w. elect w \<longrightarrow> saved w"
    and excludes: "\<forall>w. saved w \<longrightarrow> \<not> lost w"
    and alternative: "\<exists>w. \<not> saved w"
  shows "((\<forall>w. elect w) \<longrightarrow> (\<forall>w. \<not> lost w)) \<and> \<not> lost actual \<and> (\<exists>w. \<not> elect w \<and> \<not> saved w) \<and> \<not> (\<forall>w. elect w)"
proof -
  note p = the_foreknowledge_distinction_separates_alternative_loss_from_loss_while_elect[where actual=actual and elect=elect and saved=saved and lost=lost, OF chosen secures alternative excludes]
  show ?thesis using p secures excludes by blast
qed

lemma present_justification_help_toward_perseverance_and_future_beatitude_are_distinct_effects_of_the_prepared_grace:
  fixes recipient :: "'person"
    and justice aid glory :: "'good"
    and chosen :: "'person \<Rightarrow> bool"
    and prepared givenNow later :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
  assumes choice: "chosen recipient"
    and plan: "\<forall>p. chosen p \<longrightarrow> prepared p justice \<and> prepared p aid \<and> prepared p glory"
    and actual: "givenNow recipient justice \<and> givenNow recipient aid"
    and future: "later recipient glory \<and> \<not> givenNow recipient glory"
  shows "(prepared recipient justice \<and> prepared recipient aid \<and> prepared recipient glory) \<and> (givenNow recipient justice \<and> givenNow recipient aid \<and> later recipient glory) \<and> justice \<noteq> glory \<and> aid \<noteq> glory"
using assms by metis

lemma the_pseudo_augustinian_rule_indexes_the_prepared_penalty_to_foreseen_fault_and_distinguishes_the_two_objects:
  fixes person :: "'person"
    and fault penalty :: "'object"
    and knows prepares :: "'object \<Rightarrow> bool"
    and own :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
    and awardedFor :: "'person \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes known: "knows fault"
    and notPrepared: "\<not> prepares fault"
    and sentence: "awardedFor person penalty fault"
    and justice: "\<forall>p y x. awardedFor p y x \<longrightarrow> own p x \<and> prepares y"
  shows "(own person fault \<and> knows fault \<and> \<not> prepares fault) \<and> (awardedFor person penalty fault \<and> prepares penalty \<and> penalty \<noteq> fault) \<and> \<not> (\<forall>x. knows x \<longrightarrow> prepares x)"
proof -
  have award: "own person fault \<and> prepares penalty" using justice sentence by blast
  have sanction: "prepares penalty" using award by blast
  note p = foreseen_fault_and_prepared_punishment_are_distinct[where fault=fault and penalty=penalty and foreseen=knows and prepared=prepares, OF known notPrepared sanction]
  show ?thesis using p award known sentence notPrepared by blast
qed

lemma the_gift_of_perseverance_can_be_prepared_before_a_recipient_can_have_earned_it_by_mature_obedience:
  fixes infant :: "'person"
    and receives mature earlierObedience foreseen prepared :: "'person \<Rightarrow> bool"
  assumes grant: "receives infant"
    and age: "\<not> mature infant"
    and capacity: "\<forall>p. earlierObedience p \<longrightarrow> mature p"
    and foresight: "\<forall>p. receives p \<longrightarrow> foreseen p"
    and plan: "\<forall>p. receives p \<longrightarrow> prepared p"
  shows "(receives infant \<and> foreseen infant \<and> prepared infant \<and> \<not> earlierObedience infant) \<and> \<not> (\<forall>p. receives p \<longrightarrow> earlierObedience p)"
using assms by blast

lemma preparing_the_guilty_person_for_punishment_does_not_prepare_that_person_to_commit_the_offence:
  fixes guilty saint :: "'person"
    and fault penalty justice loss :: "'object"
    and preparedFor :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
    and equitable :: "'object \<Rightarrow> bool"
  assumes sentence: "preparedFor guilty penalty"
    and gift: "preparedFor saint justice"
    and rule: "\<forall>p x. preparedFor p x \<longrightarrow> equitable x"
    and malice: "\<not> equitable fault"
    and unjustLoss: "\<not> equitable loss"
  shows "(preparedFor guilty penalty \<and> \<not> preparedFor guilty fault) \<and> (preparedFor saint justice \<and> \<not> preparedFor guilty loss) \<and> penalty \<noteq> fault"
using assms by metis

lemma the_desert_of_withholding_mercy_does_not_imply_a_parallel_antecedent_desert_in_the_recipient_of_mercy:
  fixes condemned released :: "'person"
    and withheld hardened impelled meritsWithholding meritsMercy owed receivesFreely :: "'person \<Rightarrow> bool"
  assumes withholding: "withheld condemned"
    and hardening: "\<forall>p. withheld p \<longrightarrow> hardened p"
    and noForce: "\<not> impelled condemned"
    and debt: "meritsWithholding condemned"
    and freedom: "receivesFreely released"
    and gratuitous: "\<forall>p. receivesFreely p \<longrightarrow> \<not> owed p"
    and merit: "\<forall>p. meritsMercy p \<longrightarrow> owed p"
  shows "(hardened condemned \<and> meritsWithholding condemned \<and> \<not> impelled condemned) \<and> (receivesFreely released \<and> \<not> meritsMercy released) \<and> \<not> (\<forall>p. receivesFreely p \<longrightarrow> meritsMercy p)"
proof -
  note p = withheld_grace_need_not_be_a_positive_impulse_to_fault[where person=condemned and withheld=withheld and hardened=hardened and impelled=impelled, OF withholding hardening noForce]
  show ?thesis using p debt noForce freedom gratuitous merit by blast
qed

lemma an_unknown_just_ground_for_withholding_mercy_need_not_be_a_positive_impulse_to_the_sinners_fault:
  fixes sinner :: "'person"
    and withheld hardened impelled :: "'person \<Rightarrow> bool"
    and justGround understood :: "'reason \<Rightarrow> bool"
  assumes withholding: "withheld sinner"
    and hardening: "\<forall>p. withheld p \<longrightarrow> hardened p"
    and noForce: "\<not> impelled sinner"
    and equity: "\<exists>r. justGround r"
    and hidden: "\<forall>r. justGround r \<longrightarrow> \<not> understood r"
  shows "(hardened sinner \<and> \<not> impelled sinner) \<and> (\<exists>r. justGround r \<and> \<not> understood r) \<and> \<not> (\<exists>r. justGround r \<and> understood r)"
proof -
  note p = withheld_grace_need_not_be_a_positive_impulse_to_fault[where person=sinner and withheld=withheld and hardened=hardened and impelled=impelled, OF withholding hardening noForce]
  show ?thesis using p noForce equity hidden by blast
qed

lemma the_temporal_desert_of_hardening_does_not_make_the_earlier_divine_decision_a_reward_for_that_desert:
  fixes jacob esau :: "'person"
    and offense :: "'act"
    and didBefore earnsThen didLater warrantsWithholding :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
  assumes first: "\<forall>x. \<not> didBefore jacob x"
    and second: "\<forall>x. \<not> didBefore esau x"
    and ground: "\<forall>p x. earnsThen p x \<longrightarrow> didBefore p x"
    and later: "didLater esau offense"
    and desert: "\<forall>p x. didLater p x \<longrightarrow> warrantsWithholding p x"
  shows "(\<forall>x. \<not> earnsThen jacob x) \<and> (\<forall>x. \<not> earnsThen esau x) \<and> (warrantsWithholding esau offense \<and> \<not> earnsThen esau offense) \<and> \<not> (\<forall>p x. warrantsWithholding p x \<longrightarrow> earnsThen p x)"
proof -
  note p = absence_of_prior_deeds_excludes_a_prenatal_merit_of_choice[where jacob=jacob and esau=esau and didBefore=didBefore and meritsBy=earnsThen, OF first second ground]
  show ?thesis using p later desert by blast
qed

lemma the_earlier_allocation_of_faith_and_works_makes_the_gift_of_the_spirit_an_intermediate_step:
  fixes faith election spirit work life :: "'ground"
    and before :: "'ground \<Rightarrow> 'ground \<Rightarrow> bool"
  assumes faithFirst: "before faith election"
    and bestows: "before election spirit"
    and enables: "before spirit work"
    and attains: "before work life"
    and trans: "\<forall>x y z. before x y \<longrightarrow> before y z \<longrightarrow> before x z"
    and strict: "\<forall>x. \<not> before x x"
  shows "(before faith spirit \<and> before election work \<and> before faith life) \<and> \<not> before election faith"
using assms by metis

lemma the_spirit_can_give_the_faith_by_which_a_person_believes_without_becoming_the_believer_in_that_persons_place:
  fixes faith goodWork :: "'act"
    and recipient giver :: "'person"
    and acts willing prepared :: "'act \<Rightarrow> bool"
    and performs :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
  assumes believes: "acts faith"
    and works: "acts goodWork"
    and voluntary: "\<forall>x. acts x \<longrightarrow> willing x"
    and gift: "\<forall>x. acts x \<longrightarrow> prepared x"
    and subject: "performs recipient faith"
    and personal: "\<forall>p. performs p faith \<longrightarrow> p = recipient"
    and distinct: "giver \<noteq> recipient"
  shows "(performs recipient faith \<and> \<not> performs giver faith) \<and> (willing faith \<and> prepared faith) \<and> (willing goodWork \<and> prepared goodWork) \<and> \<not> (\<forall>x. prepared x \<longrightarrow> performs giver x)"
proof -
  note p = faith_and_works_can_be_attributed_to_a_willing_recipient_and_to_the_giver_who_prepares_the_will[where faith=faith and goodWork=goodWork and humanActs=acts and voluntary=willing and preparedByGrace=prepared, OF believes works voluntary gift]
  show ?thesis using p subject personal distinct by blast
qed

lemma foreseeing_the_faith_one_will_give_differs_from_choosing_on_account_of_faith_supplied_independently:
  fixes faith choice holiness :: "'ground"
    and before :: "'ground \<Rightarrow> 'ground \<Rightarrow> bool"
    and foreseen :: "'ground \<Rightarrow> bool"
  assumes given: "before choice faith"
    and growth: "before faith holiness"
    and foresight: "foreseen faith \<and> foreseen holiness"
    and trans: "\<forall>x y z. before x y \<longrightarrow> before y z \<longrightarrow> before x z"
    and strict: "\<forall>x. \<not> before x x"
  shows "(foreseen faith \<and> \<not> before faith choice) \<and> (foreseen holiness \<and> before choice holiness \<and> \<not> before holiness choice) \<and> \<not> (\<forall>x. foreseen x \<longrightarrow> before x choice)"
proof -
  note p = received_faith_cannot_be_anterior_merit_of_election[where faith=faith and election=choice and prior=before, OF given trans strict]
  show ?thesis using p given growth foresight trans strict by metis
qed

lemma the_twins_without_earlier_deeds_cannot_receive_their_bodies_as_prisons_deserved_through_personal_prenatal_faults:
  fixes jacob esau :: "'person"
    and did earns :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
    and assignedAsPrison :: "'person \<Rightarrow> bool"
  assumes elder: "\<forall>x. \<not> did esau x"
    and younger: "\<forall>x. \<not> did jacob x"
    and ground: "\<forall>p x. earns p x \<longrightarrow> did p x"
    and hypothesis: "\<forall>p. assignedAsPrison p \<longrightarrow> (\<exists>x. earns p x)"
  shows "\<not> assignedAsPrison jacob \<and> \<not> assignedAsPrison esau \<and> \<not> (\<forall>p. assignedAsPrison p)"
proof -
  note p = absence_of_prior_deeds_excludes_a_prenatal_merit_of_choice[where jacob=jacob and esau=esau and didBefore=did and meritsBy=earns, OF younger elder ground]
  show ?thesis using p hypothesis by blast
qed

lemma the_grant_that_makes_paul_a_believer_and_the_mercy_shown_to_him_as_an_apostle_are_distinguished_by_their_conditions:
  fixes initial ministry :: "'occasion"
    and mercy alreadyBelieves entrusted competent :: "'occasion \<Rightarrow> bool"
  assumes first: "mercy initial \<and> \<not> alreadyBelieves initial"
    and later: "mercy ministry \<and> alreadyBelieves ministry"
    and office: "entrusted ministry"
    and fidelity: "\<forall>t. alreadyBelieves t \<longrightarrow> entrusted t \<longrightarrow> competent t"
  shows "(mercy initial \<and> \<not> alreadyBelieves initial) \<and> (entrusted ministry \<and> competent ministry) \<and> initial \<noteq> ministry \<and> \<not> (\<forall>t. mercy t \<longrightarrow> alreadyBelieves t)"
proof -
  note p = mercy_responding_to_a_penitents_will_is_compatible_with_a_prior_call_preparing_that_very_will[where call=initial and response=ministry and mercy=mercy and willAlreadyPresent=alreadyBelieves, OF first later]
  show ?thesis using p first later office fidelity by blast
qed

lemma the_preparation_of_the_good_act_and_the_absence_of_positive_compulsion_in_the_bad_act_defeat_the_proposed_causal_symmetry:
  fixes recipient sinner :: "'person"
    and chosen madeFaithful withheld hardened impelled culpable :: "'person \<Rightarrow> bool"
  assumes election: "chosen recipient"
    and efficacy: "\<forall>p. chosen p \<longrightarrow> madeFaithful p"
    and omission: "withheld sinner"
    and reading: "\<forall>p. withheld p \<longrightarrow> hardened p"
    and free: "\<not> impelled sinner"
    and fault: "culpable sinner"
  shows "(chosen recipient \<and> madeFaithful recipient) \<and> (hardened sinner \<and> culpable sinner \<and> \<not> impelled sinner) \<and> \<not> ((\<forall>p. chosen p \<longrightarrow> madeFaithful p) \<and> (\<forall>p. hardened p \<longrightarrow> impelled p))"
proof -
  note p = foreseen_evil_and_uncompelled_hardening_limit_the_analogy_with_mercy[where person=sinner and withheld=withheld and hardened=hardened and impelled=impelled and culpable=culpable, OF omission reading free fault]
  show ?thesis using p election efficacy free by blast
qed

lemma permanence_of_the_known_event_does_not_give_permanence_of_the_name_for_advance_knowledge_of_it:
  fixes before now after :: "'stage"
    and known future ahead :: "'stage \<Rightarrow> bool"
  assumes first: "known before"
    and permanence: "\<forall>s t. known s \<longrightarrow> known t"
    and definitionRule: "\<forall>t. ahead t \<longleftrightarrow> known t \<and> future t"
    and pending: "future before"
    and here: "\<not> future now"
    and past: "\<not> future after"
  shows "(\<forall>s t. known s \<longleftrightarrow> known t) \<and> (ahead before \<and> known now \<and> \<not> ahead now) \<and> \<not> (\<forall>s t. ahead s \<longrightarrow> ahead t)"
proof -
  have stays: "\<forall>t. known t" using first permanence by blast
  note p = the_loss_of_the_name_foreknown_begins_at_the_event_without_any_interruption_in_knowledge[where before=before and present=now and after=after and known=known and future=future and foreknown=ahead, OF stays definitionRule pending here past]
  show ?thesis using p permanence by blast
qed

lemma the_common_mass_in_augustines_response_to_julian_does_not_assign_the_twins_an_equal_personal_title_to_mercy:
  fixes esau jacob :: "'person"
    and common withheld hardened impelled deservesJudgment deservesMercy owed freeGift :: "'person \<Rightarrow> bool"
  assumes shared: "common esau \<and> common jacob"
    and withholding: "withheld esau"
    and privation: "\<forall>p. withheld p \<longrightarrow> hardened p"
    and unforced: "\<not> impelled esau"
    and dues: "deservesJudgment esau"
    and release: "freeGift jacob"
    and gift: "\<forall>p. freeGift p \<longrightarrow> \<not> owed p"
    and claim: "\<forall>p. deservesMercy p \<longrightarrow> owed p"
    and relief: "\<forall>p. freeGift p \<longrightarrow> \<not> hardened p"
  shows "(common esau \<and> hardened esau \<and> deservesJudgment esau) \<and> (common jacob \<and> \<not> hardened jacob \<and> \<not> deservesMercy jacob) \<and> \<not> (\<forall>p. common p \<longrightarrow> hardened p)"
proof -
  note p = the_desert_of_withholding_mercy_does_not_imply_a_parallel_antecedent_desert_in_the_recipient_of_mercy[where condemned=esau and released=jacob and withheld=withheld and hardened=hardened and impelled=impelled and meritsWithholding=deservesJudgment and meritsMercy=deservesMercy and owed=owed and receivesFreely=freeGift, OF withholding privation unforced dues release gift claim]
  show ?thesis using p shared relief release dues by blast
qed

end
