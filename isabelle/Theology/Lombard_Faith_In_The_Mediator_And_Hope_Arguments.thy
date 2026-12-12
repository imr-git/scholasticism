theory Lombard_Faith_In_The_Mediator_And_Hope_Arguments
  imports Lombard_Faith_Assent_And_Understanding_Arguments
begin

lemma veiled_assent_through_a_teacher_can_reach_an_article_the_learner_cannot_enumerate:
  fixes simple teacher :: "'person"
    and article :: "'article"
    and teaches believes lists :: "'person \<Rightarrow> 'article \<Rightarrow> bool"
    and trusts :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes adherence: "trusts simple teacher"
    and doctrine: "teaches teacher article"
    and reception: "\<forall>p q a. trusts p q \<longrightarrow> teaches q a \<longrightarrow> believes p a"
    and limited: "\<not> lists simple article"
  shows "believes simple article \<and> \<not> (\<forall>p a. believes p a \<longrightarrow> lists p a)"
  using assms by metis

lemma cornelius_can_hold_the_incarnation_without_knowing_whether_it_is_already_past:
  fixes cornelius :: "'person"
    and accepts knowsFulfilled instructed :: "'person \<Rightarrow> bool"
  assumes prior: "accepts cornelius"
    and uncertain: "\<not> knowsFulfilled cornelius"
    and preaching: "\<forall>p. accepts p \<longrightarrow> \<not> knowsFulfilled p \<longrightarrow> instructed p"
  shows "instructed cornelius \<and> \<not> (\<forall>p. accepts p \<longrightarrow> knowsFulfilled p)"
  using assms by metis

lemma necessary_companions_of_charity_need_not_by_themselves_suffice_for_charity:
  fixes unformed :: "'person"
    and believes expects loves :: "'person \<Rightarrow> bool"
  assumes accompany: "\<forall>p. loves p \<longrightarrow> believes p \<and> expects p"
    and assent: "believes unformed"
    and expectation: "expects unformed"
    and absence: "\<not> loves unformed"
  shows "(\<forall>p. loves p \<longrightarrow> believes p \<and> expects p) \<and> \<not> (\<forall>p. believes p \<longrightarrow> expects p \<longrightarrow> loves p)"
  using assms by metis

lemma a_past_good_or_another_persons_evil_can_be_believed_without_being_hoped_for:
  fixes passion harm :: "'object"
    and believed future good hoped :: "'object \<Rightarrow> bool"
  assumes belief: "believed passion \<and> believed harm"
    and past: "\<not> future passion"
    and evil: "\<not> good harm"
    and character: "\<forall>x. hoped x \<longrightarrow> future x \<and> good x"
  shows "(believed passion \<and> \<not> hoped passion) \<and> (believed harm \<and> \<not> hoped harm)"
  using assms by metis

lemma ordinary_expectation_of_resurrection_does_not_entail_faith_without_vision:
  fixes blessed :: "'person"
    and expects seesClearly faithVirtue :: "'person \<Rightarrow> bool"
  assumes futureEvent: "expects blessed"
    and vision: "seesClearly blessed"
    and proper: "\<forall>p. faithVirtue p \<longrightarrow> \<not> seesClearly p"
  shows "\<not> faithVirtue blessed \<and> \<not> (\<forall>p. expects p \<longrightarrow> faithVirtue p)"
  using assms by metis

lemma johns_question_does_not_by_itself_prove_ignorance_of_the_descent:
  fixes john :: "'speaker"
    and questioned appearsToDoubt trulyDoubts :: "'speaker \<Rightarrow> bool"
  assumes query: "questioned john"
    and appearance: "appearsToDoubt john"
    and compassion: "\<not> trulyDoubts john"
  shows "\<not> (\<forall>p. appearsToDoubt p \<longrightarrow> trulyDoubts p) \<and> \<not> (\<forall>p. questioned p \<longrightarrow> trulyDoubts p)"
  using speech_that_appears_to_express_doubt_need_not_signify_actual_doubt[where christ=john and appearsToDoubt=appearsToDoubt and trulyDoubts=trulyDoubts, OF appearance compassion] query compassion by blast

lemma equality_in_the_present_measure_of_faith_and_charity_does_not_entail_equal_permanence:
  fixes faith charity :: "'virtue"
    and measure :: "'virtue \<Rightarrow> nat"
    and remainsInVision :: "'virtue \<Rightarrow> bool"
  assumes present: "measure faith = measure charity"
    and passes: "\<not> remainsInVision faith"
    and endures: "remainsInVision charity"
  shows "\<not> (\<forall>x y. measure x = measure y \<longrightarrow> (remainsInVision x \<longleftrightarrow> remainsInVision y))"
  using assms by metis

lemma changing_from_future_to_past_does_not_restore_the_virtue_of_faith_where_the_event_is_clearly_known:
  fixes before after :: "'stage"
    and assents clear hasFaith future past :: "'stage \<Rightarrow> bool"
  assumes anticipation: "future before \<and> assents before"
    and memory: "past after \<and> assents after"
    and knowledge: "clear before \<and> clear after"
    and mode: "\<forall>s. hasFaith s \<longrightarrow> \<not> clear s"
  shows "((assents before \<and> \<not> hasFaith before) \<and> (assents after \<and> \<not> hasFaith after)) \<and> (future before \<and> past after) \<and> \<not> (\<forall>t. assents t \<longrightarrow> hasFaith t)"
  using assms by metis

lemma augustines_two_inferences_from_corneliuss_prayer_and_peters_mission_have_different_conclusions:
  fixes cornelius :: "'person"
    and invokes hasFaith knowsFulfilled :: "'person \<Rightarrow> bool"
    and peterSent salvationWithoutChrist :: "bool"
  assumes prayer: "invokes cornelius"
    and invocation: "\<forall>p. invokes p \<longrightarrow> hasFaith p"
    and beforeTeaching: "\<not> knowsFulfilled cornelius"
    and mission: "peterSent"
    and augustinianConditional: "salvationWithoutChrist \<longrightarrow> \<not> peterSent"
  shows "(hasFaith cornelius \<and> \<not> knowsFulfilled cornelius) \<and> \<not> salvationWithoutChrist \<and> \<not> (\<forall>p. hasFaith p \<longrightarrow> knowsFulfilled p)"
  using assms by metis

lemma distinguishing_merit_before_the_good_from_merit_before_the_act_of_hope:
  fixes expecter :: "'person"
    and expects grace meritBeforeHope meritBeforeGood hope presumptuous :: "'person \<Rightarrow> bool"
  assumes expectsGood: "expects expecter"
    and gift: "grace expecter"
    and laterMerit: "meritBeforeGood expecter"
    and noneEarlier: "\<not> meritBeforeHope expecter"
    and account: "\<forall>p. hope p \<longleftrightarrow> (expects p \<and> grace p \<and> (meritBeforeHope p \<or> meritBeforeGood p))"
    and warning: "\<forall>p. expects p \<longrightarrow> \<not> meritBeforeHope p \<longrightarrow> \<not> meritBeforeGood p \<longrightarrow> presumptuous p"
  shows "hope expecter \<and> \<not> (\<forall>p. hope p \<longrightarrow> meritBeforeHope p) \<and> (\<forall>p. expects p \<longrightarrow> \<not> meritBeforeHope p \<longrightarrow> \<not> meritBeforeGood p \<longrightarrow> presumptuous p \<and> \<not> hope p)"
  using assms by blast

lemma faith_and_hope_agree_on_what_is_unseen_without_agreeing_on_all_their_objects:
  fixes passion harm :: "'object"
    and believed hoped visible future good anothers :: "'object \<Rightarrow> bool"
  assumes belief: "believed passion \<and> believed harm"
    and unseenFaith: "\<forall>x. believed x \<longrightarrow> \<not> visible x"
    and unseenHope: "\<forall>x. hoped x \<longrightarrow> \<not> visible x"
    and past: "\<not> future passion"
    and evil: "\<not> good harm"
    and elsewhere: "anothers harm"
    and character: "\<forall>x. hoped x \<longrightarrow> future x \<and> good x"
  shows "(\<forall>x. visible x \<longrightarrow> \<not> believed x \<and> \<not> hoped x) \<and> (\<exists>x. anothers x \<and> believed x \<and> \<not> visible x \<and> \<not> hoped x) \<and> \<not> (\<forall>x. believed x \<longrightarrow> hoped x)"
proof -
  have cases: "(believed passion \<and> \<not> hoped passion) \<and> (believed harm \<and> \<not> hoped harm)"
    by (rule a_past_good_or_another_persons_evil_can_be_believed_without_being_hoped_for[where passion=passion and harm=harm and believed=believed and future=future and good=good and hoped=hoped, OF belief past evil character])
  show ?thesis using cases unseenFaith unseenHope elsewhere by blast
qed

lemma the_generality_of_hebrews_on_god_and_reward_does_not_dispense_with_faith_in_the_mediator:
  fixes saved approaches believesGod believesReward mediatorFaith :: "'person \<Rightarrow> bool"
  assumes access: "\<forall>p. saved p \<longrightarrow> approaches p"
    and hebrews: "\<forall>p. approaches p \<longrightarrow> believesGod p \<and> believesReward p"
    and remedy: "\<forall>p. saved p \<longrightarrow> mediatorFaith p"
  shows "(\<forall>p. saved p \<longrightarrow> believesGod p \<and> believesReward p \<and> mediatorFaith p) \<and> (\<forall>p. believesGod p \<and> believesReward p \<and> \<not> mediatorFaith p \<longrightarrow> \<not> saved p) \<and> ((\<forall>p. believesGod p \<longrightarrow> believesReward p \<longrightarrow> saved p) \<longrightarrow> (\<forall>p. believesGod p \<longrightarrow> believesReward p \<longrightarrow> mediatorFaith p))"
  using assms by metis

lemma the_two_generations_believe_in_the_same_mediator_with_distinct_temporal_judgments_about_the_same_events:
  fixes earlier later :: "'era"
    and birth death rising lastAssize :: "'event"
    and mediator :: "'person"
    and believedAsFuture believedAsPast :: "'era \<Rightarrow> 'event \<Rightarrow> bool"
    and subject :: "'event \<Rightarrow> 'person"
  assumes first: "\<forall>e. (e = birth \<or> e = death \<or> e = rising) \<longrightarrow> believedAsFuture earlier e"
    and laterProfession: "\<forall>e. (e = birth \<or> e = death \<or> e = rising) \<longrightarrow> believedAsPast later e"
    and incompatible: "\<forall>t e. believedAsPast t e \<longrightarrow> \<not> believedAsFuture t e"
    and commonExpectation: "believedAsFuture earlier lastAssize \<and> believedAsFuture later lastAssize"
    and onePerson: "\<forall>e. (e = birth \<or> e = death \<or> e = rising \<or> e = lastAssize) \<longrightarrow> subject e = mediator"
  shows "(\<forall>e. (e = birth \<or> e = death \<or> e = rising) \<longrightarrow> believedAsFuture earlier e \<and> believedAsPast later e \<and> subject e = subject lastAssize) \<and> (believedAsFuture earlier lastAssize \<and> believedAsFuture later lastAssize) \<and> \<not> (\<forall>e. believedAsFuture earlier e \<longrightarrow> believedAsFuture later e)"
  using assms by metis

lemma gregory_reads_the_two_groups_around_christ_as_directing_the_same_petition_to_one_recipient:
  fixes front rear :: "'group"
    and ancient later :: "'era"
    and christ :: "'person"
    and signifies :: "'group \<Rightarrow> 'era"
    and addresses :: "'group \<Rightarrow> 'person"
    and petitions :: "'era \<Rightarrow> 'person \<Rightarrow> bool"
  assumes typology: "signifies front = ancient \<and> signifies rear = later"
    and acclamation: "addresses front = christ \<and> addresses rear = christ"
    and reading: "\<forall>g. petitions (signifies g) (addresses g)"
    and periods: "ancient \<noteq> later"
  shows "(petitions ancient christ \<and> petitions later christ) \<and> front \<noteq> rear \<and> (\<exists>p. petitions ancient p \<and> petitions later p)"
  using assms by metis

lemma the_two_reported_measures_of_explicit_faith_before_the_advent_have_different_article_requirements:
  fixes hearer :: "'person"
    and trinity birth death rising lastAssize fourProposal twoProposal :: "'person \<Rightarrow> bool"
  assumes four: "\<forall>p. fourProposal p \<longleftrightarrow> (trinity p \<and> birth p \<and> death p \<and> rising p \<and> lastAssize p)"
    and two: "\<forall>p. twoProposal p \<longleftrightarrow> (trinity p \<and> birth p \<and> lastAssize p)"
    and hypothesis: "trinity hearer \<and> birth hearer \<and> lastAssize hearer"
    and unprofessed: "\<not> death hearer"
  shows "(\<forall>p. fourProposal p \<longrightarrow> twoProposal p) \<and> (twoProposal hearer \<and> \<not> fourProposal hearer) \<and> \<not> (\<forall>p. twoProposal p \<longrightarrow> fourProposal p)"
  using assms by metis

lemma the_future_resurrection_can_be_clearly_known_without_being_already_possessed:
  fixes christ :: "'person"
    and resurrection :: "'good"
    and clear possessed expects :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and downToBeGiven :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
  assumes vision: "clear christ resurrection"
    and future: "\<not> possessed christ resurrection"
    and awaited: "downToBeGiven christ resurrection"
    and anticipation: "\<forall>p g. downToBeGiven p g \<longrightarrow> \<not> possessed p g \<longrightarrow> expects p g"
  shows "(clear christ resurrection \<and> expects christ resurrection \<and> \<not> possessed christ resurrection) \<and> \<not> (\<forall>p g. clear p g \<longrightarrow> possessed p g)"
  using assms by metis

lemma present_fruition_and_clear_knowledge_exclude_the_two_theological_virtues_on_distinct_grounds:
  fixes christ :: "'person"
    and fruition resurrection :: "'good"
    and possesses expects :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and seesClearly faithVirtue hopeVirtue :: "'person \<Rightarrow> bool"
  assumes knowledge: "seesClearly christ"
    and future: "expects christ resurrection"
    and enjoyment: "possesses christ fruition"
    and bodily: "\<not> possesses christ resurrection"
    and faith: "\<forall>p. faithVirtue p \<longrightarrow> \<not> seesClearly p"
    and hope: "\<forall>p. hopeVirtue p \<longrightarrow> \<not> possesses p fruition"
  shows "(\<not> faithVirtue christ \<and> \<not> hopeVirtue christ) \<and> (fruition \<noteq> resurrection \<and> expects christ resurrection) \<and> \<not> (\<forall>p. expects p resurrection \<longrightarrow> hopeVirtue p)"
proof -
 have known: "\<not> faithVirtue christ \<and> \<not> (\<forall>p. expects p resurrection \<longrightarrow> faithVirtue p)" using ordinary_expectation_of_resurrection_does_not_entail_faith_without_vision[where blessed=christ and expects="\<lambda>p. expects p resurrection" and seesClearly=seesClearly and faithVirtue=faithVirtue, OF future knowledge faith] .
 show ?thesis using known hope enjoyment bodily future by blast
qed

lemma a_common_psalmic_voice_can_belong_to_head_and_members_without_giving_each_the_same_mode_of_hope:
  fixes head member :: "'person"
    and voicesPrayer enjoysGod theologicalHope :: "'person \<Rightarrow> bool"
  assumes psalm: "voicesPrayer head \<and> voicesPrayer member"
    and already: "enjoysGod head"
    and pilgrim: "theologicalHope member"
    and properHope: "\<forall>p. theologicalHope p \<longrightarrow> \<not> enjoysGod p"
  shows "(voicesPrayer head \<and> voicesPrayer member \<and> head \<noteq> member) \<and> (\<not> theologicalHope head \<and> theologicalHope member) \<and> \<not> (\<forall>p. voicesPrayer p \<longrightarrow> theologicalHope p)"
  using assms by metis

lemma the_vision_and_fruition_of_christ_resolve_the_opening_objection_about_a_fullness_that_includes_charity:
  fixes christ :: "'person"
    and faithGift hopeGift charity :: "'gift"
    and fruition resurrection :: "'good"
    and possesses expects :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and seesClearly :: "'person \<Rightarrow> bool"
    and hasGift :: "'person \<Rightarrow> 'gift \<Rightarrow> bool"
    and required :: "'gift \<Rightarrow> bool"
    and full :: "bool"
  assumes knowledge: "seesClearly christ"
    and future: "expects christ resurrection"
    and enjoyment: "possesses christ fruition"
    and bodily: "\<not> possesses christ resurrection"
    and faith: "\<forall>p. hasGift p faithGift \<longrightarrow> \<not> seesClearly p"
    and hope: "\<forall>p. hasGift p hopeGift \<longrightarrow> \<not> possesses p fruition"
    and plenitude: "full"
    and coverage: "full \<longrightarrow> (\<forall>g. required g \<longrightarrow> hasGift christ g)"
    and love: "hasGift christ charity"
  shows "(full \<and> hasGift christ charity) \<and> (\<not> hasGift christ faithGift \<and> \<not> hasGift christ hopeGift) \<and> (\<not> required faithGift \<and> \<not> required hopeGift) \<and> (fruition \<noteq> resurrection \<and> expects christ resurrection)"
proof -
 note grounds = present_fruition_and_clear_knowledge_exclude_the_two_theological_virtues_on_distinct_grounds[where christ=christ and fruition=fruition and resurrection=resurrection and possesses=possesses and expects=expects and seesClearly=seesClearly and faithVirtue="\<lambda>p. hasGift p faithGift" and hopeVirtue="\<lambda>p. hasGift p hopeGift", OF knowledge future enjoyment bodily faith hope]
 have noF: "\<not> hasGift christ faithGift" and noH: "\<not> hasGift christ hopeGift" using grounds by auto
 note initialQuestion = the_objection_about_fullness_requires_faith_or_hope_to_belong_to_the_gifts_demanded_in_the_state_in_question[where faith=faithGift and hope=hopeGift and charity=charity and required=required and possessed="hasGift christ" and full=full, OF coverage love noF noH]
 show ?thesis using grounds initialQuestion plenitude love by blast
qed

lemma the_patriarchs_waiting_for_clear_vision_and_christ_awaiting_resurrection_do_not_await_the_same_unpossessed_good:
  fixes christ patriarch :: "'person"
    and before after :: "'stage"
    and divineVision rising :: "'good"
    and possesses expects :: "'person \<Rightarrow> 'stage \<Rightarrow> 'good \<Rightarrow> bool"
    and seesGod :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes waits: "expects patriarch before divineVision"
    and privation: "\<not> possesses patriarch before divineVision"
    and release: "possesses patriarch after divineVision"
    and fruition: "possesses christ before divineVision"
    and awaitsBody: "expects christ before rising"
    and bodyFuture: "\<not> possesses christ before rising"
    and vision: "\<forall>p t. seesGod p t \<longleftrightarrow> possesses p t divineVision"
  shows "(expects patriarch before divineVision \<and> \<not> seesGod patriarch before \<and> seesGod patriarch after) \<and> (seesGod christ before \<and> expects christ before rising \<and> \<not> possesses christ before rising) \<and> (divineVision \<noteq> rising \<and> before \<noteq> after \<and> patriarch \<noteq> christ)"
  using assms by metis

end
