theory Lombard_Faith_Assent_And_Understanding_Arguments
  imports Lombard_Death_And_Personal_Union_Arguments
begin

lemma persisting_assent_can_become_virtuous_when_charity_supervenes:
  fixes before after :: "'time"
    and assent charity virtuous :: "'time \<Rightarrow> bool"
  assumes continuous: "assent before \<and> assent after"
    and formerly: "\<not> charity before"
    and gift: "charity after"
    and criterion: "\<forall>t. virtuous t \<longleftrightarrow> assent t \<and> charity t"
  shows "(assent before \<and> \<not> virtuous before) \<and> virtuous after"
  using assms by metis

lemma awareness_of_ones_own_faith_does_not_make_its_object_visible:
  fixes habit article :: "'item"
    and seen believed :: "'item \<Rightarrow> bool"
  assumes reflection: "seen habit"
    and assent: "believed article"
    and proper: "\<forall>x. believed x \<longrightarrow> \<not> seen x"
  shows "habit \<noteq> article \<and> (\<exists>x. believed x \<and> \<not> seen x)"
  using assms by metis

lemma the_priority_of_believing_for_hoping_does_not_reverse_charitys_role_in_living_faith:
  fixes feared :: "'object"
    and believe hope :: "'object \<Rightarrow> bool"
    and charity formedFaith :: "bool"
  assumes precondition: "\<forall>x. hope x \<longrightarrow> believe x"
    and expected: "believe feared"
    and unwelcome: "\<not> hope feared"
    and form: "formedFaith \<longrightarrow> charity"
  shows "(\<forall>x. hope x \<longrightarrow> believe x) \<and> \<not> (\<forall>x. believe x \<longrightarrow> hope x) \<and> (\<not> charity \<longrightarrow> \<not> formedFaith)"
  using assms by metis

lemma seeing_a_sign_can_support_belief_in_something_the_senses_do_not_reach:
  fixes sign mystery :: "'object"
    and visible believed :: "'object \<Rightarrow> bool"
    and grounds :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes appearance: "visible sign"
    and hidden: "\<not> visible mystery"
    and evidence: "grounds sign mystery"
    and response: "\<forall>x y. visible x \<longrightarrow> grounds x y \<longrightarrow> believed y"
  shows "(believed mystery \<and> \<not> visible mystery) \<and> sign \<noteq> mystery"
  using assms by metis

lemma one_can_believe_with_partial_understanding_before_full_knowledge:
  fixes mystery :: "'object"
    and believed someGrasp fullyKnown :: "'object \<Rightarrow> bool"
  assumes faith: "believed mystery"
    and preaching: "\<forall>x. believed x \<longrightarrow> someGrasp x"
    and incomplete: "\<not> fullyKnown mystery"
  shows "someGrasp mystery \<and> \<not> (\<forall>x. believed x \<longrightarrow> fullyKnown x) \<and> \<not> (\<forall>x. believed x \<longrightarrow> \<not> someGrasp x)"
  using assms by metis

lemma assenting_to_what_god_says_does_not_alone_establish_adherence_by_love:
  fixes hearer :: "'person"
    and assents recognizes adheres :: "'person \<Rightarrow> bool"
  assumes testimony: "assents hearer"
    and recognition: "recognizes hearer"
    and withoutLove: "\<not> adheres hearer"
  shows "\<not> (\<forall>p. assents p \<longrightarrow> adheres p) \<and> \<not> (\<forall>p. recognizes p \<longrightarrow> adheres p)"
  using assms by metis

lemma distinct_habits_of_one_kind_account_for_the_common_faith_of_two_believers:
  fixes first second :: "'person"
    and habit :: "'person \<Rightarrow> 'habit"
    and bearer :: "'habit \<Rightarrow> 'person"
    and kind :: "'habit \<Rightarrow> 'kind"
  assumes distinct: "first \<noteq> second"
    and held: "\<forall>p. bearer (habit p) = p"
    and faith: "kind (habit first) = kind (habit second)"
  shows "habit first \<noteq> habit second \<and> (\<exists>x y. x \<noteq> y \<and> kind x = kind y)"
  using assms by metis

lemma a_harmlessly_unknown_unseen_fact_excludes_making_all_the_unseen_articles_of_required_faith:
  fixes ordinary article :: "'object"
    and visible ignored required deviatesThroughIgnorance :: "'object \<Rightarrow> bool"
  assumes hidden: "\<not> visible ordinary"
    and ignorance: "ignored ordinary"
    and harmless: "\<not> deviatesThroughIgnorance ordinary"
    and obligation: "\<forall>x. required x \<longrightarrow> ignored x \<longrightarrow> deviatesThroughIgnorance x"
    and articleOfFaith: "required article"
    and unseen: "\<not> visible article"
  shows "(\<exists>x. \<not> visible x \<and> \<not> required x) \<and> \<not> (\<forall>x. \<not> visible x \<longrightarrow> required x) \<and> article \<noteq> ordinary \<and> \<not> visible article"
  using assms by metis

lemma the_two_readings_of_hebrews_preserve_both_the_distinction_of_faith_from_hope_and_their_coexistence:
  fixes faith hope :: "'virtue"
    and unwelcome :: "'object"
    and act :: "'virtue \<Rightarrow> 'object \<Rightarrow> bool"
    and broad foundation :: "'virtue \<Rightarrow> bool"
    and living hopeful loving :: "bool"
  assumes shared: "broad faith \<and> broad hope"
    and proper: "foundation faith \<and> \<not> foundation hope"
    and presupposes: "\<forall>x. act hope x \<longrightarrow> act faith x"
    and believed: "act faith unwelcome"
    and unhoped: "\<not> act hope unwelcome"
    and charity: "living \<longrightarrow> loving"
    and together: "living \<longrightarrow> hopeful"
  shows "(broad faith \<and> broad hope \<and> faith \<noteq> hope) \<and> (foundation faith \<and> \<not> foundation hope) \<and> \<not> (\<forall>x. act faith x \<longrightarrow> act hope x) \<and> (living \<longrightarrow> hopeful \<and> loving)"
proof -
  have comparison: "(\<forall>x. act hope x \<longrightarrow> act faith x) \<and> \<not> (\<forall>x. act faith x \<longrightarrow> act hope x) \<and> (\<not> loving \<longrightarrow> \<not> living)"
    by (rule the_priority_of_believing_for_hoping_does_not_reverse_charitys_role_in_living_faith[where feared=unwelcome and charity=loving and formedFaith=living, OF presupposes believed unhoped charity])
  show ?thesis using comparison shared proper together charity by auto
qed

lemma the_creed_and_the_inward_faith_of_the_believer_can_share_a_name_while_only_the_believer_sees_that_habit:
  fixes believer neighbor :: "'person"
    and habit article :: "'item"
    and sees :: "'person \<Rightarrow> 'item \<Rightarrow> bool"
    and believesArticle namedFaith :: "'item \<Rightarrow> bool"
  assumes distinct: "neighbor \<noteq> believer"
    and inward: "sees believer habit"
    and privateToBeliever: "\<forall>p. sees p habit \<longrightarrow> p = believer"
    and profession: "believesArticle article"
    and hidden: "\<forall>i. believesArticle i \<longrightarrow> \<not> sees believer i"
    and usage: "namedFaith habit \<and> namedFaith article"
  shows "(namedFaith habit \<and> namedFaith article \<and> habit \<noteq> article) \<and> \<not> sees neighbor habit \<and> \<not> (\<forall>i j. namedFaith i \<longrightarrow> namedFaith j \<longrightarrow> i = j)"
proof -
 have objects: "habit \<noteq> article \<and> (\<exists>x. believesArticle x \<and> \<not> sees believer x)"
  by (rule awareness_of_ones_own_faith_does_not_make_its_object_visible[where habit=habit and article=article and seen="sees believer" and believed=believesArticle, OF inward profession hidden])
 show ?thesis using objects distinct privateToBeliever usage by blast
qed

lemma thinking_without_assent_excludes_the_converse_of_augustines_definition_of_belief:
  fixes examination :: "'act"
    and considers assents believes :: "'act \<Rightarrow> bool"
  assumes account: "\<forall>x. believes x \<longleftrightarrow> (considers x \<and> assents x)"
    and considered: "considers examination"
    and withheld: "\<not> assents examination"
  shows "(\<forall>x. believes x \<longrightarrow> considers x) \<and> (considers examination \<and> \<not> believes examination) \<and> \<not> (\<forall>x. considers x \<longrightarrow> believes x)"
  using assms by metis

lemma the_foundation_identified_with_faith_working_through_love_excludes_the_trembling_assent_of_the_demons:
  fixes demon :: "'bearer"
    and assents loves livingFaith hasFoundation perishes :: "'bearer \<Rightarrow> bool"
  assumes trembling: "assents demon"
    and withoutLove: "\<not> loves demon"
    and living: "\<forall>x. livingFaith x \<longleftrightarrow> (assents x \<and> loves x)"
    and basis: "\<forall>x. hasFoundation x \<longrightarrow> livingFaith x"
    and security: "\<forall>x. hasFoundation x \<longrightarrow> \<not> perishes x"
  shows "(assents demon \<and> \<not> hasFoundation demon) \<and> \<not> (\<forall>x. assents x \<longrightarrow> hasFoundation x) \<and> (\<forall>x. hasFoundation x \<longrightarrow> loves x \<and> \<not> perishes x)"
  using assms by metis

lemma the_objection_about_fullness_requires_faith_or_hope_to_belong_to_the_gifts_demanded_in_the_state_in_question:
  fixes faith hope charity :: "'gift"
    and required possessed :: "'gift \<Rightarrow> bool"
    and full :: "bool"
  assumes criterion: "full \<longrightarrow> (\<forall>g. required g \<longrightarrow> possessed g)"
    and love: "possessed charity"
    and noFaith: "\<not> possessed faith"
    and noHope: "\<not> possessed hope"
  shows "((required faith \<or> required hope) \<longrightarrow> \<not> full) \<and> (full \<longrightarrow> \<not> required faith \<and> \<not> required hope) \<and> (charity \<noteq> faith \<and> charity \<noteq> hope)"
  using assms by metis

lemma pauls_measure_can_concern_gifts_received_through_faith_without_making_the_first_faith_a_reward_for_an_earlier_work:
  fixes first :: "nat"
    and petition :: "'act"
    and remission :: "'gift"
    and time :: "'act \<Rightarrow> nat"
    and merit willing faithful :: "'act \<Rightarrow> bool"
    and secures :: "'act \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes voluntary: "\<forall>x. merit x \<longrightarrow> willing x"
    and requiresFaith: "\<forall>x. merit x \<longrightarrow> faithful x"
    and arrival: "\<forall>x. faithful x \<longrightarrow> first \<le> time x"
    and prayer: "merit petition"
    and mercy: "secures petition remission"
  shows "(willing petition \<and> first \<le> time petition \<and> secures petition remission) \<and> \<not> (\<exists>x. merit x \<and> time x < first) \<and> \<not> (\<forall>x g. merit x \<longrightarrow> secures x g \<longrightarrow> time x < first)"
proof -
 note order = an_act_that_requires_grace_to_be_meritorious_cannot_earn_the_first_help_before_that_help_is_received[where first=first and whenAct=time and merits=merit and consents=willing and helped=faithful, OF voluntary requiresFaith arrival]
 have timing: "first \<le> time petition" using order prayer by blast
 have no: "\<not> (\<forall>x g. merit x \<longrightarrow> secures x g \<longrightarrow> time x < first)" using timing prayer mercy by fastforce
 show ?thesis using order prayer mercy no by blast
qed

lemma the_trust_given_to_an_apostles_words_and_the_demons_recognition_of_christ_test_different_uses_of_belief:
  fixes apostle christ faithfulHearer demon :: "'person"
    and trust identifies movesTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and hoped loved member :: "'person \<Rightarrow> bool"
  assumes apostolic: "trust faithfulHearer apostle"
    and humanWitness: "\<not> movesTo faithfulHearer apostle"
    and speech: "trust demon christ"
    and confession: "identifies demon christ"
    and noLove: "\<not> loved demon"
    and adhesion: "\<forall>p. movesTo p christ \<longrightarrow> loved p \<and> hoped p \<and> member p"
    and response: "\<forall>p. movesTo p christ \<longrightarrow> trust p christ"
  shows "(\<forall>p. movesTo p christ \<longrightarrow> trust p christ \<and> hoped p \<and> member p) \<and> \<not> (\<forall>p w. trust p w \<longrightarrow> movesTo p w) \<and> \<not> (\<forall>p. identifies p christ \<longrightarrow> movesTo p christ) \<and> (trust faithfulHearer apostle \<and> \<not> movesTo faithfulHearer apostle)"
proof -
 have absence: "\<not> movesTo demon christ" using noLove adhesion by blast
 note divisions = assenting_to_what_god_says_does_not_alone_establish_adherence_by_love[where hearer=demon and assents="\<lambda>p. trust p christ" and recognizes="\<lambda>p. identifies p christ" and adheres="\<lambda>p. movesTo p christ", OF speech confession absence]
 have first: "\<forall>p. movesTo p christ \<longrightarrow> trust p christ \<and> hoped p \<and> member p" using response adhesion by blast
 show ?thesis using divisions apostolic humanWitness first by blast
qed

lemma persistence_and_replacement_of_the_habit_can_agree_on_every_article_believed_and_on_the_new_presence_of_charity:
  fixes old replacement :: "'habit"
    and before after :: "'time"
    and article :: "'article"
    and content :: "'habit \<Rightarrow> 'article \<Rightarrow> bool"
    and believes :: "'time \<Rightarrow> 'article \<Rightarrow> bool"
    and assents charity virtuous :: "'time \<Rightarrow> bool"
  assumes different: "old \<noteq> replacement"
    and agreement: "\<forall>art. content old art \<longleftrightarrow> content replacement art"
    and initial: "\<forall>art. believes before art \<longleftrightarrow> content old art"
    and unchanged: "\<forall>art. believes after art \<longleftrightarrow> believes before art"
    and profession: "believes before article"
    and act: "\<forall>t. believes t article \<longrightarrow> assents t"
    and formerly: "\<not> charity before"
    and gift: "charity after"
    and criterion: "\<forall>t. virtuous t \<longleftrightarrow> (assents t \<and> charity t)"
  shows "(\<exists>h. h = old \<and> (\<forall>art. believes after art \<longleftrightarrow> content h art)) \<and> (\<exists>h. h \<noteq> old \<and> (\<forall>art. believes after art \<longleftrightarrow> content h art)) \<and> ((assents before \<and> \<not> virtuous before) \<and> virtuous after)"
proof -
 have first: "\<forall>art. believes after art \<longleftrightarrow> content old art" using initial unchanged by blast
 have one: "\<exists>h. h = old \<and> (\<forall>art. believes after art \<longleftrightarrow> content h art)" using first by blast
 have two: "\<exists>h. h \<noteq> old \<and> (\<forall>art. believes after art \<longleftrightarrow> content h art)" using different agreement first by metis
 have assent: "assents before \<and> assents after" using profession act unchanged by blast
 note stages = persisting_assent_can_become_virtuous_when_charity_supervenes[where before=before and after=after and assent=assents and charity=charity and virtuous=virtuous, OF assent formerly gift criterion]
 show ?thesis using stages one two by blast
qed

lemma the_one_person_whom_thomas_addresses_can_be_seen_as_man_and_confessed_as_god_under_distinct_respects:
  fixes christ :: "'person"
    and humanity divinity :: "'respect"
    and seen confessed believed :: "'person \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes appearance: "seen christ humanity"
    and profession: "confessed christ divinity"
    and faith: "\<forall>p r. confessed p r \<longrightarrow> believed p r"
    and unseen: "\<forall>p r. believed p r \<longrightarrow> \<not> seen p r"
  shows "(seen christ humanity \<and> believed christ divinity \<and> \<not> seen christ divinity) \<and> humanity \<noteq> divinity \<and> (\<exists>p. (\<exists>r. seen p r) \<and> (\<exists>r. believed p r))"
  using assms by metis

lemma intellectual_awareness_of_present_faith_differs_from_recollection_of_a_body_and_inference_to_anothers_life:
  fixes ownFaith rememberedBody imaginedBody otherSoul :: "'item"
    and intellectuallyPresent retained composed inferredFromMotion bodilySeen :: "'item \<Rightarrow> bool"
  assumes first: "intellectuallyPresent ownFaith \<and> \<not> retained ownFaith \<and> \<not> composed ownFaith \<and> \<not> inferredFromMotion ownFaith \<and> \<not> bodilySeen ownFaith"
    and memory: "retained rememberedBody"
    and formation: "composed imaginedBody"
    and analogy: "inferredFromMotion otherSoul \<and> \<not> bodilySeen otherSoul"
  shows "(ownFaith \<noteq> rememberedBody \<and> ownFaith \<noteq> imaginedBody \<and> ownFaith \<noteq> otherSoul) \<and> (intellectuallyPresent ownFaith \<and> \<not> bodilySeen ownFaith) \<and> \<not> (\<forall>x. \<not> bodilySeen x \<longrightarrow> inferredFromMotion x)"
  using assms by metis

lemma the_loss_of_belief_and_its_fulfillment_in_vision_are_different_endings_for_the_same_temporal_mode_of_knowing:
  fixes initial lapses seesLater :: "'stage"
    and truth :: "'content"
    and believed seen affirms :: "'stage \<Rightarrow> 'content \<Rightarrow> bool"
  assumes early: "believed initial truth"
    and loss: "\<not> affirms lapses truth"
    and fulfilled: "seen seesLater truth"
    and faithAssents: "\<forall>s x. believed s x \<longrightarrow> affirms s x"
    and visionAssents: "\<forall>s x. seen s x \<longrightarrow> affirms s x"
    and proper: "\<forall>s x. believed s x \<longrightarrow> \<not> seen s x"
  shows "(\<not> believed lapses truth \<and> \<not> believed seesLater truth) \<and> (\<not> affirms lapses truth \<and> affirms seesLater truth) \<and> initial \<noteq> seesLater \<and> lapses \<noteq> seesLater"
  using assms by metis

lemma an_actual_instance_of_faith_in_the_proper_sense_entails_an_unseen_object_under_the_intentionality_premise:
  fixes actual :: "'act"
    and habit :: "'item"
    and ofFaith :: "'act \<Rightarrow> bool"
    and hasObject :: "'act \<Rightarrow> 'item \<Rightarrow> bool"
    and seen believed :: "'item \<Rightarrow> bool"
  assumes occurs: "ofFaith actual"
    and intentional: "\<forall>x. ofFaith x \<longrightarrow> (\<exists>y. hasObject x y)"
    and assent: "\<forall>x y. ofFaith x \<longrightarrow> hasObject x y \<longrightarrow> believed y"
    and proper: "\<forall>y. believed y \<longrightarrow> \<not> seen y"
    and reflection: "seen habit"
  shows "(\<exists>y. hasObject actual y \<and> believed y \<and> \<not> seen y \<and> habit \<noteq> y) \<and> \<not> (\<forall>y. seen y)"
proof -
  obtain y where refers: "hasObject actual y" using occurs intentional by blast
  have belief: "believed y" using refers occurs assent by blast
  note scope = awareness_of_ones_own_faith_does_not_make_its_object_visible[where habit=habit and article=y and seen=seen and believed=believed, OF reflection belief proper]
  show ?thesis using scope belief refers proper by blast
qed

lemma the_sound_of_the_preaching_and_the_inward_faith_it_engenders_are_distinct_objects_of_apprehension:
  fixes spokenWord faith :: "'object"
    and audible heard inward :: "'object \<Rightarrow> bool"
    and occasions :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes voice: "audible spokenWord \<and> heard spokenWord"
    and preached: "occasions spokenWord faith"
    and heart: "inward faith"
    and scope: "\<forall>x. heard x \<longrightarrow> audible x"
    and unsounded: "\<not> audible faith"
  shows "(spokenWord \<noteq> faith \<and> \<not> heard faith) \<and> (\<exists>x. heard x \<and> occasions x faith) \<and> \<not> (\<forall>x y. heard x \<longrightarrow> occasions x y \<longrightarrow> heard y) \<and> inward faith"
  using assms by metis

lemma understanding_the_preachers_language_and_understanding_more_through_faith_do_not_impose_a_circle_of_temporal_priority:
  fixes graspOfWords assent deeperUnderstanding :: "nat"
  assumes language: "graspOfWords < assent"
    and growth: "assent < deeperUnderstanding"
  shows "(graspOfWords < deeperUnderstanding \<and> graspOfWords \<noteq> deeperUnderstanding) \<and> \<not> (assent < graspOfWords) \<and> \<not> (deeperUnderstanding < assent)"
using assms by arith

lemma ambroses_concomitance_of_faith_with_knowledge_does_not_of_itself_yield_the_priority_stated_in_the_scholastic_excerpt:
  fixes instruction mature :: "'stage"
    and faith knowledge prudent earlierFaith :: "'stage \<Rightarrow> bool"
  assumes believer: "faith instruction \<and> \<not> knowledge instruction"
    and maturity: "knowledge mature"
    and ambrose: "\<forall>t. knowledge t \<longrightarrow> faith t \<and> prudent t"
    and master: "\<forall>t. knowledge t \<longrightarrow> earlierFaith t"
  shows "(faith mature \<and> prudent mature \<and> earlierFaith mature) \<and> \<not> (\<forall>t. faith t \<longrightarrow> knowledge t) \<and> (\<exists>prior::'stage \<Rightarrow> bool. (\<forall>t. knowledge t \<longrightarrow> faith t \<and> prudent t) \<and> \<not> (\<forall>t. knowledge t \<longrightarrow> prior t))"
proof -
 have empty: "\<not> (\<forall>t. knowledge t \<longrightarrow> (\<lambda>_. False) t)" using maturity by auto
 have independence: "\<exists>prior::'stage \<Rightarrow> bool. (\<forall>t. knowledge t \<longrightarrow> faith t \<and> prudent t) \<and> \<not> (\<forall>t. knowledge t \<longrightarrow> prior t)"
   by (rule exI[where x="\<lambda>_. False"]) (use ambrose empty in blast)
 show ?thesis using believer maturity ambrose master independence by blast
qed

lemma seeing_god_with_a_purified_heart_requires_an_earlier_love_through_faith_without_requiring_prior_clear_vision:
  fixes now later :: "'stage"
    and sees clearlyFit :: "'stage \<Rightarrow> bool"
    and lovesByFaith :: "'stage \<Rightarrow> bool"
    and prior :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes presentLove: "lovesByFaith now"
    and presentLimit: "\<not> sees now"
    and promise: "sees later"
    and blessing: "\<forall>t. sees t \<longrightarrow> clearlyFit t"
    and cleansing: "\<forall>t. clearlyFit t \<longrightarrow> (\<exists>s. prior s t \<and> lovesByFaith s)"
  shows "(clearlyFit later \<and> (\<exists>s. prior s later \<and> lovesByFaith s)) \<and> (now \<noteq> later \<and> lovesByFaith now) \<and> \<not> (\<forall>t. lovesByFaith t \<longrightarrow> sees t)"
  using assms by metis

lemma the_faith_which_hopes_for_and_loves_its_object_can_include_some_understanding_before_either_full_knowledge_or_sight:
  fixes beloved :: "'object"
    and believes grasps fullyKnows sees hopesFor loves :: "'object \<Rightarrow> bool"
  assumes faith: "believes beloved"
    and meaning: "\<forall>x. believes x \<longrightarrow> grasps x"
    and notComplete: "\<not> fullyKnows beloved"
    and notVisible: "\<not> sees beloved"
    and response: "hopesFor beloved \<and> loves beloved"
  shows "(grasps beloved \<and> hopesFor beloved \<and> loves beloved) \<and> (\<not> fullyKnows beloved \<and> \<not> sees beloved) \<and> \<not> (\<forall>x. believes x \<longrightarrow> \<not> grasps x) \<and> \<not> (\<forall>x. loves x \<longrightarrow> sees x)"
proof -
 note partial = one_can_believe_with_partial_understanding_before_full_knowledge[where mystery=beloved and believed=believes and someGrasp=grasps and fullyKnown=fullyKnows, OF faith meaning notComplete]
 show ?thesis using partial notComplete notVisible response by blast
qed

end
