theory Lombard_Knowledge_And_Authorship_Arguments
  imports Lombard_Intrinsic_Properties_Arguments
begin

lemma foreknown_evil_exceeds_the_scope_of_predestined_goods:
  fixes fault :: "'object"
    and future knownAsFuture preparedGood good :: "'object \<Rightarrow> bool"
  assumes occurrence: "future fault"
    and evil: "\<not> good fault"
    and foresight: "\<forall>x. future x \<longrightarrow> knownAsFuture x"
    and preparation: "\<forall>x. preparedGood x \<longrightarrow> good x"
  shows "knownAsFuture fault \<and> \<not> preparedGood fault"
  using assms by metis

lemma a_created_thing_is_known_before_its_natural_existence:
  fixes work :: "'work"
    and aboutToMake knownBefore existsBefore :: "'work \<Rightarrow> bool"
  assumes planned: "aboutToMake work"
    and intelligence: "\<forall>x. aboutToMake x \<longrightarrow> knownBefore x"
    and novelty: "\<forall>x. aboutToMake x \<longrightarrow> \<not> existsBefore x"
  shows "knownBefore work \<and> \<not> existsBefore work"
  using assms by metis

lemma the_elect_can_be_present_to_knowledge_without_existing_in_the_divine_nature:
  fixes elect :: "'work"
    and aboutToMake knownBefore existsBefore ofDivineNature :: "'work \<Rightarrow> bool"
  assumes chosen: "aboutToMake elect"
    and intelligence: "\<forall>x. aboutToMake x \<longrightarrow> knownBefore x"
    and novelty: "\<forall>x. aboutToMake x \<longrightarrow> \<not> existsBefore x"
    and eternity: "\<forall>x. ofDivineNature x \<longrightarrow> existsBefore x"
  shows "knownBefore elect \<and> \<not> ofDivineNature elect"
proof -
  have before: "knownBefore elect \<and> \<not> existsBefore elect"
    by (rule a_created_thing_is_known_before_its_natural_existence[where work=elect and aboutToMake=aboutToMake and knownBefore=knownBefore and existsBefore=existsBefore, OF chosen intelligence novelty])
  show ?thesis using before eternity by blast
qed

lemma judgment_of_an_unapproved_fault_requires_knowledge_of_it:
  fixes fault :: "'act"
    and judged known approved :: "'act \<Rightarrow> bool"
  assumes sentence: "judged fault"
    and justice: "\<forall>x. judged x \<longrightarrow> known x"
    and disapproval: "\<not> approved fault"
  shows "known fault \<and> \<not> (\<forall>x. known x \<longrightarrow> approved x)"
  using assms by metis

lemma the_three_prepositions_share_the_extension_of_divine_authorship:
  fixes fromHim throughHim inHim authored :: "'thing \<Rightarrow> bool"
  assumes source: "\<forall>x. fromHim x \<longleftrightarrow> authored x"
    and instrument: "\<forall>x. throughHim x \<longleftrightarrow> authored x"
    and presence: "\<forall>x. inHim x \<longleftrightarrow> authored x"
  shows "\<forall>x. (fromHim x \<longleftrightarrow> throughHim x) \<and> (throughHim x \<longleftrightarrow> inHim x)"
  using assms by metis

lemma the_appropriation_of_a_preposition_does_not_exclude_the_other_persons_from_the_creative_work:
  fixes father son :: "'person"
    and work :: "'work"
    and fromPerson :: "'work \<Rightarrow> 'person \<Rightarrow> bool"
  assumes distinct: "son \<noteq> father"
    and creation: "fromPerson work father"
    and undivided: "\<forall>w. fromPerson w father \<longrightarrow> fromPerson w son"
  shows "\<not> (\<forall>p. fromPerson work p \<longrightarrow> p = father)"
  using assms by metis

lemma both_sides_of_the_precreation_question_are_answered_when_the_mode_of_being_is_qualified:
  fixes work :: "'work"
    and planned known natural :: "'work \<Rightarrow> bool"
    and presentToWisdom :: "'work \<Rightarrow> bool"
  assumes intention: "planned work"
    and art: "\<forall>w. planned w \<longrightarrow> known w"
    and before: "\<forall>w. planned w \<longrightarrow> \<not> natural w"
    and intentionalBeing: "\<forall>w. known w \<longleftrightarrow> presentToWisdom w"
  shows "(presentToWisdom work \<and> \<not> natural work) \<and> \<not> (\<forall>w. \<not> natural w \<longrightarrow> \<not> known w)"
proof -
 have prior: "known work \<and> \<not> natural work"
  by (rule a_created_thing_is_known_before_its_natural_existence[where work=work and aboutToMake=planned and knownBefore=known and existsBefore=natural, OF intention art before])
 show ?thesis using prior intentionalBeing by blast
qed

lemma divine_authorship_restricts_all_three_causal_expressions_without_restricting_knowledge:
  fixes fault :: "'thing"
    and inGod fromGod throughGod authored good known :: "'thing \<Rightarrow> bool"
  assumes sense: "\<forall>x. inGod x \<longrightarrow> fromGod x \<and> throughGod x"
    and fromAuthor: "\<forall>x. fromGod x \<longrightarrow> authored x"
    and throughAuthor: "\<forall>x. throughGod x \<longrightarrow> authored x"
    and goodness: "\<forall>x. authored x \<longrightarrow> good x"
    and evil: "\<not> good fault"
    and awareness: "known fault"
  shows "known fault \<and> \<not> authored fault \<and> \<not> fromGod fault \<and> \<not> throughGod fault \<and> \<not> inGod fault"
  using assms by blast

lemma persons_chosen_before_creation_can_have_goods_prepared_for_them_to_possess_later:
  fixes recipient :: "'person"
    and crown :: "'gift"
    and chosenBefore awaits existsBefore :: "'person \<Rightarrow> bool"
    and preparedFor possessedBefore :: "'gift \<Rightarrow> 'person \<Rightarrow> bool"
  assumes election: "chosenBefore recipient"
    and destined: "\<forall>p. chosenBefore p \<longrightarrow> awaits p"
    and promise: "\<forall>p. awaits p \<longrightarrow> preparedFor crown p"
    and unmade: "\<not> existsBefore recipient"
    and possession: "\<forall>g p. possessedBefore g p \<longrightarrow> existsBefore p"
  shows "(chosenBefore recipient \<and> preparedFor crown recipient \<and> \<not> possessedBefore crown recipient) \<and> \<not> (\<forall>g p. preparedFor g p \<longrightarrow> possessedBefore g p)"
  using assms by metis

lemma what_is_life_in_the_word_as_known_can_lack_natural_life_and_cannot_thereby_be_identified_with_the_creator:
  fixes work creator :: "'object"
    and planned knownBefore existedBefore livesByNature inLivingWisdom :: "'object \<Rightarrow> bool"
  assumes design: "planned work"
    and art: "\<forall>x. planned x \<longrightarrow> knownBefore x"
    and beforeCreation: "\<forall>x. planned x \<longrightarrow> \<not> existedBefore x"
    and eternal: "existedBefore creator"
    and lifeOfWisdom: "\<forall>x. knownBefore x \<longrightarrow> inLivingWisdom x"
    and inanimate: "\<not> livesByNature work"
  shows "(inLivingWisdom work \<and> \<not> livesByNature work) \<and> work \<noteq> creator \<and> \<not> (\<forall>x. inLivingWisdom x \<longrightarrow> x = creator)"
proof -
 have before: "knownBefore work \<and> \<not> existedBefore work"
   by (rule a_created_thing_is_known_before_its_natural_existence[where work=work and aboutToMake=planned and knownBefore=knownBefore and existsBefore=existedBefore, OF design art beforeCreation])
 show ?thesis using before lifeOfWisdom inanimate eternal by metis
qed

lemma augustines_earth_example_excludes_attaching_life_to_every_created_thing_in_its_own_nature:
  fixes earth :: "'object"
    and made inWisdom lifeItself livesByNature :: "'object \<Rightarrow> bool"
  assumes creation: "made earth"
    and sapiential: "\<forall>x. made x \<longrightarrow> inWisdom x"
    and stronger: "\<forall>x. lifeItself x \<longrightarrow> livesByNature x"
    and inanimate: "\<not> livesByNature earth"
  shows "(made earth \<and> inWisdom earth \<and> \<not> lifeItself earth) \<and> \<not> (\<forall>x. made x \<and> inWisdom x \<longrightarrow> lifeItself x)"
  using assms by metis

lemma the_created_ages_and_the_foreordained_day_are_known_as_future_before_their_arrival:
  fixes day :: "'event"
    and ordered certainFuture alreadyArrived knownAsFuture :: "'event \<Rightarrow> bool"
  assumes decree: "ordered day"
    and ordinance: "\<forall>e. ordered e \<longrightarrow> certainFuture e"
    and futureKnowledge: "\<forall>e. certainFuture e \<longrightarrow> knownAsFuture e"
    and stillFuture: "\<not> alreadyArrived day"
  shows "(knownAsFuture day \<and> \<not> alreadyArrived day) \<and> \<not> (\<forall>e. knownAsFuture e \<longrightarrow> alreadyArrived e)"
  using assms by blast

lemma the_beauty_of_the_field_can_remain_present_to_wisdom_after_it_has_passed_from_creaturely_sight:
  fixes field :: "'thing"
    and before during afterward :: "'stage"
    and occurs known :: "'thing \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes future: "\<not> occurs field before"
    and crop: "occurs field during"
    and past: "\<not> occurs field afterward"
    and foreseen: "known field before"
    and stable: "\<forall>x t u. known x t \<longrightarrow> known x u"
  shows "(known field before \<and> known field during \<and> known field afterward) \<and> (\<not> occurs field before \<and> occurs field during \<and> \<not> occurs field afterward) \<and> \<not> (\<forall>x t. known x t \<longrightarrow> occurs x t)"
  using assms by blast

lemma a_creatures_passage_into_existence_cannot_be_the_condition_for_the_creators_first_knowledge_of_it:
  fixes work :: "'work"
    and planned knownBefore existedBefore knownAfter existsAfter :: "'work \<Rightarrow> bool"
  assumes design: "planned work"
    and art: "\<forall>w. planned w \<longrightarrow> knownBefore w"
    and novelty: "\<forall>w. planned w \<longrightarrow> \<not> existedBefore w"
    and production: "existsAfter work"
    and constancy: "\<forall>w. knownBefore w \<longrightarrow> knownAfter w"
  shows "(\<not> existedBefore work \<and> existsAfter work) \<and> (knownBefore work \<and> knownAfter work) \<and> \<not> (\<forall>w. \<not> existedBefore w \<and> existsAfter w \<longrightarrow> \<not> knownBefore w)"
proof -
 have prior: "knownBefore work \<and> \<not> existedBefore work"
   by (rule a_created_thing_is_known_before_its_natural_existence[where work=work and aboutToMake=planned and knownBefore=knownBefore and existsBefore=existedBefore, OF design art novelty])
 show ?thesis using prior production constancy by blast
qed

lemma the_psalms_field_can_be_with_the_creator_without_being_something_the_creator_needs_from_the_worshipper:
  fixes field pillar :: "'thing"
    and withCreator withHuman neededByHuman neededByCreator :: "'thing \<Rightarrow> bool"
  assumes creation: "withCreator field"
    and selfSufficiency: "\<forall>x. withCreator x \<longrightarrow> \<not> neededByCreator x"
    and nearby: "withHuman pillar"
    and support: "neededByHuman pillar"
  shows "(withCreator field \<and> \<not> neededByCreator field) \<and> (withHuman pillar \<and> neededByHuman pillar) \<and> \<not> (\<forall>x. withCreator x \<longrightarrow> neededByCreator x)"
  using assms by blast

lemma the_two_referents_of_own_nature_leave_precreational_election_intact:
  fixes elect :: "'person"
    and planned presentBefore existsBefore sharesDivineNature createdLater :: "'person \<Rightarrow> bool"
  assumes election: "planned elect"
    and knowledge: "\<forall>x. planned x \<longrightarrow> presentBefore x"
    and novelty: "\<forall>x. planned x \<longrightarrow> \<not> existsBefore x"
    and eternity: "\<forall>x. sharesDivineNature x \<longrightarrow> existsBefore x"
    and fulfilment: "\<forall>x. planned x \<longrightarrow> createdLater x"
  shows "(presentBefore elect \<and> \<not> sharesDivineNature elect) \<and> (presentBefore elect \<and> \<not> existsBefore elect) \<and> createdLater elect"
proof -
 have divine: "presentBefore elect \<and> \<not> sharesDivineNature elect"
   by (rule the_elect_can_be_present_to_knowledge_without_existing_in_the_divine_nature[where elect=elect and aboutToMake=planned and knownBefore=presentBefore and existsBefore=existsBefore and ofDivineNature=sharesDivineNature, OF election knowledge novelty eternity])
 show ?thesis using divine election novelty fulfilment by blast
qed

lemma the_future_recipient_cannot_have_already_earned_the_gift_of_being_created:
  fixes recipient :: "'person"
    and planned known existed earnedBeing :: "'person \<Rightarrow> bool"
  assumes intention: "planned recipient"
    and foresight: "\<forall>x. planned x \<longrightarrow> known x"
    and novelty: "\<forall>x. planned x \<longrightarrow> \<not> existed x"
    and agent: "\<forall>x. earnedBeing x \<longrightarrow> existed x"
  shows "(known recipient \<and> \<not> existed recipient \<and> \<not> earnedBeing recipient) \<and> \<not> (\<forall>x. planned x \<longrightarrow> earnedBeing x)"
proof -
 have prior: "known recipient \<and> \<not> existed recipient"
   by (rule a_created_thing_is_known_before_its_natural_existence[where work=recipient and aboutToMake=planned and knownBefore=known and existsBefore=existed, OF intention foresight novelty])
 show ?thesis using prior agent intention by blast
qed

lemma the_verdict_of_nonrecognition_identifies_a_disapproved_person_already_known_to_the_judge:
  fixes hearer :: "'person"
    and toldUnknown judged known approved :: "'person \<Rightarrow> bool"
  assumes address: "toldUnknown hearer"
    and tribunal: "\<forall>x. toldUnknown x \<longrightarrow> judged x"
    and justice: "\<forall>x. judged x \<longrightarrow> known x"
    and reproof: "\<forall>x. toldUnknown x \<longrightarrow> \<not> approved x"
  shows "(toldUnknown hearer \<and> known hearer \<and> \<not> approved hearer) \<and> \<not> (\<forall>x. toldUnknown x \<longrightarrow> \<not> known x) \<and> \<not> (\<forall>x. known x \<longrightarrow> approved x)"
proof -
 have outcome: "known hearer \<and> \<not> (\<forall>x. known x \<longrightarrow> approved x)"
   by (rule judgment_of_an_unapproved_fault_requires_knowledge_of_it[where fault=hearer and judged=judged and known=known and approved=approved, OF tribunal[rule_format, OF address] justice reproof[rule_format, OF address]])
 show ?thesis using outcome address reproof by blast
qed

lemma the_pauline_texts_exclude_reading_creation_through_the_son_as_denial_of_creation_in_him:
  fixes work :: "'work"
    and created throughSon inSon :: "'work \<Rightarrow> bool"
  assumes creature: "created work"
    and corinthians: "\<forall>x. created x \<longrightarrow> throughSon x"
    and colossians: "\<forall>x. created x \<longrightarrow> inSon x"
  shows "(\<forall>x. created x \<longrightarrow> throughSon x \<and> inSon x) \<and> \<not> (\<forall>x. throughSon x \<longrightarrow> \<not> inSon x) \<and> \<not> (\<forall>x. inSon x \<longrightarrow> \<not> throughSon x)"
  using assms by blast

lemma an_agents_voluntary_fault_can_damage_a_created_nature_without_belonging_to_the_creators_works:
  fixes nature fault :: "'thing"
    and isNature isFault contributesDamage voluntary fromHim throughHim inHim authored :: "'thing \<Rightarrow> bool"
  assumes natural: "isNature nature"
    and faultCase: "isFault fault"
    and creation: "\<forall>x. isNature x \<longrightarrow> authored x"
    and faultOrigin: "\<forall>x. isFault x \<longrightarrow> contributesDamage x \<and> voluntary x"
    and restriction: "\<forall>x. authored x \<longrightarrow> \<not> isFault x"
    and origin: "\<forall>x. fromHim x \<longleftrightarrow> authored x"
    and agency: "\<forall>x. throughHim x \<longleftrightarrow> authored x"
    and presence: "\<forall>x. inHim x \<longleftrightarrow> authored x"
  shows "(fromHim nature \<and> throughHim nature \<and> inHim nature) \<and> (contributesDamage fault \<and> voluntary fault) \<and> (\<not> fromHim fault \<and> \<not> throughHim fault \<and> \<not> inHim fault)"
proof -
 have shared: "\<forall>x. (fromHim x \<longleftrightarrow> throughHim x) \<and> (throughHim x \<longleftrightarrow> inHim x)"
   by (rule the_three_prepositions_share_the_extension_of_divine_authorship[OF origin agency presence])
 show ?thesis using shared natural faultCase faultOrigin creation restriction origin by blast
qed

lemma a_builder_and_a_father_can_be_one_source_while_the_material_of_the_house_differs_from_him:
  fixes son house timber :: "'thing"
    and fromFather ofFather fromTimber madeByHuman externalMaterial :: "'thing \<Rightarrow> bool"
  assumes begotten: "ofFather son"
    and derivation: "\<forall>x. ofFather x \<longrightarrow> fromFather x"
    and building: "madeByHuman house"
    and craft: "\<forall>x. madeByHuman x \<longrightarrow> fromFather x"
    and material: "fromTimber house"
    and outside: "\<forall>x. fromTimber x \<longrightarrow> \<not> ofFather x"
    and wood: "externalMaterial timber"
  shows "(fromFather son \<and> ofFather son) \<and> (fromFather house \<and> \<not> ofFather house \<and> fromTimber house) \<and> son \<noteq> house \<and> (\<exists>x. externalMaterial x)"
  using assms by metis

lemma providence_in_the_sense_of_foresight_cannot_make_a_foreseen_fault_a_work_which_god_will_himself_perform:
  fixes fault :: "'object"
    and future knownAhead disposedForMaking godsWork providedAsForeseen :: "'object \<Rightarrow> bool"
  assumes occurs: "future fault"
    and foresight: "\<forall>x. future x \<longrightarrow> knownAhead x"
    and usage: "\<forall>x. knownAhead x \<longrightarrow> providedAsForeseen x"
    and disposition: "\<forall>x. disposedForMaking x \<longrightarrow> godsWork x"
    and privation: "\<not> godsWork fault"
  shows "providedAsForeseen fault \<and> \<not> disposedForMaking fault \<and> \<not> (\<forall>x. providedAsForeseen x \<longrightarrow> disposedForMaking x)"
  using assms by metis

lemma an_eternal_object_of_self_knowledge_lies_outside_foreknowledge_even_when_every_future_is_known:
  fixes god :: "'object"
    and known future foreknown :: "'object \<Rightarrow> bool"
  assumes self: "known god"
    and eternal: "\<not> future god"
    and range: "\<forall>x. foreknown x \<longrightarrow> future x"
    and allFutures: "\<forall>x. future x \<longrightarrow> foreknown x"
  shows "(known god \<and> \<not> foreknown god) \<and> \<not> (\<forall>x. known x \<longrightarrow> foreknown x) \<and> (\<forall>x. future x \<longleftrightarrow> foreknown x)"
  using assms by metis

lemma the_relative_names_creator_and_foreknower_have_different_essential_signification_in_the_masters_stated_comparison:
  fixes creator foreknower :: "'name"
    and relative signifiesEssence :: "'name \<Rightarrow> bool"
  assumes nameOfMaker: "relative creator \<and> \<not> signifiesEssence creator"
    and nameOfKnower: "relative foreknower \<and> signifiesEssence foreknower"
  shows "(relative creator \<and> relative foreknower \<and> creator \<noteq> foreknower) \<and> \<not> (\<forall>term. relative term \<longrightarrow> signifiesEssence term) \<and> \<not> (\<forall>term. relative term \<longrightarrow> \<not> signifiesEssence term)"
  using assms by metis

lemma the_absence_of_an_object_for_the_abstract_verbal_and_personal_forms_of_foreknowledge_does_not_remove_the_ever_knowing_subject:
  fixes god :: "'object"
    and known foreknown future :: "'object \<Rightarrow> bool"
    and hasForesight doesForeknow isForeknowing existsGod :: "bool"
  assumes self: "known god"
    and restriction: "\<forall>x. foreknown x \<longrightarrow> future x"
    and withoutFutures: "\<forall>x. \<not> future x"
    and subject: "known god \<longrightarrow> existsGod"
    and abstractForm: "hasForesight \<longrightarrow> (\<exists>x. foreknown x)"
    and verbalForm: "doesForeknow \<longrightarrow> (\<exists>x. foreknown x)"
    and personalForm: "isForeknowing \<longrightarrow> (\<exists>x. foreknown x)"
  shows "((\<exists>x. known x) \<and> existsGod) \<and> (\<not> hasForesight \<and> \<not> doesForeknow \<and> \<not> isForeknowing) \<and> \<not> (\<not> isForeknowing \<longrightarrow> \<not> existsGod)"
proof -
 note remaining = knowledge_can_remain_without_a_future_object[where god=god and known=known and foreknown=foreknown and future=future, OF self restriction withoutFutures]
 show ?thesis using remaining self subject abstractForm verbalForm personalForm by blast
qed

lemma the_operation_and_the_relation_supply_distinct_considerations_of_the_name_creator_in_aquinass_explanation_of_the_master:
  fixes creator foreknower :: "'name"
    and act relation :: "'aspect"
    and relative relationallyNamesEssence :: "'name \<Rightarrow> bool"
    and signifiesEssenceUnder :: "'name \<Rightarrow> 'aspect \<Rightarrow> bool"
  assumes maker: "relative creator \<and> \<not> relationallyNamesEssence creator"
    and knower: "relative foreknower \<and> relationallyNamesEssence foreknower"
    and explanation: "\<forall>t. signifiesEssenceUnder t relation \<longleftrightarrow> relationallyNamesEssence t"
    and operation: "signifiesEssenceUnder creator act"
  shows "(signifiesEssenceUnder creator act \<and> \<not> signifiesEssenceUnder creator relation \<and> act \<noteq> relation) \<and> (relative foreknower \<and> signifiesEssenceUnder foreknower relation) \<and> \<not> (\<forall>aspect. signifiesEssenceUnder creator aspect) \<and> \<not> (\<forall>t. relative t \<longrightarrow> relationallyNamesEssence t)"
proof -
 note reading = the_relative_names_creator_and_foreknower_have_different_essential_signification_in_the_masters_stated_comparison[where creator=creator and foreknower=foreknower and relative=relative and signifiesEssence=relationallyNamesEssence, OF maker knower]
 have negative: "\<not> signifiesEssenceUnder creator relation" using maker explanation by blast
 have positive: "signifiesEssenceUnder foreknower relation" using knower explanation by blast
 have distinct: "act \<noteq> relation" using operation negative by blast
 show ?thesis using reading operation positive distinct negative by blast
qed

lemma the_one_divine_knowledge_can_have_different_object_ranges_under_knowledge_foreknowledge_and_preparation:
  fixes god fault :: "'object"
    and known foreknown future prepared good :: "'object \<Rightarrow> bool"
  assumes self: "known god"
    and eternal: "\<not> future god"
    and occurs: "future fault"
    and evil: "\<not> good fault"
    and allFutures: "\<forall>x. future x \<longrightarrow> foreknown x"
    and range: "\<forall>x. foreknown x \<longrightarrow> future x"
    and prepares: "\<forall>x. prepared x \<longrightarrow> good x"
  shows "(known god \<and> \<not> foreknown god) \<and> (foreknown fault \<and> \<not> prepared fault) \<and> \<not> (\<forall>x. known x \<longleftrightarrow> foreknown x) \<and> \<not> (\<forall>x. foreknown x \<longleftrightarrow> prepared x)"
proof -
  note first = an_eternal_object_of_self_knowledge_lies_outside_foreknowledge_even_when_every_future_is_known[where god=god and known=known and foreknown=foreknown and future=future, OF self eternal range allFutures]
  note second = foreknown_evil_exceeds_the_scope_of_predestined_goods[where fault=fault and future=future and knownAsFuture=foreknown and preparedGood=prepared and good=good, OF occurs evil allFutures prepares]
  show ?thesis using first second by blast
qed

lemma the_two_descriptions_of_those_for_whom_gifts_are_prepared_retain_the_distinction_from_possession_at_election:
  fixes person :: "'person"
    and gift :: "'gift"
    and elected waits loves existsBefore :: "'person \<Rightarrow> bool"
    and prepared possessedThen :: "'gift \<Rightarrow> 'person \<Rightarrow> bool"
  assumes election: "elected person"
    and expectation: "\<forall>p. elected p \<longrightarrow> waits p"
    and charity: "loves person"
    and prophet: "\<forall>p. waits p \<longrightarrow> prepared gift p"
    and apostle: "\<forall>p. loves p \<longrightarrow> prepared gift p"
    and uncreated: "\<not> existsBefore person"
    and possession: "\<forall>g p. possessedThen g p \<longrightarrow> existsBefore p"
  shows "(waits person \<and> loves person \<and> prepared gift person \<and> \<not> possessedThen gift person) \<and> (\<forall>p. waits p \<or> loves p \<longrightarrow> prepared gift p) \<and> \<not> (\<forall>g p. prepared g p \<longrightarrow> possessedThen g p)"
proof -
  note prior = persons_chosen_before_creation_can_have_goods_prepared_for_them_to_possess_later[where recipient=person and crown=gift and chosenBefore=elected and awaits=waits and existsBefore=existsBefore and preparedFor=prepared and possessedBefore=possessedThen, OF election expectation prophet uncreated possession]
  show ?thesis using prior expectation election charity prophet apostle by blast
qed

lemma knowing_god_in_part_is_compatible_with_only_god_having_exhaustive_self_knowledge:
  fixes god creature :: "'knower"
    and received beyond :: "'truth"
    and aboutGod :: "'truth \<Rightarrow> bool"
    and knows :: "'knower \<Rightarrow> 'truth \<Rightarrow> bool"
    and comprehends :: "'knower \<Rightarrow> bool"
  assumes divine: "\<forall>t. aboutGod t \<longrightarrow> knows god t"
    and seen: "aboutGod received \<and> knows creature received"
    and limit: "aboutGod beyond \<and> \<not> knows creature beyond"
    and account: "\<forall>k. comprehends k \<longleftrightarrow> (\<forall>t. aboutGod t \<longrightarrow> knows k t)"
  shows "(comprehends god \<and> \<not> comprehends creature) \<and> (\<exists>t. aboutGod t \<and> knows creature t) \<and> god \<noteq> creature \<and> \<not> (\<forall>k. (\<exists>t. aboutGod t \<and> knows k t) \<longrightarrow> comprehends k)"
using assms by metis

lemma two_possible_orders_can_agree_in_the_knowing_subject_while_differing_in_the_application_of_the_foreknower_title:
  fixes actual emptyOrder :: "'order"
    and god work :: "'object"
    and known foreknown future :: "'order \<Rightarrow> 'object \<Rightarrow> bool"
    and existsGod :: "'order \<Rightarrow> bool"
    and foreknower :: "'order \<Rightarrow> bool"
  assumes self: "\<forall>w. known w god"
    and being: "\<forall>w. known w god \<longrightarrow> existsGod w"
    and restriction: "\<forall>w x. foreknown w x \<longrightarrow> future w x"
    and without: "\<forall>x. \<not> future emptyOrder x"
    and here: "foreknown actual work"
    and title: "\<forall>w. foreknower w \<longleftrightarrow> (\<exists>x. foreknown w x)"
  shows "(foreknower actual \<and> \<not> foreknower emptyOrder) \<and> (existsGod actual \<and> existsGod emptyOrder) \<and> \<not> (\<exists>w. \<not> existsGod w) \<and> \<not> (\<forall>w. \<not> foreknower w \<longrightarrow> \<not> existsGod w)"
proof -
  have selfEmpty: "known emptyOrder god" using self by blast
  have rangeEmpty: "\<forall>x. foreknown emptyOrder x \<longrightarrow> future emptyOrder x" using restriction by blast
  note prior = knowledge_can_remain_without_a_future_object[where god=god and known="known emptyOrder" and foreknown="foreknown emptyOrder" and future="future emptyOrder", OF selfEmpty rangeEmpty without]
  show ?thesis using prior title self being here by blast
qed

lemma in_the_supposed_absence_of_future_works_or_recipients_the_three_temporal_denominations_jointly_lack_objects:
  fixes god :: "'object"
    and known foreknown future disposed destined governed :: "'object \<Rightarrow> bool"
  assumes self: "known god"
    and without: "\<forall>x. \<not> future x"
    and foresees: "\<forall>x. foreknown x \<longrightarrow> future x"
    and toMake: "\<forall>x. disposed x \<longrightarrow> future x"
    and toSave: "\<forall>x. destined x \<longrightarrow> future x"
    and toGovern: "\<forall>x. governed x \<longrightarrow> future x"
  shows "(\<exists>x. known x) \<and> \<not> (\<exists>x. foreknown x) \<and> \<not> (\<exists>x. disposed x \<or> destined x \<or> governed x)"
proof -
  note prior = knowledge_can_remain_without_a_future_object[where god=god and known=known and foreknown=foreknown and future=future, OF self foresees without]
  show ?thesis using prior without toMake toSave toGovern by blast
qed

lemma unchanged_divine_wisdom_across_the_two_orders_is_consistent_with_a_difference_among_the_things_known_as_future:
  fixes actual emptyOrder :: "'order"
    and work :: "'object"
    and essence wisdom :: "'order \<Rightarrow> 'reality"
    and perfection :: "'reality \<Rightarrow> 'degree"
    and future foreknown :: "'order \<Rightarrow> 'object \<Rightarrow> bool"
  assumes simplicity: "\<forall>w. wisdom w = essence w"
    and unchanged: "essence actual = essence emptyOrder"
    and present: "foreknown actual work"
    and range: "\<forall>w x. foreknown w x \<longrightarrow> future w x"
    and without: "\<forall>x. \<not> future emptyOrder x"
  shows "(wisdom actual = wisdom emptyOrder \<and> perfection (wisdom actual) = perfection (wisdom emptyOrder)) \<and> (foreknown actual work \<and> \<not> foreknown emptyOrder work) \<and> \<not> (\<forall>w v. wisdom w = wisdom v \<longrightarrow> (\<forall>x. foreknown w x \<longleftrightarrow> foreknown v x))"
using assms by metis

lemma ambrosiasters_argument_from_the_creator_of_the_heavenly_and_earthly_things_does_not_require_a_scriptural_list_of_every_art:
  fixes heavenly earthly omitted :: "'object"
    and creature fromAuthor knownToAuthor taughtInWriting :: "'object \<Rightarrow> bool"
  assumes members: "creature heavenly \<and> creature earthly \<and> creature omitted"
    and creation: "\<forall>x. creature x \<longrightarrow> fromAuthor x"
    and authorship: "\<forall>x. fromAuthor x \<longrightarrow> knownToAuthor x"
    and silence: "\<not> taughtInWriting omitted"
  shows "(knownToAuthor heavenly \<and> knownToAuthor earthly) \<and> (\<forall>x. creature x \<longrightarrow> knownToAuthor x) \<and> \<not> (\<forall>x. knownToAuthor x \<longrightarrow> taughtInWriting x)"
using assms by blast

lemma the_present_good_of_justice_and_the_future_crown_can_have_one_eternal_election_as_their_ground:
  fixes recipient :: "'person"
    and justice crown :: "'gift"
    and chosen existed alreadyHoly :: "'person \<Rightarrow> bool"
    and planned realizedHere realizedLater :: "'gift \<Rightarrow> 'person \<Rightarrow> bool"
  assumes election: "chosen recipient"
    and before: "\<not> existed recipient"
    and earlier: "\<forall>p. alreadyHoly p \<longrightarrow> existed p"
    and gifts: "\<forall>p. chosen p \<longrightarrow> planned justice p \<and> planned crown p"
    and now: "realizedHere justice recipient"
    and later: "realizedLater crown recipient \<and> \<not> realizedHere crown recipient"
  shows "(planned justice recipient \<and> planned crown recipient \<and> justice \<noteq> crown) \<and> (realizedHere justice recipient \<and> realizedLater crown recipient) \<and> \<not> (\<forall>p. chosen p \<longrightarrow> alreadyHoly p)"
using assms by metis

lemma the_identity_of_divine_knowledge_with_essence_does_not_transfer_the_known_object_to_the_order_of_consubstantial_things:
  fixes person :: "'object"
    and knowing essence :: "'reality"
    and planned existed divine :: "'object \<Rightarrow> bool"
    and present :: "'reality \<Rightarrow> 'object \<Rightarrow> bool"
  assumes identity: "knowing = essence"
    and chosen: "planned person"
    and intelligence: "\<forall>x. planned x \<longrightarrow> present knowing x"
    and later: "\<forall>x. planned x \<longrightarrow> \<not> existed x"
    and eternal: "\<forall>x. divine x \<longrightarrow> existed x"
  shows "(present knowing person \<and> present essence person \<and> \<not> divine person) \<and> \<not> (\<forall>x. present essence x \<longrightarrow> divine x)"
proof -
  note p = the_elect_can_be_present_to_knowledge_without_existing_in_the_divine_nature[where elect=person and aboutToMake=planned and knownBefore="present knowing" and existsBefore=existed and ofDivineNature=divine, OF chosen intelligence later eternal]
  show ?thesis using p identity by auto
qed

lemma a_promise_can_include_the_recipients_own_existence_as_well_as_a_good_to_be_given_to_that_recipient:
  fixes person :: "'person"
    and gift :: "'gift"
    and promisedPerson known existed earned born :: "'person \<Rightarrow> bool"
    and promisedGift given :: "'gift \<Rightarrow> 'person \<Rightarrow> bool"
  assumes promise: "promisedPerson person"
    and willGive: "promisedGift gift person"
    and foresees: "\<forall>x. promisedPerson x \<longrightarrow> known x"
    and futureBirth: "\<forall>x. promisedPerson x \<longrightarrow> \<not> existed x"
    and agent: "\<forall>x. earned x \<longrightarrow> existed x"
    and creates: "\<forall>x. promisedPerson x \<longrightarrow> born x"
    and fulfils: "\<forall>g x. promisedGift g x \<longrightarrow> born x \<longrightarrow> given g x"
  shows "(known person \<and> \<not> existed person \<and> \<not> earned person) \<and> (born person \<and> given gift person) \<and> \<not> (\<forall>g x. promisedGift g x \<longrightarrow> existed x)"
proof -
  note p = the_future_recipient_cannot_have_already_earned_the_gift_of_being_created[where recipient=person and planned=promisedPerson and known=known and existed=existed and earnedBeing=earned, OF promise foresees futureBirth agent]
  show ?thesis using p creates fulfils promise willGive by blast
qed

lemma the_sinners_forgetfulness_of_god_is_compatible_with_the_judges_knowledge_of_the_hidden_fault:
  fixes sinner :: "'person"
    and fault :: "'act"
    and fillsMemory :: "'act \<Rightarrow> 'person \<Rightarrow> bool"
    and remembersGod :: "'person \<Rightarrow> bool"
    and judged known approved :: "'act \<Rightarrow> bool"
  assumes image: "fillsMemory fault sinner"
    and darkness: "\<forall>a p. fillsMemory a p \<longrightarrow> \<not> remembersGod p"
    and sentence: "judged fault"
    and justice: "\<forall>a. judged a \<longrightarrow> known a"
    and prohibited: "\<not> approved fault"
  shows "(\<not> remembersGod sinner \<and> known fault \<and> \<not> approved fault) \<and> \<not> (\<forall>a p. fillsMemory a p \<longrightarrow> \<not> known a)"
proof -
  note p = judgment_of_an_unapproved_fault_requires_knowledge_of_it[where fault=fault and judged=judged and known=known and approved=approved, OF sentence justice prohibited]
  show ?thesis using p darkness image prohibited by blast
qed

lemma the_three_groups_in_cassiodoruss_reading_of_east_west_and_desert_mountains_can_all_be_known_to_the_judge:
  fixes teacher :: "'person"
    and east west desert present known approved :: "'person \<Rightarrow> bool"
  assumes orient: "\<forall>p. east p \<longrightarrow> present p"
    and occident: "\<forall>p. west p \<longrightarrow> present p"
    and mountain: "\<forall>p. desert p \<longrightarrow> present p"
    and judge: "\<forall>p. present p \<longrightarrow> known p"
    and falseTeaching: "desert teacher"
    and disapproval: "\<not> approved teacher"
  shows "(\<forall>p. east p \<or> west p \<or> desert p \<longrightarrow> known p) \<and> (known teacher \<and> \<not> approved teacher) \<and> \<not> (\<forall>p. present p \<longrightarrow> approved p)"
using assms by blast

lemma cassiodoruss_two_readings_of_hidden_things_allow_both_a_disapproved_fault_and_a_good_reserved_for_the_faithful:
  fixes fault gift :: "'object"
    and hidden known forbidden benefit approved received grateful :: "'object \<Rightarrow> bool"
  assumes negative: "hidden fault \<and> forbidden fault"
    and positive: "hidden gift \<and> benefit gift"
    and discerned: "\<forall>x. forbidden x \<longrightarrow> known x \<and> \<not> approved x"
    and good: "\<forall>x. benefit x \<longrightarrow> approved x"
    and bestowed: "received gift"
    and ingratitude: "\<not> grateful gift"
  shows "(hidden fault \<and> known fault \<and> \<not> approved fault) \<and> (hidden gift \<and> approved gift \<and> received gift \<and> \<not> grateful gift) \<and> \<not> (\<forall>x. hidden x \<longrightarrow> approved x) \<and> \<not> (\<forall>x. hidden x \<longrightarrow> \<not> approved x)"
using assms by blast

lemma the_pauline_warning_about_disregarding_the_lords_command_does_not_condemn_every_believer_without_a_clear_vision_of_the_divine_nature:
  fixes believer dissenter :: "'person"
    and faith sees disregards condemnedForDisregard :: "'person \<Rightarrow> bool"
  assumes trust: "faith believer"
    and incomplete: "\<not> sees believer"
    and listens: "\<not> disregards believer"
    and offence: "disregards dissenter"
    and criterion: "\<forall>p. condemnedForDisregard p \<longleftrightarrow> disregards p"
  shows "(faith believer \<and> \<not> sees believer \<and> \<not> condemnedForDisregard believer) \<and> condemnedForDisregard dissenter \<and> \<not> (\<forall>p. \<not> sees p \<longrightarrow> condemnedForDisregard p)"
using assms by blast

lemma the_dependence_of_the_living_being_in_acts_leaves_no_support_for_making_a_human_artifact_the_source_of_divine_life:
  fixes person image :: "'thing"
    and fromGod throughGod inGod authored givesGodLife :: "'thing \<Rightarrow> bool"
    and makes :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes life: "fromGod person"
    and source: "\<forall>x. fromGod x \<longleftrightarrow> authored x"
    and agency: "\<forall>x. throughGod x \<longleftrightarrow> authored x"
    and presence: "\<forall>x. inGod x \<longleftrightarrow> authored x"
    and artifact: "makes person image"
    and underived: "\<forall>x. \<not> givesGodLife x"
  shows "(throughGod person \<and> inGod person) \<and> (makes person image \<and> \<not> givesGodLife image) \<and> \<not> (\<forall>p x. inGod p \<longrightarrow> makes p x \<longrightarrow> givesGodLife x)"
proof -
  note p = the_three_prepositions_share_the_extension_of_divine_authorship[where fromHim=fromGod and throughHim=throughGod and inHim=inGod and authored=authored, OF source agency presence]
  show ?thesis using p life artifact underived by blast
qed

lemma the_house_and_the_fault_witness_two_different_failures_of_converse_in_the_summary_of_divine_causation_and_knowledge:
  fixes house fault :: "'object"
    and fromGod ofSubstance made known :: "'object \<Rightarrow> bool"
  assumes building: "made house"
    and maker: "\<forall>x. made x \<longrightarrow> fromGod x"
    and other: "\<forall>x. made x \<longrightarrow> \<not> ofSubstance x"
    and generation: "\<forall>x. ofSubstance x \<longrightarrow> fromGod x"
    and knowledge: "\<forall>x. fromGod x \<longrightarrow> known x"
    and evil: "known fault \<and> \<not> fromGod fault"
  shows "(\<forall>x. ofSubstance x \<longrightarrow> known x) \<and> (\<exists>x. fromGod x \<and> \<not> ofSubstance x) \<and> (known fault \<and> \<not> fromGod fault) \<and> \<not> (\<forall>x. known x \<longrightarrow> fromGod x)"
proof -
  note p = from_god_is_wider_than_of_his_substance[where heavens=house and fromGod=fromGod and ofSubstance=ofSubstance and made=made, OF building maker other generation]
  show ?thesis using p knowledge evil by blast
qed

lemma the_three_personal_appropriations_leave_the_single_recipient_of_the_apostolic_doxology_undivided:
  fixes origin through finalWord :: "'word"
    and father son spirit :: "'person"
    and god :: "'deity"
    and refers :: "'word \<Rightarrow> 'person"
    and deityOf :: "'person \<Rightarrow> 'deity"
  assumes first: "refers origin = father"
    and second: "refers through = son"
    and third: "refers finalWord = spirit"
    and different: "father \<noteq> son"
    and common: "\<forall>p. deityOf p = god"
  shows "(refers origin \<noteq> refers through \<and> refers finalWord = spirit) \<and> (deityOf (refers origin) = deityOf (refers through) \<and> deityOf (refers through) = deityOf (refers finalWord)) \<and> \<not> (\<exists>x y. deityOf (refers x) \<noteq> deityOf (refers y))"
using assms by metis

end
