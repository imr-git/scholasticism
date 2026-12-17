theory Lombard_Creation_And_Impeccability_Arguments
  imports Lombard_Adoration_And_Natural_Sonship_Arguments
begin

lemma the_word_through_whom_every_creature_is_made_is_not_one_of_his_creatures:
  fixes word :: "'being"
    and created divine :: "'being \<Rightarrow> bool"
    and makes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes throughWord: "\<forall>x. created x \<longrightarrow> makes word x"
    and noSelf: "\<forall>x. \<not> makes x x"
    and division: "\<forall>x. created x \<or> divine x"
  shows "\<not> created word \<and> divine word"
  using assms by metis

lemma the_man_who_begins_according_to_humanity_can_preexist_according_to_person:
  fixes prior incarnation :: "'time"
    and personExists humanExists :: "'time \<Rightarrow> bool"
  assumes eternal: "\<forall>t. personExists t"
    and notYet: "\<not> humanExists prior"
    and inTime: "humanExists incarnation"
  shows "(personExists prior \<and> \<not> humanExists prior) \<and> (personExists incarnation \<and> humanExists incarnation) \<and> \<not> (\<forall>t. personExists t \<longrightarrow> humanExists t)"
  using assms by metis

lemma an_alternative_lineage_does_not_undo_the_fittingness_of_restoring_adams_own_line:
  fixes chosen other :: "'nature"
    and inAdam assumable actual :: "'nature \<Rightarrow> bool"
  assumes ancestry: "inAdam chosen"
    and outside: "\<not> inAdam other"
    and possible: "assumable other"
    and selection: "actual chosen"
    and actualLine: "\<forall>n. actual n \<longrightarrow> inAdam n"
  shows "(actual chosen \<and> inAdam chosen) \<and> (\<exists>n. assumable n \<and> \<not> actual n)"
  using assms by metis

lemma the_confirmed_angels_refute_the_inference_from_freedom_to_peccability_in_christ:
  fixes angel christ :: "'agent"
    and confirmed willing free canSin :: "'agent \<Rightarrow> bool"
  assumes grace: "confirmed angel"
    and voluntary: "willing angel"
    and liberty: "\<forall>a. willing a \<longrightarrow> free a"
    and stability: "\<forall>a. confirmed a \<longrightarrow> \<not> canSin a"
    and fullness: "confirmed christ"
    and humanWill: "willing christ"
  shows "(free christ \<and> \<not> canSin christ) \<and> \<not> (\<forall>p. free p \<longrightarrow> canSin p)"
proof -
  have angelCase: "free angel \<and> \<not> (\<forall>p. free p \<longrightarrow> canSin p)"
    by (rule confirmed_liberty_outlasts_the_possibility_of_sin[where a=angel and confirmed=confirmed and willing=willing and free=free and canSin=canSin, OF grace voluntary liberty stability])
  show ?thesis using angelCase fullness humanWill liberty stability by blast
qed

lemma a_verse_distributed_between_head_and_members_does_not_ascribe_peccability_to_christ:
  fixes head member :: "'person"
    and canTransgress hasTransgressed :: "'person \<Rightarrow> bool"
  assumes innocence: "\<not> hasTransgressed head"
    and gift: "\<not> canTransgress head"
    and capacity: "canTransgress member"
  shows "(\<exists>x. \<not> hasTransgressed x) \<and> (\<exists>x. canTransgress x) \<and> head \<noteq> member"
  using assms by metis

lemma birth_from_a_woman_supplies_a_second_sign_in_augustines_argument_of_fittingness:
  fixes male female :: "'sex"
    and assumption birth :: "'sign"
    and displays :: "'sign \<Rightarrow> 'sex"
  assumes distinct: "male \<noteq> female"
    and assumed: "displays assumption = male"
    and mother: "displays birth = female"
  shows "assumption \<noteq> birth \<and> (\<exists>x y. displays x = male \<and> displays y = female)"
  using assms by metis

lemma a_person_named_as_the_child_can_create_the_stars_without_the_human_nature_existing_at_the_creation:
  fixes word child :: "'person"
    and creation incarnation :: "'time"
    and createsStars :: "'person \<Rightarrow> bool"
    and personExists humanExists :: "'time \<Rightarrow> bool"
    and exercisesHumanPower :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes same: "child = word"
    and creator: "createsStars word"
    and eternal: "\<forall>t. personExists t"
    and notYet: "\<not> humanExists creation"
    and assumed: "humanExists incarnation"
    and requiresNature: "\<forall>p t. exercisesHumanPower p t \<longrightarrow> humanExists t"
  shows "createsStars child \<and> (personExists creation \<and> \<not> exercisesHumanPower child creation) \<and> (personExists incarnation \<and> humanExists incarnation)"
proof -
 have times: "(personExists creation \<and> \<not> humanExists creation) \<and> (personExists incarnation \<and> humanExists incarnation) \<and> \<not> (\<forall>t. personExists t \<longrightarrow> humanExists t)"
   by (rule the_man_who_begins_according_to_humanity_can_preexist_according_to_person[where prior=creation and incarnation=incarnation and personExists=personExists and humanExists=humanExists, OF eternal notYet assumed])
 show ?thesis using times same creator requiresNature by auto
qed

lemma the_chain_from_possible_sin_through_condemnation_to_possible_nondivinity_excludes_its_first_term_for_the_divine_person:
  fixes sins condemned divinePerson :: "'order \<Rightarrow> bool"
  assumes exposure: "\<forall>w. sins w \<longrightarrow> (\<exists>v. condemned v)"
    and condemnation: "\<forall>v. condemned v \<longrightarrow> \<not> divinePerson v"
    and essential: "\<forall>v. divinePerson v"
  shows "((\<exists>w. sins w) \<longrightarrow> (\<exists>v. \<not> divinePerson v)) \<and> \<not> (\<exists>w. condemned w) \<and> \<not> (\<exists>w. sins w)"
  using assms by blast

lemma the_reported_possibility_of_a_female_assumption_is_compatible_with_the_two_signs_in_the_actual_incarnation:
  fixes actual :: "'order"
    and male female :: "'sex"
    and assumption birth :: "'sign"
    and assumedSex :: "'order \<Rightarrow> 'sex"
    and displays :: "'sign \<Rightarrow> 'sex"
  assumes distinct: "male \<noteq> female"
    and history: "assumedSex actual = male"
    and alternative: "\<exists>w. assumedSex w = female"
    and signOfAssumption: "displays assumption = assumedSex actual"
    and mother: "displays birth = female"
  shows "(\<exists>w. w \<noteq> actual \<and> assumedSex w = female) \<and> assumption \<noteq> birth \<and> (\<forall>s. (s = male \<or> s = female) \<longrightarrow> (\<exists>x. displays x = s))"
proof -
  obtain w where alternative_w: "assumedSex w = female" using alternative by blast
  have different: "w \<noteq> actual" using history alternative_w distinct by auto
  have first: "displays assumption = male" using signOfAssumption history by simp
  have signs: "assumption \<noteq> birth \<and> (\<exists>x y. displays x = male \<and> displays y = female)"
    by (rule birth_from_a_woman_supplies_a_second_sign_in_augustines_argument_of_fittingness[where male=male and female=female and assumption=assumption and birth=birth and displays=displays, OF distinct first mother])
  show ?thesis using different alternative_w signs by metis
qed

lemma the_lord_of_glory_can_be_crucified_in_flesh_and_the_man_can_judge_by_divine_authority:
  fixes son :: "'person"
    and human divine :: "'nature"
    and crucifiedBy judgesBy :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and lordOfGlory man :: "'person \<Rightarrow> bool"
  assumes one: "lordOfGlory son \<and> man son"
    and passion: "crucifiedBy son human"
    and judicialPower: "judgesBy son divine"
    and apart: "human \<noteq> divine"
    and flesh: "\<forall>n. crucifiedBy son n \<longrightarrow> n = human"
    and authority: "\<forall>n. judgesBy son n \<longrightarrow> n = divine"
  shows "(\<exists>p. lordOfGlory p \<and> man p \<and> crucifiedBy p human \<and> judgesBy p divine) \<and> \<not> crucifiedBy son divine \<and> \<not> judgesBy son human"
  using assms by metis

lemma the_human_qualification_can_be_understood_in_a_shorter_utterance_without_expanding_its_intended_scope:
  fixes human divine :: "'respect"
    and explicitlyStated understood :: "'respect \<Rightarrow> bool"
  assumes qualification: "\<forall>r. explicitlyStated r \<longleftrightarrow> r = human"
    and ellipsis: "\<forall>r. understood r \<longleftrightarrow> explicitlyStated r"
    and distinct: "divine \<noteq> human"
  shows "understood human \<and> (\<forall>r. understood r \<longleftrightarrow> r = human) \<and> \<not> understood divine"
  using assms by blast

lemma the_gospel_commission_and_the_subjection_to_vanity_give_distinct_tests_in_ambroses_argument_against_a_created_son:
  fixes son :: "'being"
    and commissionScope hearer paulineCreation vanity deliverer :: "'being \<Rightarrow> bool"
    and humanityMade :: "bool"
  assumes universal: "\<forall>p. commissionScope p \<longrightarrow> hearer p"
    and sender: "\<not> hearer son"
    and flesh: "humanityMade"
    and subjection: "\<forall>p. paulineCreation p \<longrightarrow> vanity p"
    and frees: "deliverer son"
    and free: "\<forall>p. deliverer p \<longrightarrow> \<not> vanity p"
  shows "(\<not> commissionScope son \<and> humanityMade) \<and> (deliverer son \<and> \<not> vanity son \<and> \<not> paulineCreation son)"
proof -
 note first = commissioned_audience_does_not_include_its_divine_sender[where christ=son and creatureInScope=commissionScope and hearer=hearer and humanityMade=humanityMade, OF _ sender flesh]
 have noAudience: "\<not> commissionScope son \<and> humanityMade" using first universal by blast
 show ?thesis using noAudience subjection frees free by blast
qed

lemma assuming_a_created_humanity_does_not_place_a_created_component_in_the_simple_divinity:
  fixes word humanity :: "'being"
    and takesHumanity inDivineNature :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and created composite :: "'being \<Rightarrow> bool"
  assumes uptake: "takesHumanity word humanity"
    and flesh: "created humanity"
    and mixture: "\<forall>p x. inDivineNature p x \<longrightarrow> created x \<longrightarrow> composite p"
    and simple: "\<not> composite word"
  shows "(\<exists>x. takesHumanity word x \<and> created x) \<and> \<not> (\<exists>x. inDivineNature word x \<and> created x) \<and> \<not> (\<forall>x. takesHumanity word x \<longrightarrow> inDivineNature word x)"
  using assms by blast

lemma a_predicate_true_through_the_assumed_humanity_does_not_class_the_divine_subject_as_a_nondivine_thing:
  fixes word humanity :: "'being"
    and takesHumanity :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and created divine :: "'being \<Rightarrow> bool"
    and makes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes uptake: "takesHumanity word humanity"
    and humanMade: "created humanity"
    and throughWord: "\<forall>x. created x \<longrightarrow> makes word x"
    and noSelf: "\<forall>x. \<not> makes x x"
    and division: "\<forall>x. created x \<or> divine x"
    and distinction: "\<forall>x. created x \<longrightarrow> \<not> divine x"
  shows "(divine word \<and> \<not> created word) \<and> (\<exists>x. takesHumanity word x \<and> created x \<and> \<not> divine x) \<and> \<not> (\<forall>p n. takesHumanity p n \<longrightarrow> \<not> divine n \<longrightarrow> \<not> divine p)"
proof -
 note person = the_word_through_whom_every_creature_is_made_is_not_one_of_his_creatures[where word=word and created=created and divine=divine and makes=makes, OF throughWord noSelf division]
 show ?thesis using person uptake humanMade distinction by blast
qed

lemma the_sending_of_his_own_son_the_birth_from_a_woman_and_subjection_to_the_law_have_one_bearer_and_different_grounds:
  fixes sent maternal legal :: "'person"
    and eternalSon assumedFlesh observesLaw :: "'person \<Rightarrow> bool"
    and samePersonFromFather :: "'person \<Rightarrow> bool"
  assumes sonship: "eternalSon sent \<and> samePersonFromFather sent"
    and woman: "assumedFlesh maternal"
    and underLaw: "observesLaw legal"
    and oneBirth: "maternal = sent"
    and oneCommission: "legal = sent"
  shows "(\<exists>p. eternalSon p \<and> samePersonFromFather p \<and> assumedFlesh p \<and> observesLaw p) \<and> maternal = legal"
  using assms by auto

lemma firstborn_and_only_begotten_use_the_absence_of_a_predecessor_and_a_successor_in_the_same_divine_generation:
  fixes son :: "'person"
    and offspring :: "'person \<Rightarrow> bool"
    and precedes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes proper: "offspring son"
    and first: "\<forall>p. offspring p \<longrightarrow> \<not> precedes p son"
    and last: "\<forall>p. offspring p \<longrightarrow> \<not> precedes son p"
    and compared: "\<forall>p. offspring p \<longrightarrow> p = son \<or> precedes p son \<or> precedes son p"
  shows "(\<exists>p. offspring p) \<and> (\<forall>p. offspring p \<longrightarrow> p = son)"
  using assms by blast

lemma the_word_who_does_not_enter_the_class_of_created_things_can_begin_to_exist_according_to_his_flesh:
  fixes word :: "'being"
    and prior birth :: "'time"
    and created divine :: "'being \<Rightarrow> bool"
    and makes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and personExists fleshExists :: "'time \<Rightarrow> bool"
  assumes throughWord: "\<forall>x. created x \<longrightarrow> makes word x"
    and noSelf: "\<forall>x. \<not> makes x x"
    and division: "\<forall>x. created x \<or> divine x"
    and eternal: "\<forall>t. personExists t"
    and beforeFlesh: "\<not> fleshExists prior"
    and incarnation: "fleshExists birth"
  shows "(divine word \<and> \<not> created word) \<and> (personExists prior \<and> \<not> fleshExists prior) \<and> (personExists birth \<and> fleshExists birth) \<and> \<not> (\<forall>t. personExists t \<longrightarrow> fleshExists t)"
proof -
 note origin = the_word_through_whom_every_creature_is_made_is_not_one_of_his_creatures[where word=word and created=created and divine=divine and makes=makes, OF throughWord noSelf division]
 note times = the_man_who_begins_according_to_humanity_can_preexist_according_to_person[where prior=prior and incarnation=birth and personExists=personExists and humanExists=fleshExists, OF eternal beforeFlesh incarnation]
 show ?thesis using origin times by blast
qed

lemma universal_agency_for_each_person_excludes_dividing_the_created_effects_between_father_and_son:
  fixes father son :: "'being"
    and created :: "'being \<Rightarrow> bool"
    and makes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes paternal: "\<forall>x. created x \<longrightarrow> makes father x"
    and filial: "\<forall>x. created x \<longrightarrow> makes son x"
    and effects: "\<forall>p x. makes p x \<longrightarrow> created x"
    and irreflexive: "\<forall>p. \<not> makes p p"
  shows "(\<forall>x. makes father x \<longleftrightarrow> makes son x) \<and> \<not> (\<exists>x. created x \<and> makes father x \<and> \<not> makes son x) \<and> \<not> makes father son"
  using assms by metis

lemma the_word_who_sustains_each_existing_temporal_thing_cannot_be_absent_at_a_time_occupied_by_such_a_thing:
  fixes earlier birth :: "'time"
    and witness :: "'thing"
    and presentAt sustainedAt :: "'thing \<Rightarrow> 'time \<Rightarrow> bool"
    and wordExists fleshExists :: "'time \<Rightarrow> bool"
  assumes earlierThing: "presentAt witness earlier"
    and sustaining: "\<forall>x t. presentAt x t \<longrightarrow> sustainedAt x t"
    and agency: "\<forall>x t. sustainedAt x t \<longrightarrow> wordExists t"
    and beforeFlesh: "\<not> fleshExists earlier"
    and birthInTime: "fleshExists birth"
  shows "(wordExists earlier \<and> \<not> fleshExists earlier \<and> fleshExists birth) \<and> \<not> (\<exists>t. (\<exists>x. presentAt x t) \<and> \<not> wordExists t) \<and> \<not> (\<forall>t. wordExists t \<longrightarrow> fleshExists t)"
  using assms by metis

end
