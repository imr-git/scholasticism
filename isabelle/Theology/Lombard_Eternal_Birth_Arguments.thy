theory Lombard_Eternal_Birth_Arguments
  imports Lombard_Simplicity_Arguments
begin

lemma the_fathers_ever_present_wisdom_excludes_a_time_without_the_son:
  fixes wise sonPresent :: "'time \<Rightarrow> bool"
  assumes alwaysWise: "\<forall>t. wise t"
    and withoutSon: "\<forall>t. \<not> sonPresent t \<longrightarrow> \<not> wise t"
  shows "\<not> (\<exists>t. \<not> sonPresent t)"
  using assms by metis

lemma acquiring_fatherhood_would_violate_the_proposed_immutability:
  fixes prior later :: "'time"
    and fatherAt :: "'time \<Rightarrow> bool"
  assumes abiding: "\<forall>t u. fatherAt t \<longleftrightarrow> fatherAt u"
    and nowFather: "fatherAt later"
  shows "\<not> (\<not> fatherAt prior \<and> fatherAt later)"
  using assms by metis

lemma knowing_that_the_son_is_begotten_need_not_comprehend_how:
  fixes believer :: "'person"
    and knowsBirth comprehendsMode :: "'person \<Rightarrow> bool"
  assumes faith: "knowsBirth believer"
    and mystery: "\<not> comprehendsMode believer"
  shows "\<not> (\<forall>p. knowsBirth p \<longrightarrow> comprehendsMode p)"
  using assms by metis

lemma better_expression_does_not_entail_falsity_of_the_other_formula:
  fixes alwaysBorn beforeTime :: "'formula"
    and trueReading :: "'formula \<Rightarrow> bool"
    and clearer :: "'formula \<Rightarrow> 'formula \<Rightarrow> bool"
  assumes trueOne: "trueReading alwaysBorn"
    and trueTwo: "trueReading beforeTime"
    and preference: "clearer alwaysBorn beforeTime"
  shows "(\<exists>a b. trueReading a \<and> trueReading b \<and> clearer a b) \<and> \<not> (\<forall>a b. clearer a b \<longrightarrow> \<not> trueReading b)"
  using assms by metis

lemma coincident_being_and_birth_exclude_either_temporal_gap:
  fixes sonExists born :: "'time \<Rightarrow> bool"
  assumes together: "\<forall>t. sonExists t \<longleftrightarrow> born t"
  shows "\<not> (\<exists>t. sonExists t \<and> \<not> born t) \<and> \<not> (\<exists>t. born t \<and> \<not> sonExists t)"
  using assms by metis

lemma eternity_of_a_begotten_son_excludes_identifying_eternity_with_being_unbegotten:
  fixes son :: "'person"
    and everlasting born unbegotten :: "'person \<Rightarrow> bool"
  assumes coeternity: "everlasting son"
    and birth: "born son"
    and opposition: "\<forall>p. unbegotten p \<longrightarrow> \<not> born p"
  shows "\<not> (\<forall>p. everlasting p \<longrightarrow> unbegotten p)"
  using assms by metis

lemma ambroses_argument_from_the_peace_beyond_understanding_leaves_room_for_faith_in_the_generation:
  fixes believer :: "'believer"
    and knowsBirth graspsPeace graspsGeneration :: "'believer \<Rightarrow> bool"
  assumes testimony: "knowsBirth believer"
    and peace: "\<not> graspsPeace believer"
    and order: "\<forall>p. graspsGeneration p \<longrightarrow> graspsPeace p"
  shows "(knowsBirth believer \<and> \<not> graspsGeneration believer) \<and> \<not> (\<forall>p. knowsBirth p \<longrightarrow> graspsGeneration p)"
proof -
 have limitation: "\<not> graspsGeneration believer" using peace order by blast
 have distinction: "\<not> (\<forall>p. knowsBirth p \<longrightarrow> graspsGeneration p)"
  by (rule knowing_that_the_son_is_begotten_need_not_comprehend_how[where believer=believer and knowsBirth=knowsBirth and comprehendsMode=graspsGeneration, OF testimony limitation])
 show ?thesis using testimony limitation distinction by blast
qed

lemma life_received_from_the_living_father_preserves_the_nature_of_life_and_excludes_origin_from_nothing:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and livesFrom birthFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and fromNothing hasLifeInHimself :: "'person \<Rightarrow> bool"
  assumes gift: "livesFrom son father"
    and filial: "\<forall>p q. livesFrom p q \<longrightarrow> birthFrom p q"
    and perfectBirth: "\<forall>p q. birthFrom p q \<longrightarrow> nature p = nature q \<and> hasLifeInHimself p"
    and createdMode: "\<forall>p. fromNothing p \<longrightarrow> (\<forall>q. \<not> birthFrom p q)"
  shows "(birthFrom son father \<and> hasLifeInHimself son \<and> nature son = nature father) \<and> \<not> fromNothing son \<and> \<not> (\<forall>p q. livesFrom p q \<longrightarrow> nature p \<noteq> nature q)"
  using assms by metis

lemma the_sons_being_the_image_of_the_unbegotten_does_not_make_the_son_unbegotten_or_inferior_in_nature:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and birthFrom imageOf lesserByNature :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and unbegotten :: "'person \<Rightarrow> bool"
  assumes birth: "birthFrom son father"
    and unbegottenFather: "unbegotten father"
    and gift: "\<forall>x y. birthFrom x y \<longrightarrow> imageOf x y \<and> nature x = nature y"
    and withoutOrigin: "\<forall>x. unbegotten x \<longrightarrow> (\<forall>y. \<not> birthFrom x y)"
    and inferiority: "\<forall>x y. lesserByNature x y \<longrightarrow> nature x \<noteq> nature y"
  shows "(imageOf son father \<and> nature son = nature father \<and> \<not> lesserByNature son father) \<and> (unbegotten father \<and> \<not> unbegotten son) \<and> \<not> (\<forall>x y. imageOf x y \<longrightarrow> unbegotten y \<longrightarrow> unbegotten x)"
  using assms by metis

lemma the_three_personal_names_in_fulgentiuss_profession_designate_distinct_persons_of_the_one_nature:
  fixes father son spirit :: "'person"
    and begets proceedsFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes generation: "begets father son"
    and irreflexive: "\<forall>p. \<not> begets p p"
    and naturalBirth: "\<forall>p q. begets p q \<longrightarrow> nature p = nature q"
    and procession: "proceedsFrom spirit father"
    and noSelfOrigin: "\<forall>p. \<not> proceedsFrom p p"
    and notBegotten: "\<not> begets father spirit"
    and naturalUnity: "nature spirit = nature father"
  shows "(father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit) \<and> (nature father = nature son \<and> nature son = nature spirit) \<and> \<not> (\<forall>x y. nature x = nature y \<longrightarrow> x = y)"
proof -
 have ir: "\<And>p. \<not> begets p p" using irreflexive by blast
 have nb: "\<And>x y. begets x y \<Longrightarrow> nature x = nature y" using naturalBirth by blast
 note births = begotten_is_another_person_of_the_same_nature[where father=father and son=son and begets=begets and nature=nature, OF generation ir nb]
 have distinctFatherSpirit: "father \<noteq> spirit" using procession noSelfOrigin by auto
 have distinctSonSpirit: "son \<noteq> spirit" using generation notBegotten by auto
 have natureFS: "nature father = nature son" by (rule nb[OF generation])
 have natureSP: "nature son = nature spirit" using natureFS naturalUnity by simp
 show ?thesis using births distinctFatherSpirit distinctSonSpirit natureFS natureSP by blast
qed

lemma opposite_failures_follow_from_reducing_the_trinity_to_one_person_or_dividing_the_one_god_into_natures:
  fixes singlePerson manyNatures catholic :: "'theory"
    and confessesThree confessesOne collapsesPersons dividesNature :: "'theory \<Rightarrow> bool"
  assumes singleton: "collapsesPersons singlePerson"
    and pluralNature: "dividesNature manyNatures"
    and personal: "\<forall>x. collapsesPersons x \<longrightarrow> \<not> confessesThree x"
    and natural: "\<forall>x. dividesNature x \<longrightarrow> \<not> confessesOne x"
    and faith: "confessesThree catholic \<and> confessesOne catholic"
  shows "(\<not> confessesThree singlePerson \<and> \<not> confessesOne manyNatures) \<and> (catholic \<noteq> singlePerson \<and> catholic \<noteq> manyNatures)"
  using assms by metis

lemma the_two_speakers_considered_by_ambrose_each_exclude_a_temporally_prior_father_of_a_later_divine_son:
  fixes father son speaker :: "'person"
    and divine :: "'person \<Rightarrow> bool"
    and earlier :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes possible: "speaker = father \<or> speaker = son"
    and deity: "divine father \<and> divine son"
    and firstVoice: "speaker = father \<longrightarrow> (\<forall>p. divine p \<longrightarrow> \<not> earlier father p)"
    and secondVoice: "speaker = son \<longrightarrow> (\<forall>p. divine p \<longrightarrow> \<not> earlier p son)"
  shows "\<not> earlier father son"
  using assms by metis

lemma an_ever_present_son_need_not_be_the_source_from_which_the_father_acquires_the_power_to_be_wise:
  fixes wise sonPresent suppliesFatherWisdom :: "'time \<Rightarrow> bool"
    and occasion :: "'time"
  assumes alwaysWise: "\<forall>t. wise t"
    and withoutSon: "\<forall>t. \<not> sonPresent t \<longrightarrow> \<not> wise t"
    and intrinsic: "\<not> suppliesFatherWisdom occasion"
  shows "(\<not> (\<exists>t. \<not> sonPresent t) \<and> wise occasion) \<and> \<not> ((\<not> (\<exists>t. \<not> sonPresent t)) \<longrightarrow> suppliesFatherWisdom occasion)"
proof -
 note coeternal = the_fathers_ever_present_wisdom_excludes_a_time_without_the_son[where wise=wise and sonPresent=sonPresent, OF alwaysWise withoutSon]
 show ?thesis using coeternal alwaysWise intrinsic by blast
qed

lemma augustines_single_son_can_be_both_divine_power_and_divine_wisdom_without_a_second_everlasting_offspring:
  fixes power wisdom :: "'name"
    and christ :: "'person"
    and refersTo :: "'name \<Rightarrow> 'person"
    and denotesSon :: "'name \<Rightarrow> bool"
  assumes titles: "power \<noteq> wisdom"
    and first: "refersTo power = christ"
    and second: "refersTo wisdom = christ"
    and paul: "denotesSon power \<and> denotesSon wisdom"
  shows "(\<exists>x y. x \<noteq> y \<and> denotesSon x \<and> denotesSon y \<and> refersTo x = refersTo y) \<and> \<not> (\<forall>x y. denotesSon x \<longrightarrow> denotesSon y \<longrightarrow> refersTo x = refersTo y \<longrightarrow> x = y)"
  using assms by metis

lemma augustines_fire_and_its_radiance_distinguish_origin_from_a_period_without_the_derived_thing:
  fixes fire brightness :: "'being"
    and sourceOf :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and present :: "'being \<Rightarrow> 'time \<Rightarrow> bool"
  assumes origine: "sourceOf fire brightness"
    and coeval: "\<forall>t. present fire t \<longleftrightarrow> present brightness t"
  shows "(sourceOf fire brightness \<and> \<not> (\<exists>t. present fire t \<and> \<not> present brightness t)) \<and> \<not> (\<forall>x y. sourceOf x y \<longrightarrow> (\<exists>t. present x t \<and> \<not> present y t) \<and> ((\<forall>t. present fire t) \<longrightarrow> (\<forall>t. present brightness t)))"
  using assms by metis

lemma ambroses_opponent_cannot_both_put_a_time_before_the_son_and_take_the_son_as_maker_of_that_time:
  fixes son :: "'agent"
    and isTime :: "'time \<Rightarrow> bool"
    and makes :: "'agent \<Rightarrow> 'time \<Rightarrow> bool"
    and presentBy :: "'agent \<Rightarrow> 'time \<Rightarrow> bool"
  assumes allTimes: "\<forall>t. isTime t \<longrightarrow> makes son t"
    and makerPriority: "\<forall>p t. makes p t \<longrightarrow> presentBy p t"
  shows "(\<forall>t. isTime t \<longrightarrow> presentBy son t) \<and> \<not> (\<exists>t. isTime t \<and> \<not> presentBy son t)"
  using assms by metis

lemma the_father_and_son_designations_each_require_the_other_named_person_at_the_same_time:
  fixes witness :: "'time"
    and father son :: "'person"
    and isFather isSon :: "'time \<Rightarrow> bool"
    and begets :: "'time \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes fatherMeans: "\<forall>t. isFather t \<longleftrightarrow> (\<exists>p. begets t father p)"
    and sonMeans: "\<forall>t. isSon t \<longleftrightarrow> (\<exists>p. begets t p son)"
    and onlySon: "\<forall>t p. begets t father p \<longrightarrow> p = son"
    and onlyFather: "\<forall>t p. begets t p son \<longrightarrow> p = father"
    and notSelf: "\<forall>t p. \<not> begets t p p"
    and alwaysFather: "\<forall>t. isFather t"
  shows "(\<forall>t. isFather t \<longleftrightarrow> isSon t) \<and> (\<forall>t. begets t father son) \<and> father \<noteq> son"
proof -
 have relation: "\<forall>t. begets t father son"
 proof (rule eternal_father_requires_a_coeternal_son[where son=son and isFather=isFather and begotten="\<lambda>t p. begets t father p"])
  show "\<forall>t. isFather t" by (rule alwaysFather)
  show "\<forall>t. isFather t \<longrightarrow> (\<exists>p. begets t father p)" using fatherMeans by blast
  show "\<forall>t p. begets t father p \<longrightarrow> p = son" by (rule onlySon)
 qed
 have respective: "\<forall>t. isFather t \<longleftrightarrow> isSon t" using fatherMeans sonMeans onlySon onlyFather by metis
 show ?thesis using respective relation notSelf by blast
qed

lemma jeromes_difficult_question_in_isaiah_admits_partial_statement_without_entailing_a_complete_account_of_generation:
  fixes reader :: "'person"
    and fact mode :: "'claim"
    and knows canTell :: "'person \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes someFact: "knows reader fact \<and> canTell reader fact"
    and limit: "\<not> knows reader mode"
    and expression: "\<forall>p c. canTell p c \<longrightarrow> knows p c"
  shows "(\<exists>c. canTell reader c) \<and> \<not> (\<forall>c. canTell reader c) \<and> \<not> (\<forall>p. knows p fact \<longrightarrow> knows p mode)"
proof -
 note partialResult = knowing_that_the_son_is_begotten_need_not_comprehend_how[where believer=reader and knowsBirth="\<lambda>p. knows p fact" and comprehendsMode="\<lambda>p. knows p mode", OF someFact[THEN conjunct1] limit]
 show ?thesis using partialResult someFact limit expression by blast
qed

lemma gregorys_qualification_on_perfect_excludes_a_completion_by_making_while_retaining_the_scriptural_predicate:
  fixes son :: "'being"
    and complete calledPerfect produced finishedByMaking :: "'being \<Rightarrow> bool"
  assumes positive: "complete son \<and> calledPerfect son"
    and unmade: "\<not> produced son"
    and meaning: "\<forall>x. finishedByMaking x \<longrightarrow> produced x"
  shows "(complete son \<and> calledPerfect son \<and> \<not> finishedByMaking son) \<and> \<not> (\<forall>x. calledPerfect x \<longrightarrow> finishedByMaking x)"
using assms by auto

lemma the_two_words_in_the_psalms_birth_oracle_exclude_a_new_beginning_and_a_generation_left_in_the_past:
  fixes earlier now later :: "'time"
    and born :: "'time \<Rightarrow> bool"
  assumes abiding: "\<forall>t. born t"
  shows "(born earlier \<and> born now \<and> born later) \<and> \<not> (born now \<and> \<not> born earlier) \<and> \<not> (born earlier \<and> \<not> born now)"
proof -
 note actual = eternal_existence_excludes_an_earlier_or_later_absence[where past=earlier and present=now and future=later and existsAt=born, OF abiding]
 show ?thesis using actual by blast
qed

lemma the_fleshly_and_eternal_readings_of_today_do_not_cancel_the_personal_origin_affirmed_by_my_son:
  fixes eternal human :: "'reading"
    and fromFather todayOfFlesh :: "'reading \<Rightarrow> bool"
  assumes first: "fromFather eternal \<and> \<not> todayOfFlesh eternal"
    and second: "fromFather human \<and> todayOfFlesh human"
  shows "(\<forall>r. (r = eternal \<or> r = human) \<longrightarrow> fromFather r) \<and> \<not> (\<forall>r. fromFather r \<longrightarrow> \<not> todayOfFlesh r) \<and> eternal \<noteq> human"
using assms by auto

lemma the_return_of_radiance_whenever_light_shines_gives_a_continuing_present_without_repeated_numerically_distinct_origins:
  fixes light ray :: "'being"
    and root :: "'origin"
    and sourceOf :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and present :: "'being \<Rightarrow> 'time \<Rightarrow> bool"
    and originAt :: "'time \<Rightarrow> 'origin"
  assumes derived: "sourceOf light ray"
    and coeval: "\<forall>t. present light t \<longleftrightarrow> present ray t"
    and lightAlways: "\<forall>t. present light t"
    and oneOrigin: "\<forall>t. present ray t \<longrightarrow> originAt t = root"
  shows "(\<forall>t. present ray t) \<and> (\<forall>s t. originAt s = originAt t) \<and> \<not> (\<exists>t. present light t \<and> \<not> present ray t)"
proof -
 note comparison = augustines_fire_and_its_radiance_distinguish_origin_from_a_period_without_the_derived_thing[where fire=light and brightness=ray and sourceOf=sourceOf and present=present, OF derived coeval]
 have shines: "\<forall>t. present ray t" using coeval lightAlways by blast
 have one: "\<forall>s t. originAt s = originAt t" using shines oneOrigin by metis
 show ?thesis using comparison shines one by blast
qed

lemma affirming_eternal_sonship_excludes_the_ever_unfinished_process_but_allows_the_present_of_an_abiding_birth:
  fixes now :: "'time"
    and isSon born progressing abiding :: "'time \<Rightarrow> bool"
  assumes eternal: "\<forall>t. isSon t"
    and sonship: "\<forall>t. isSon t \<longrightarrow> born t"
    and unfinished: "\<forall>t. progressing t \<longrightarrow> \<not> born t"
    and lasting: "\<forall>t. born t \<longrightarrow> abiding t"
  shows "(\<forall>t. born t \<and> abiding t \<and> \<not> progressing t) \<and> \<not> (\<forall>t. progressing t) \<and> \<not> (\<forall>t. abiding t \<longrightarrow> progressing t)"
proof -
 note finished = eternal_generation_excludes_an_unfinished_birth[where isSon=isSon and born=born, OF eternal sonship]
 show ?thesis using finished unfinished lasting by (metis)
qed

lemma a_believers_many_acts_of_adoption_do_not_require_as_many_distinct_generations_of_the_natural_son:
  fixes first second :: "'time"
    and generation :: "'time \<Rightarrow> 'origin"
    and act :: "'time \<Rightarrow> 'deed"
  assumes abides: "\<forall>s t. generation s = generation t"
    and many: "act first \<noteq> act second"
  shows "(\<exists>s t. act s \<noteq> act t \<and> generation s = generation t) \<and> \<not> (\<forall>s t. act s \<noteq> act t \<longrightarrow> generation s \<noteq> generation t)"
using assms by auto

lemma a_lack_in_the_time_of_the_sons_birth_would_be_the_same_lack_in_the_fathers_generation:
  fixes generates born :: "'time \<Rightarrow> bool"
  assumes correlation: "\<forall>t. generates t \<longleftrightarrow> born t"
    and ever: "\<forall>t. generates t"
  shows "(\<forall>t. \<not> born t \<longrightarrow> \<not> generates t) \<and> (\<forall>t. born t) \<and> \<not> (\<exists>t. generates t \<and> \<not> born t) \<and> \<not> (\<exists>t. born t \<and> \<not> generates t)"
proof -
 note aligned = coincident_being_and_birth_exclude_either_temporal_gap[where sonExists=generates and born=born, OF correlation]
 show ?thesis using aligned correlation ever by blast
qed

lemma the_human_birth_counterexample_depends_on_an_intermittent_paternity_that_fails_in_the_divine_case:
  fixes early later :: "'time"
    and earthlyFather earthlyChild godFather divineChild :: "'time \<Rightarrow> bool"
  assumes finite: "\<not> earthlyFather early \<and> earthlyFather later"
    and human: "\<forall>t. earthlyFather t \<longleftrightarrow> earthlyChild t"
    and ever: "\<forall>t. godFather t"
    and heaven: "\<forall>t. godFather t \<longleftrightarrow> divineChild t"
  shows "(\<not> earthlyChild early \<and> earthlyChild later) \<and> (\<forall>t. divineChild t) \<and> \<not> (\<forall>child. child later \<longrightarrow> (\<exists>t. \<not> child t))"
using assms by (metis)

lemma if_one_already_existing_underwent_a_later_birth_the_result_would_be_a_change_in_the_existing_subject:
  fixes first second :: "'time"
    and existsAsSon born :: "'time \<Rightarrow> bool"
    and acquires :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes together: "\<forall>t. existsAsSon t \<longleftrightarrow> born t"
    and change: "\<forall>s t. acquires s t \<longrightarrow> \<not> born s \<and> born t"
    and already: "existsAsSon first"
  shows "\<not> acquires first second \<and> \<not> (\<exists>t. existsAsSon t \<and> \<not> born t) \<and> \<not> (\<exists>t. born t \<and> \<not> existsAsSon t)"
proof -
 note aligned = coincident_being_and_birth_exclude_either_temporal_gap[where sonExists=existsAsSon and born=born, OF together]
 show ?thesis using aligned together change already by blast
qed

lemma one_can_be_begotten_from_the_living_father_without_the_transfer_of_a_part_or_the_conversion_of_the_son:
  fixes father son :: "'person"
    and living altered :: "'person \<Rightarrow> bool"
    and birth apportions :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes origin: "birth father son \<and> living father"
    and life: "\<forall>x y. birth x y \<longrightarrow> living x \<longrightarrow> living y"
    and power: "\<forall>x y. birth x y \<longrightarrow> \<not> apportions x y \<and> \<not> altered y"
  shows "(birth father son \<and> living son) \<and> \<not> apportions father son \<and> \<not> (\<forall>x y. birth x y \<longrightarrow> altered y)"
using assms by auto

end
