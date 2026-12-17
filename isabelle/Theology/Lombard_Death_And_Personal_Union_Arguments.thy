theory Lombard_Death_And_Personal_Union_Arguments
  imports Lombard_Captivity_And_Agents_Of_Redemption_Arguments
begin

lemma the_living_cry_of_abandonment_cannot_mean_that_the_personal_union_has_ended:
  fixes cry :: "'time"
    and living human united abandoned :: "'time \<Rightarrow> bool"
  assumes life: "living cry"
    and incarnate: "human cry"
    and abiding: "\<forall>t. living t \<longrightarrow> human t \<longrightarrow> united t"
    and saying: "abandoned cry"
  shows "united cry \<and> \<not> (\<forall>t. abandoned t \<longrightarrow> \<not> united t)"
  using assms by metis

lemma reassuming_the_whole_man_as_a_new_personal_union_would_require_losing_the_soul:
  fixes soul flesh :: "'part"
    and partOfWhole lost :: "'part \<Rightarrow> bool"
    and newPersonalUnion :: "bool"
  assumes both: "partOfWhole soul \<and> partOfWhole flesh"
    and whole: "newPersonalUnion \<longrightarrow> (\<forall>p. partOfWhole p \<longrightarrow> lost p)"
    and abiding: "\<not> lost soul"
  shows "\<not> newPersonalUnion"
  using assms by metis

lemma the_one_who_dies_according_to_flesh_can_be_impassible_in_divinity:
  fixes flesh deity :: "'respect"
    and son :: "'person"
    and dies :: "'person \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes bodily: "dies son flesh"
    and impassible: "\<not> dies son deity"
  shows "flesh \<noteq> deity \<and> (\<exists>r. dies son r) \<and> \<not> (\<forall>r. dies son r)"
  using assms by metis

lemma the_dead_christ_is_a_counterexample_to_the_proposed_mortal_or_glorified_dilemma:
  fixes triduum :: "'stage"
    and human mortal immortal living risen :: "'stage \<Rightarrow> bool"
  assumes abiding: "human triduum"
    and deceased: "\<not> living triduum"
    and beforeRising: "\<not> risen triduum"
    and liability: "\<forall>t. mortal t \<longrightarrow> living t"
    and glory: "\<forall>t. immortal t \<longrightarrow> risen t"
  shows "human triduum \<and> \<not> (\<forall>t. human t \<longrightarrow> mortal t \<or> immortal t)"
  using assms by metis

lemma different_locations_of_soul_and_body_do_not_require_two_personal_subjects:
  fixes word :: "'person"
    and body soul :: "'part"
    and tomb below :: "'place"
    and whereAt :: "'part \<Rightarrow> 'place"
    and subject :: "'part \<Rightarrow> 'person"
  assumes burial: "whereAt body = tomb"
    and descent: "whereAt soul = below"
    and places: "tomb \<noteq> below"
    and flesh: "subject body = word"
    and spirit: "subject soul = word"
  shows "whereAt body \<noteq> whereAt soul \<and> subject body = subject soul"
  using assms by metis

lemma one_personal_referent_allows_either_title_without_assigning_crucifixion_to_divinity:
  fixes sonOfMan sonOfGod :: "'person"
    and human divine :: "'respect"
    and crucified :: "'person \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes identity: "sonOfMan = sonOfGod"
    and passion: "crucified sonOfMan human"
    and impassible: "\<not> crucified sonOfGod divine"
  shows "crucified sonOfGod human \<and> \<not> crucified sonOfMan divine"
  using assms by metis

lemma the_loss_of_human_life_does_not_end_the_sources_power_to_give_life:
  fixes word :: "'subject"
    and undergoesDeath givesLife :: "'subject \<Rightarrow> bool"
  assumes humanDeath: "undergoesDeath word"
    and continuingPower: "givesLife word"
  shows "\<not> (\<forall>p. undergoesDeath p \<longrightarrow> \<not> givesLife p)"
  using assms by metis

lemma the_whole_person_under_a_nature_description_need_not_have_that_nature_alone:
  fixes christ :: "'person"
    and divine human :: "'nature"
    and subsistsIn :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes deity: "subsistsIn christ divine"
    and humanity: "subsistsIn christ human"
    and different: "divine \<noteq> human"
  shows "\<not> (\<forall>n. subsistsIn christ n \<longrightarrow> n = divine) \<and> \<not> (\<forall>n. subsistsIn christ n \<longrightarrow> n = human)"
  using assms by metis

lemma the_actual_death_excludes_the_exercise_of_the_protection_that_would_have_prevented_it:
  fixes died exertedProtection united :: "bool"
  assumes passion: "died"
    and rescue: "exertedProtection \<longrightarrow> \<not> died"
    and continuity: "united"
  shows "\<not> exertedProtection \<and> united \<and> \<not> (\<not> exertedProtection \<longrightarrow> \<not> united)"
  using assms by metis

lemma the_goats_signify_distinct_natures_in_one_person_without_ascribing_a_change_of_place_to_divinity:
  fixes offered sentAway :: "'sign"
    and human divine :: "'nature"
    and christ :: "'person"
    and signifies :: "'sign \<Rightarrow> 'nature"
    and whose :: "'nature \<Rightarrow> 'person"
    and moved :: "'sign \<Rightarrow> bool"
    and changedPlace :: "'nature \<Rightarrow> bool"
  assumes sacrifice: "signifies offered = human"
    and dismissal: "signifies sentAway = divine"
    and natures: "human \<noteq> divine"
    and assumption: "whose human = christ"
    and godhead: "whose divine = christ"
    and departure: "moved sentAway"
    and immobility: "\<not> changedPlace divine"
  shows "(offered \<noteq> sentAway \<and> whose (signifies offered) = whose (signifies sentAway)) \<and> \<not> (\<forall>s. moved s \<longrightarrow> changedPlace (signifies s))"
  using assms by metis

definition man_by_assumption :: "('stage \<Rightarrow> 'part \<Rightarrow> bool) \<Rightarrow> 'part \<Rightarrow> 'part \<Rightarrow> 'stage \<Rightarrow> bool" where
  "man_by_assumption heldByWord soul flesh t \<longleftrightarrow> heldByWord t soul \<and> heldByWord t flesh"

lemma the_word_retains_both_assumed_parts_while_death_ends_their_union_with_each_other:
  fixes living triduum :: "'stage" and soul flesh :: "'part"
    and heldByWord :: "'stage \<Rightarrow> 'part \<Rightarrow> bool" and soulInformsFlesh :: "'stage \<Rightarrow> bool"
  assumes assumption: "man_by_assumption heldByWord soul flesh living"
    and retained: "\<forall>p. heldByWord living p \<longrightarrow> heldByWord triduum p"
    and life: "soulInformsFlesh living" and death: "\<not> soulInformsFlesh triduum"
  shows "man_by_assumption heldByWord soul flesh triduum \<and> \<not> soulInformsFlesh triduum \<and>
    living \<noteq> triduum \<and> \<not> (\<forall>t. man_by_assumption heldByWord soul flesh t \<longrightarrow> soulInformsFlesh t)"
proof -
  have abiding: "man_by_assumption heldByWord soul flesh triduum"
    using retained assumption unfolding man_by_assumption_def by blast
  show ?thesis using abiding life death by blast
qed

lemma the_profession_and_the_abandonment_readings_of_the_loud_cry_allow_an_abiding_personal_union:
  fixes moment :: "'time"
    and profession withdrawal :: "'reading"
    and permitted :: "'reading \<Rightarrow> bool"
    and living human united abandoned :: "'time \<Rightarrow> bool"
    and meansBrokenUnion :: "'reading \<Rightarrow> bool"
  assumes first: "permitted profession"
    and second: "permitted withdrawal"
    and life: "living moment"
    and incarnate: "human moment"
    and abiding: "\<forall>t. living t \<longrightarrow> human t \<longrightarrow> united t"
    and saying: "abandoned moment"
    and strong: "meansBrokenUnion withdrawal \<longrightarrow> (\<forall>t. abandoned t \<longrightarrow> \<not> united t)"
  shows "(permitted profession \<and> permitted withdrawal) \<and> (united moment \<and> \<not> meansBrokenUnion withdrawal)"
proof -
 note atCry = the_living_cry_of_abandonment_cannot_mean_that_the_personal_union_has_ended[where cry=moment and living=living and human=human and united=united and abandoned=abandoned, OF life incarnate abiding saying]
 show ?thesis using first second atCry strong by blast
qed

lemma christs_commending_and_giving_up_the_spirit_ground_preservation_and_voluntary_surrender_in_ambrose:
  fixes commend release :: "'act"
    and entrusted kept lost dismissed voluntary involuntary :: "'act \<Rightarrow> bool"
  assumes prayer: "entrusted commend"
    and deposit: "\<forall>x. entrusted x \<longrightarrow> kept x"
    and security: "\<forall>x. kept x \<longrightarrow> \<not> lost x"
    and lastWord: "dismissed release"
    and consent: "\<forall>x. dismissed x \<longrightarrow> voluntary x"
    and opposition: "\<forall>x. voluntary x \<longrightarrow> \<not> involuntary x"
  shows "(kept commend \<and> \<not> lost commend) \<and> (voluntary release \<and> \<not> involuntary release)"
  using assms by metis

lemma augustines_elimination_of_the_word_and_of_the_soul_itself_leaves_the_flesh_as_that_which_lays_down_the_soul:
  fixes word soul flesh :: "'part"
    and laysDown :: "'part \<Rightarrow> bool"
    and separated :: "'part \<Rightarrow> 'part \<Rightarrow> bool"
  assumes alternatives: "laysDown word \<or> laysDown soul \<or> laysDown flesh"
    and literal: "\<forall>p. laysDown p \<longrightarrow> separated p soul"
    and abiding: "\<not> separated word soul"
    and self: "\<not> separated soul soul"
  shows "(laysDown flesh \<and> separated flesh soul) \<and> (\<not> laysDown word \<and> \<not> laysDown soul) \<and> (flesh \<noteq> soul \<and> flesh \<noteq> word)"
  using assms by metis

lemma the_martyrs_laying_down_of_life_does_not_entail_power_to_take_it_up_at_will:
  fixes christ martyr :: "'person"
    and laysLifeForOthers canResumeAtWill :: "'person \<Rightarrow> bool"
  assumes passion: "laysLifeForOthers christ"
    and brother: "laysLifeForOthers martyr"
    and authority: "canResumeAtWill christ"
    and limit: "\<not> canResumeAtWill martyr"
  shows "(\<exists>x. laysLifeForOthers x \<and> canResumeAtWill x) \<and> (\<exists>x. laysLifeForOthers x \<and> \<not> canResumeAtWill x) \<and> \<not> (\<forall>x. laysLifeForOthers x \<longrightarrow> canResumeAtWill x)"
  using assms by metis

lemma the_anathema_on_the_whole_man_requires_resurrection_of_body_and_soul_without_a_second_personal_union:
  fixes soul flesh :: "'part"
    and partOfWhole lost raisedWithWhole :: "'part \<Rightarrow> bool"
    and newPersonalUnion wholeRaised :: "bool"
  assumes both: "partOfWhole soul \<and> partOfWhole flesh"
    and whole: "newPersonalUnion \<longrightarrow> (\<forall>p. partOfWhole p \<longrightarrow> lost p)"
    and abiding: "\<not> lost soul"
    and resurrection: "wholeRaised"
    and included: "\<forall>p. wholeRaised \<longrightarrow> partOfWhole p \<longrightarrow> raisedWithWhole p"
  shows "(raisedWithWhole soul \<and> raisedWithWhole flesh) \<and> \<not> newPersonalUnion"
proof -
 note noNew = reassuming_the_whole_man_as_a_new_personal_union_would_require_losing_the_soul[where soul=soul and flesh=flesh and partOfWhole=partOfWhole and lost=lost and newPersonalUnion=newPersonalUnion, OF both whole abiding]
 show ?thesis using noNew resurrection both included by blast
qed

lemma the_christological_subject_in_the_masters_sequence_of_titles_does_not_distribute_passion_to_every_divine_person:
  fixes son spirit :: "'person"
    and divinePerson assumed suffersInAssumedNature :: "'person \<Rightarrow> bool"
  assumes persons: "divinePerson son \<and> divinePerson spirit"
    and incarnate: "assumed son"
    and exclusive: "\<not> assumed spirit"
    and passion: "\<forall>p. assumed p \<longrightarrow> suffersInAssumedNature p"
    and ground: "\<forall>p. suffersInAssumedNature p \<longrightarrow> assumed p"
  shows "(divinePerson son \<and> suffersInAssumedNature son) \<and> (divinePerson spirit \<and> \<not> suffersInAssumedNature spirit) \<and> \<not> (\<forall>p. divinePerson p \<longrightarrow> suffersInAssumedNature p)"
  using assms by metis

lemma the_insult_done_by_tearing_a_cloak_explains_a_personal_predication_without_identifying_bearer_and_garment:
  fixes wearer christ :: "'bearer"
    and cloak flesh :: "'object"
    and suffersInjury :: "'bearer \<Rightarrow> bool"
    and directlyTorn :: "'object \<Rightarrow> bool"
    and belongsTo personallyUnited :: "'object \<Rightarrow> 'bearer \<Rightarrow> bool"
    and suffersInOwnDivinity :: "'bearer \<Rightarrow> bool"
  assumes tear: "directlyTorn cloak"
    and owned: "belongsTo cloak wearer"
    and injury: "\<forall>t p. directlyTorn t \<longrightarrow> belongsTo t p \<longrightarrow> suffersInjury p"
    and passion: "directlyTorn flesh"
    and assumed: "personallyUnited flesh christ"
    and stronger: "\<forall>t p. directlyTorn t \<longrightarrow> personallyUnited t p \<longrightarrow> suffersInjury p"
    and impassible: "\<not> suffersInOwnDivinity christ"
  shows "(suffersInjury wearer \<and> suffersInjury christ) \<and> \<not> (\<forall>p. suffersInjury p \<longrightarrow> suffersInOwnDivinity p)"
  using assms by metis

lemma a_dilemma_that_exhausts_a_creaturely_use_of_man_requires_a_further_premise_before_it_can_exclude_the_masters_triduum_case:
  fixes triduum :: "'stage"
    and human ordinaryGround mortal immortal living risen :: "'stage \<Rightarrow> bool"
  assumes abiding: "human triduum"
    and deceased: "\<not> living triduum"
    and beforeRising: "\<not> risen triduum"
    and liability: "\<forall>t. mortal t \<longrightarrow> living t"
    and glory: "\<forall>t. immortal t \<longrightarrow> risen t"
    and ordinary: "\<forall>t. ordinaryGround t \<longrightarrow> human t \<longrightarrow> mortal t \<or> immortal t"
  shows "(human triduum \<and> \<not> ordinaryGround triduum) \<and> \<not> (\<forall>t. human t \<longrightarrow> ordinaryGround t) \<and> \<not> (\<forall>t. human t \<longrightarrow> mortal t \<or> immortal t)"
proof -
 note appeal = the_dead_christ_is_a_counterexample_to_the_proposed_mortal_or_glorified_dilemma[where triduum=triduum and human=human and mortal=mortal and immortal=immortal and living=living and risen=risen, OF abiding deceased beforeRising liability glory]
 show ?thesis using appeal ordinary deceased beforeRising liability glory by blast
qed

lemma reciprocal_titles_of_the_assuming_son_do_not_license_the_converse_predication_about_every_human_person:
  fixes sonOfMan lordOfGlory martin :: "'person"
    and human divine :: "'respect"
    and crucified :: "'person \<Rightarrow> 'respect \<Rightarrow> bool"
    and calledMan calledGod :: "'person \<Rightarrow> bool"
  assumes identity: "sonOfMan = lordOfGlory"
    and passion: "crucified sonOfMan human"
    and impassible: "\<not> crucified lordOfGlory divine"
    and humanTitle: "calledMan sonOfMan"
    and divineTitle: "calledGod lordOfGlory"
    and ordinaryHuman: "calledMan martin"
    and ordinaryCreature: "\<not> calledGod martin"
  shows "(calledGod sonOfMan \<and> calledMan lordOfGlory \<and> crucified lordOfGlory human \<and> \<not> crucified sonOfMan divine) \<and> \<not> (\<forall>p. calledMan p \<longrightarrow> calledGod p)"
proof -
 note cross = one_personal_referent_allows_either_title_without_assigning_crucifixion_to_divinity[where sonOfMan=sonOfMan and sonOfGod=lordOfGlory and human=human and divine=divine and crucified=crucified, OF identity passion impassible]
 show ?thesis using identity cross humanTitle divineTitle ordinaryHuman ordinaryCreature by blast
qed

lemma the_son_of_man_speaking_on_earth_can_be_in_heaven_without_the_bodily_speaker_occupying_both_places:
  fixes word sonOfMan :: "'person"
    and earth heaven :: "'place"
    and bodily divinePresence :: "'person \<Rightarrow> 'place \<Rightarrow> bool"
    and descended :: "'person \<Rightarrow> bool"
  assumes identity: "sonOfMan = word"
    and utterance: "bodily word earth"
    and circumscription: "\<not> bodily word heaven"
    and fullness: "\<forall>p. divinePresence word p"
    and descent: "descended word"
  shows "(descended sonOfMan \<and> bodily sonOfMan earth \<and> divinePresence sonOfMan heaven \<and> \<not> bodily sonOfMan heaven) \<and> earth \<noteq> heaven \<and> \<not> (\<forall>p. divinePresence sonOfMan p \<longrightarrow> bodily sonOfMan p)"
proof -
 note places = bodily_circumscription_and_divine_presence_can_belong_to_the_same_word[where word=word and womb=earth and elsewhere=heaven and bodily=bodily and divinePresence=divinePresence, OF utterance circumscription fullness]
 show ?thesis using places identity utterance circumscription fullness descent by blast
qed

lemma the_unique_ascent_by_ones_own_power_does_not_forbid_the_ascent_of_a_member_dependent_on_the_head:
  fixes christ member :: "'person"
    and goesUp byOwnPower :: "'person \<Rightarrow> bool"
    and inBodyOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes distinct: "member \<noteq> christ"
    and ascents: "goesUp christ \<and> goesUp member"
    and properPower: "\<forall>p. byOwnPower p \<longleftrightarrow> p = christ"
    and memberOf: "inBodyOf member christ"
  shows "(goesUp christ \<and> byOwnPower christ \<and> goesUp member \<and> \<not> byOwnPower member) \<and> (\<exists>p. p \<noteq> christ \<and> goesUp p \<and> inBodyOf p christ) \<and> \<not> (\<forall>p. goesUp p \<longrightarrow> p = christ)"
  using assms by metis

lemma returning_to_the_baptists_image_can_close_an_inquiry_into_the_union_without_withdrawing_the_confession_of_the_union:
  fixes baptist :: "'person"
    and fact manner :: "'subject"
    and holy :: "'person \<Rightarrow> bool"
    and recognizes canInvestigate canUnfold :: "'person \<Rightarrow> 'subject \<Rightarrow> bool"
    and expectsCompleteAccount :: "'person \<Rightarrow> bool"
  assumes fromWomb: "holy baptist"
    and prophecy: "recognizes baptist fact"
    and confessed: "\<not> canInvestigate baptist manner"
    and explanation: "\<forall>p t. canUnfold p t \<longrightarrow> canInvestigate p t"
    and expectation: "\<forall>p. expectsCompleteAccount p \<longrightarrow> canUnfold p manner"
  shows "(holy baptist \<and> recognizes baptist fact \<and> \<not> expectsCompleteAccount baptist) \<and> \<not> (\<forall>p. holy p \<longrightarrow> recognizes p fact \<longrightarrow> expectsCompleteAccount p)"
proof -
 note witness = the_baptist_can_recognize_the_incarnation_without_being_able_to_unfold_for_others_the_manner_of_the_union[where baptist=baptist and fact=fact and manner=manner and holy=holy and recognizes=recognizes and canInvestigate=canInvestigate and canUnfold=canUnfold, OF fromWomb prophecy confessed explanation]
 show ?thesis using witness expectation by blast
qed

lemma two_allegories_of_the_bones_of_edom_address_different_dangers_in_the_reading_of_a_mystery:
  fixes literalism curiosity :: "'reading"
    and recognizesSpiritual insistsOnDetail :: "'reading \<Rightarrow> bool"
    and losesForce oversteps :: "'reading \<Rightarrow> bool"
  assumes literalOnly: "\<not> recognizesSpiritual literalism"
    and discernment: "recognizesSpiritual curiosity"
    and inquiry: "insistsOnDetail curiosity"
    and gloss: "\<forall>r. \<not> recognizesSpiritual r \<longrightarrow> losesForce r"
    and commentators: "\<forall>r. insistsOnDetail r \<longrightarrow> oversteps r"
  shows "(losesForce literalism \<and> oversteps curiosity \<and> literalism \<noteq> curiosity) \<and> \<not> (\<forall>r. recognizesSpiritual r \<longrightarrow> \<not> oversteps r)"
  using assms by metis

end
