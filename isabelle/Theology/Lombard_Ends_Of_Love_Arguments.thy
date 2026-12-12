theory Lombard_Ends_Of_Love_Arguments
  imports Lombard_Judgment_And_Resurrection Lombard_Things_And_Signs
begin

lemma legal_and_evangelical_signs_differ_in_conferral:
  fixes legal evangelical :: "'rite"
    and employedAsSign isSign confersAid :: "'rite \<Rightarrow> bool"
  assumes legalUse: "employedAsSign legal"
    and legalEffect: "\<not> confersAid legal"
    and evangelicalUse: "employedAsSign evangelical"
    and evangelicalEffect: "confersAid evangelical"
    and signification: "\<forall>r. employedAsSign r \<longrightarrow> isSign r"
  shows "(\<exists>r. isSign r \<and> confersAid r) \<and> (\<exists>r. isSign r \<and> \<not> confersAid r)"
  using assms by metis

lemma employment_missing_its_end_is_abuse:
  fixes act :: "'action"
    and employs refersToEnd rightUse abuse :: "'action \<Rightarrow> bool"
  assumes employment: "employs act"
    and misdirection: "\<not> refersToEnd act"
    and division: "\<forall>a. employs a \<longrightarrow> rightUse a \<or> abuse a"
    and endRule: "\<forall>a. rightUse a \<longrightarrow> refersToEnd a"
  shows "abuse act \<and> \<not> rightUse act"
  using assms by metis

lemma mutable_creatures_cannot_terminate_ultimate_enjoyment:
  fixes creature :: "'good"
    and changes immutable finalEnjoyment :: "'good \<Rightarrow> bool"
  assumes mutability: "changes creature"
    and opposed: "\<forall>g. changes g \<longrightarrow> \<not> immutable g"
    and endRule: "\<forall>g. finalEnjoyment g \<longrightarrow> immutable g"
  shows "\<not> finalEnjoyment creature"
  using assms by metis

lemma broad_use_includes_but_exceeds_enjoyment:
  fixes instrument :: "'good"
    and taken rests enjoys :: "'good \<Rightarrow> bool"
  assumes exercise: "taken instrument"
    and ulterior: "\<not> rests instrument"
    and analysis: "\<forall>x. enjoys x \<longrightarrow> taken x \<and> rests x"
  shows "(\<forall>x. enjoys x \<longrightarrow> taken x) \<and> (\<exists>x. taken x \<and> \<not> enjoys x)"
  using assms by metis

lemma pilgrim_enjoyment_without_the_fullness_of_vision:
  fixes pilgrim :: "'person"
    and adheres enjoys sees fullyEnjoys :: "'person \<Rightarrow> bool"
  assumes love: "adheres pilgrim"
    and hope: "\<not> sees pilgrim"
    and present: "\<forall>p. adheres p \<longrightarrow> enjoys p"
    and full: "\<forall>p. fullyEnjoys p \<longrightarrow> sees p"
  shows "enjoys pilgrim \<and> \<not> fullyEnjoys pilgrim"
  using assms by metis

lemma hope_and_some_joy_in_the_object_coexist:
  fixes pilgrim :: "'person"
    and hopes delights sharesObject joyInObject :: "'person \<Rightarrow> bool"
  assumes future: "hopes pilgrim"
    and present: "delights pilgrim"
    and participation: "\<forall>p. delights p \<longrightarrow> sharesObject p"
    and joy: "\<forall>p. sharesObject p \<longrightarrow> delights p \<longrightarrow> joyInObject p"
  shows "\<exists>p. hopes p \<and> joyInObject p"
  using assms by metis

lemma pleasant_means_can_lack_proper_enjoyment:
  fixes means finalGood :: "'good"
    and delights properlyEnjoys :: "'good \<Rightarrow> bool"
    and referred :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes pleasant: "delights means"
    and farther: "referred means finalGood"
    and other: "finalGood \<noteq> means"
    and rest: "\<forall>a b. properlyEnjoys a \<longrightarrow> referred a b \<longrightarrow> b = a"
  shows "delights means \<and> \<not> properlyEnjoys means"
  using assms by metis

lemma prohibited_final_hope_excludes_enjoying_the_neighbor_as_end:
  fixes neighbor :: "'person"
    and mayPlaceHope finalRest :: "'person \<Rightarrow> bool"
  assumes prophet: "\<not> mayPlaceHope neighbor"
    and criterion: "\<forall>p. finalRest p \<longrightarrow> mayPlaceHope p"
  shows "\<not> finalRest neighbor"
  using assms by metis

lemma reward_to_the_merciful_can_accompany_the_neighbors_benefit:
  fixes mercy :: "'act"
    and aidsNeighbor rewarded benefitsGiver :: "'act \<Rightarrow> bool"
  assumes service: "aidsNeighbor mercy"
    and promise: "rewarded mercy"
    and reward: "\<forall>a. rewarded a \<longrightarrow> benefitsGiver a"
  shows "\<exists>a. aidsNeighbor a \<and> benefitsGiver a"
  using assms by metis

lemma opponents_exclude_enjoyment_from_denied_intrinsic_love:
  fixes forItself strictlyEnjoyed :: "bool"
  assumes opinion: "\<not> forItself"
    and necessity: "strictlyEnjoyed \<longrightarrow> forItself"
  shows "\<not> strictlyEnjoyed"
  using assms by metis

lemma ambrosian_fruit_argument_reaches_intrinsic_love:
  fixes virtue :: "'good"
    and fruit soughtForItself lovedForItself :: "'good \<Rightarrow> bool"
  assumes galatians: "fruit virtue"
    and ambrose: "\<forall>g. fruit g \<longrightarrow> soughtForItself g"
    and love: "\<forall>g. soughtForItself g \<longrightarrow> lovedForItself g"
  shows "lovedForItself virtue"
  using assms by metis

lemma a_creatures_benefit_and_the_divine_goodness_can_be_named_without_ascribing_a_gain_to_god:
  fixes god creature :: "'person"
    and benefits refersUseToGoodness :: "'person \<Rightarrow> bool"
    and loves uses enjoys needs :: bool
  assumes love: "loves"
    and alternatives: "loves \<longrightarrow> uses \<or> enjoys"
    and enjoymentRequiresNeed: "enjoys \<longrightarrow> needs"
    and independence: "\<not> needs"
    and beneficence: "uses \<longrightarrow> benefits creature"
    and reference: "uses \<longrightarrow> refersUseToGoodness god"
    and gainPresupposesNeed: "benefits god \<longrightarrow> needs"
  shows "uses \<and> benefits creature \<and> refersUseToGoodness god \<and> \<not> benefits god"
proof -
  have prior: "uses \<and> \<not> enjoys" by (rule divine_use_from_independence[OF love alternatives enjoymentRequiresNeed independence])
  show ?thesis using prior beneficence reference gainPresupposesNeed independence by blast
qed

lemma the_virtue_through_which_one_enjoys_the_end_need_not_itself_be_the_terminal_object:
  fixes pilgrim :: "'agent"
    and virtue beatitude :: "'good"
    and lovedForItself enjoyed :: "'good \<Rightarrow> bool"
    and referred :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
    and operatesThrough :: "'agent \<Rightarrow> 'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes use: "operatesThrough pilgrim virtue beatitude"
    and worth: "lovedForItself virtue"
    and order: "referred virtue beatitude"
    and different: "beatitude \<noteq> virtue"
    and rest: "\<forall>x y. enjoyed x \<longrightarrow> referred x y \<longrightarrow> y = x"
  shows "(\<exists>g. operatesThrough pilgrim g beatitude \<and> lovedForItself g \<and> \<not> enjoyed g) \<and> \<not> (\<forall>g. operatesThrough pilgrim g beatitude \<longrightarrow> enjoyed g)"
proof -
 have classification: "lovedForItself virtue \<and> \<not> enjoyed virtue"
   by (rule virtue_can_be_loved_for_itself_without_final_enjoyment[where virtue=virtue and beatitude=beatitude and loved_for_itself=lovedForItself and enjoyed=enjoyed and referred=referred]; use assms in blast)
 show ?thesis using classification use by blast
qed

lemma the_three_persons_named_as_objects_of_enjoyment_do_not_assign_different_supreme_goods_to_their_enjoyers:
  fixes father son spirit :: "'person"
    and first second :: "'enjoyer"
    and supreme :: "'good"
    and namedGood :: "'person \<Rightarrow> 'good"
    and endOf :: "'enjoyer \<Rightarrow> 'good"
    and enjoys :: "'enjoyer \<Rightarrow> bool"
  assumes persons: "namedGood father = supreme \<and> namedGood son = supreme \<and> namedGood spirit = supreme"
    and commonEnd: "\<forall>x. enjoys x \<longrightarrow> endOf x = supreme"
    and participants: "enjoys first \<and> enjoys second"
    and different: "first \<noteq> second"
  shows "(endOf first = namedGood father \<and> endOf second = namedGood son \<and> endOf second = namedGood spirit) \<and> (endOf first = endOf second) \<and> \<not> (\<forall>x y. enjoys x \<longrightarrow> enjoys y \<longrightarrow> endOf x = endOf y \<longrightarrow> x = y)"
  using assms by metis

lemma augustines_love_of_beatitude_excludes_indifference_to_its_loss_and_explains_why_the_virtues_cannot_counsel_that_indifference:
  fixes lover :: "'person"
    and virtue happiness :: "'good"
    and loves :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and indifferent wantsHappinessToLast wantsLifeToLast :: "'person \<Rightarrow> bool"
  assumes actual: "loves lover virtue"
    and forTheEnd: "\<forall>p. loves p virtue \<longrightarrow> loves p happiness"
    and indifference: "\<forall>p. indifferent p \<longrightarrow> \<not> loves p happiness"
    and hold: "\<forall>p. loves p happiness \<longrightarrow> wantsHappinessToLast p"
    and life: "\<forall>p. wantsHappinessToLast p \<longrightarrow> wantsLifeToLast p"
  shows "(loves lover happiness \<and> \<not> indifferent lover \<and> wantsLifeToLast lover) \<and> (\<forall>p. indifferent p \<longrightarrow> \<not> loves p virtue) \<and> \<not> (\<forall>p. loves p virtue \<longrightarrow> indifferent p)"
  using assms by metis

lemma the_fruit_can_be_sought_for_its_own_worth_and_still_direct_the_seeker_to_the_inheritance_for_which_it_bears_fruit:
  fixes virtue inheritance :: "'good"
    and fruit sought loved ultimate :: "'good \<Rightarrow> bool"
    and forEnd :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes paul: "fruit virtue"
    and gloss: "\<forall>x. fruit x \<longrightarrow> sought x"
    and affection: "\<forall>x. sought x \<longrightarrow> loved x"
    and harvest: "\<forall>x. fruit x \<longrightarrow> forEnd x inheritance"
    and different: "inheritance \<noteq> virtue"
    and finalRest: "\<forall>x y. ultimate x \<longrightarrow> forEnd x y \<longrightarrow> y = x"
  shows "(fruit virtue \<and> sought virtue \<and> loved virtue) \<and> (forEnd virtue inheritance \<and> \<not> ultimate virtue) \<and> \<not> (\<forall>x. loved x \<longrightarrow> ultimate x) \<and> (\<exists>alternative::'good \<Rightarrow> bool. forEnd virtue inheritance \<and> \<not> alternative virtue)"
proof -
 note worth = ambrosian_fruit_argument_reaches_intrinsic_love[where virtue=virtue and fruit=fruit and soughtForItself=sought and lovedForItself=loved, OF paul gloss affection]
 have onward: "forEnd virtue inheritance" using harvest paul by blast
 have rest: "\<And>x y. ultimate x \<Longrightarrow> forEnd x y \<Longrightarrow> y=x" using finalRest by blast
 note result = virtue_can_be_loved_for_itself_without_final_enjoyment[where virtue=virtue and beatitude=inheritance and loved_for_itself=loved and enjoyed=ultimate and referred=forEnd, OF worth onward different rest]
 have alt: "\<exists>alternative. forEnd virtue inheritance \<and> \<not> alternative virtue" by (rule exI[of _ "\<lambda>x. False"]; use onward in simp)
 show ?thesis using paul gloss worth result onward alt by blast
qed

lemma the_spiritual_delight_a_virtue_gives_its_possessor_does_not_make_the_virtue_the_last_end_of_the_delight:
  fixes possessor :: "'person"
    and virtue beatitude :: "'good"
    and has delights :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and loved ultimate :: "'good \<Rightarrow> bool"
    and forEnd :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes possession: "has possessor virtue"
    and holyJoy: "\<forall>p. has p virtue \<longrightarrow> delights p virtue"
    and intrinsic: "\<forall>x. delights possessor x \<longrightarrow> loved x"
    and onward: "forEnd virtue beatitude"
    and distinct: "beatitude \<noteq> virtue"
    and finalRest: "\<forall>x y. ultimate x \<longrightarrow> forEnd x y \<longrightarrow> y = x"
  shows "(has possessor virtue \<and> delights possessor virtue \<and> loved virtue) \<and> (forEnd virtue beatitude \<and> \<not> ultimate virtue) \<and> \<not> (\<forall>x. delights possessor x \<longrightarrow> ultimate x)"
proof -
 have joy: "delights possessor virtue" using holyJoy possession by blast
 have worth: "loved virtue" using intrinsic joy by blast
 have rest: "\<And>x y. ultimate x \<Longrightarrow> forEnd x y \<Longrightarrow> y=x" using finalRest by blast
 note ordered = virtue_can_be_loved_for_itself_without_final_enjoyment[where virtue=virtue and beatitude=beatitude and loved_for_itself=loved and enjoyed=ultimate and referred=forEnd, OF worth onward distinct rest]
 show ?thesis using joy possession ordered onward by blast
qed

lemma a_thing_can_be_learned_through_a_sign_without_being_employed_as_a_sign_itself:
  fixes token object :: "'item"
    and real employed sign :: "'item \<Rightarrow> bool"
    and teaches :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes instruction: "teaches token object"
    and medium: "\<forall>x y. teaches x y \<longrightarrow> employed x \<and> real y"
    and use: "\<forall>x. sign x \<longleftrightarrow> employed x"
    and bearer: "\<forall>x. employed x \<longrightarrow> real x"
    and ordinary: "\<not> employed object"
  shows "(sign token \<and> real token \<and> real object \<and> \<not> sign object) \<and> (\<forall>x. sign x \<longrightarrow> real x) \<and> \<not> (\<forall>x. real x \<longrightarrow> sign x) \<and> \<not> (\<forall>x y. teaches x y \<longrightarrow> sign y)"
proof -
 have item: "real object" and tokenUse: "employed token" using medium instruction by blast+
 have plain: "\<not> sign object" using ordinary use by blast
 have signIsThing: "\<And>x. sign x \<Longrightarrow> real x" using use bearer by blast
 have unused: "\<exists>x. real x \<and> \<not> sign x" using item plain by blast
 note inclusion = things_extend_beyond_signs[where thing=real and sign=sign, OF _ unused]
 show ?thesis using inclusion signIsThing tokenUse use instruction item plain by blast
qed

lemma the_rational_subjects_who_use_and_enjoy_can_be_directed_to_the_same_end_as_the_things_that_help_them:
  fixes human angel :: "'subject"
    and supreme means :: "'good"
    and uses enjoys :: "'subject \<Rightarrow> 'good \<Rightarrow> bool"
    and assists makesBlessed :: "'good \<Rightarrow> bool"
    and aimsAt :: "'good \<Rightarrow> 'good"
  assumes participants: "enjoys human supreme \<and> enjoys angel supreme"
    and pilgrim: "uses human means"
    and way: "assists means \<and> aimsAt means = supreme"
    and rest: "makesBlessed supreme"
    and difference: "means \<noteq> supreme"
  shows "(\<exists>p. uses p means \<and> enjoys p (aimsAt means)) \<and> (enjoys angel supreme \<and> makesBlessed supreme) \<and> (assists means \<and> means \<noteq> aimsAt means) \<and> \<not> (\<forall>x. assists x \<longrightarrow> aimsAt x = x)"
  using assms by metis

lemma an_understood_created_thing_can_conduct_the_mind_to_an_eternal_object_while_remaining_outside_the_ultimate_end_of_enjoyment:
  fixes temporal eternalGood :: "'good"
    and changes immutable finalEnjoyment understood :: "'good \<Rightarrow> bool"
    and leadsTo :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes creature: "changes temporal"
    and divine: "immutable eternalGood"
    and different: "\<forall>x. changes x \<longrightarrow> \<not> immutable x"
    and endRule: "\<forall>x. finalEnjoyment x \<longrightarrow> immutable x"
    and sign: "leadsTo temporal eternalGood"
    and access: "understood temporal"
    and reading: "\<forall>x y. understood x \<longrightarrow> leadsTo x y \<longrightarrow> understood y"
  shows "(understood eternalGood \<and> temporal \<noteq> eternalGood \<and> \<not> finalEnjoyment temporal) \<and> \<not> (\<forall>x y. leadsTo x y \<longrightarrow> finalEnjoyment x)"
proof -
 note out = mutable_creatures_cannot_terminate_ultimate_enjoyment[where creature=temporal and changes=changes and immutable=immutable and finalEnjoyment=finalEnjoyment, OF creature different endRule]
 show ?thesis using out creature divine different sign access reading by metis
qed

lemma greater_present_participation_can_help_the_pilgrim_bear_the_journey_and_make_its_completion_more_ardently_desired:
  fixes less more :: "'stage"
    and divineGood :: "'good"
    and pointsToward :: "'stage \<Rightarrow> 'good"
    and participation endurance longing :: "'stage \<Rightarrow> nat"
  assumes oneEnd: "pointsToward less = divineGood \<and> pointsToward more = divineGood"
    and greater: "participation less < participation more"
    and comparison: "\<forall>x y. participation x < participation y \<longrightarrow> endurance x < endurance y \<and> longing x < longing y"
  shows "(pointsToward less = pointsToward more \<and> endurance less < endurance more \<and> longing less < longing more) \<and> \<not> (\<forall>x y. endurance x < endurance y \<longrightarrow> longing y \<le> longing x)"
proof -
 have effects: "endurance less < endurance more" "longing less < longing more" using comparison greater by blast+
 have opp: "\<not> longing more \<le> longing less" using effects(2) by simp
 show ?thesis using oneEnd effects opp by metis
qed

lemma the_two_senses_of_enjoying_with_love_or_with_delight_are_both_distinguished_from_final_rest_in_the_thing_used:
  fixes means endGood :: "'good"
    and loved present delightful proper :: "'good \<Rightarrow> bool"
    and referred :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes affection: "loved means"
    and here: "present means"
    and accompanies: "\<forall>x. loved x \<longrightarrow> present x \<longrightarrow> delightful x"
    and further: "referred means endGood"
    and distinct: "endGood \<noteq> means"
    and terminal: "\<forall>x y. proper x \<longrightarrow> referred x y \<longrightarrow> y = x"
  shows "(loved means \<and> delightful means \<and> \<not> proper means) \<and> \<not> (\<forall>x. loved x \<longrightarrow> proper x) \<and> \<not> (\<forall>x. delightful x \<longrightarrow> proper x)"
proof -
 have glad: "delightful means" using affection here accompanies by blast
 note distinction = pleasant_means_can_lack_proper_enjoyment[where means=means and finalGood=endGood and delights=delightful and properlyEnjoys=proper and referred=referred, OF glad further distinct terminal]
 show ?thesis using distinction affection glad by blast
qed

lemma the_exception_in_the_latin_expression_to_philemon_distinguishes_paul_hoping_in_god_from_rejoicing_over_a_brothers_response:
  fixes philemon lord :: "'good"
    and loved fulfilledRequest rejoicesOver :: "'good \<Rightarrow> bool"
    and endOfLove :: "'good \<Rightarrow> 'good"
  assumes friend: "loved philemon"
    and qualifier: "endOfLove philemon = lord"
    and different: "lord \<noteq> philemon"
    and answer: "fulfilledRequest philemon"
    and gloss: "\<forall>p. fulfilledRequest p \<longrightarrow> rejoicesOver p"
  shows "(rejoicesOver philemon \<and> loved philemon \<and> endOfLove philemon \<noteq> philemon) \<and> \<not> (\<forall>p. rejoicesOver p \<longrightarrow> endOfLove p = p)"
proof -
 note scope = loving_a_neighbor_in_god[where neighbor=philemon and god=lord and loved=loved and end_of_love=endOfLove, OF friend qualifier different]
 show ?thesis using scope answer gloss by blast
qed

lemma every_good_the_creature_can_offer_is_already_god_or_comes_from_him_and_cannot_supply_a_good_he_lacks:
  fixes god :: "'good"
    and ours fromGod neededFromUs :: "'good \<Rightarrow> bool"
    and loves uses enjoys needs :: "bool"
  assumes origine: "\<forall>x. ours x \<longrightarrow> x = god \<or> fromGod x"
    and selfEnough: "\<not> neededFromUs god"
    and sourceEnough: "\<forall>x. fromGod x \<longrightarrow> \<not> neededFromUs x"
    and gain: "needs \<longrightarrow> (\<exists>x. ours x \<and> neededFromUs x)"
    and love: "loves"
    and division: "loves \<longrightarrow> uses \<or> enjoys"
    and condition: "enjoys \<longrightarrow> needs"
  shows "(\<forall>x. ours x \<longrightarrow> \<not> neededFromUs x) \<and> (uses \<and> \<not> enjoys) \<and> \<not> needs"
proof -
 have independent: "\<And>x. ours x \<Longrightarrow> \<not> neededFromUs x" using origine selfEnough sourceEnough by blast
 have no: "\<not> needs" using independent gain by blast
 note result = divine_use_from_independence[where loves=loves and uses=uses and enjoys=enjoys and needs=needs, OF love division condition no]
 show ?thesis using independent result no by blast
qed

lemma the_sinner_can_remain_good_insofar_as_he_exists_while_a_defect_diminishes_his_good_and_leaves_him_subject_to_judgment:
  fixes sinner :: "'being"
    and existing receivesBeing goodInNature deficient justlyJudged :: "'being \<Rightarrow> bool"
    and integrity dueIntegrity :: "'being \<Rightarrow> nat"
  assumes creature: "existing sinner"
    and source: "\<forall>x. existing x \<longrightarrow> receivesBeing x"
    and goodness: "\<forall>x. receivesBeing x \<longrightarrow> goodInNature x"
    and fault: "deficient sinner"
    and privation: "\<forall>x. deficient x \<longrightarrow> integrity x < dueIntegrity x"
    and justice: "\<forall>x. deficient x \<longrightarrow> justlyJudged x"
  shows "(goodInNature sinner \<and> integrity sinner < dueIntegrity sinner \<and> justlyJudged sinner) \<and> \<not> (\<forall>x. deficient x \<longrightarrow> \<not> existing x) \<and> \<not> (\<forall>x. goodInNature x \<longrightarrow> dueIntegrity x \<le> integrity x)"
proof -
 have good: "goodInNature sinner" using creature source goodness by blast
 have lack: "integrity sinner < dueIntegrity sinner" using fault privation by blast
 have less: "\<not> dueIntegrity sinner \<le> integrity sinner" using lack by simp
 show ?thesis using creature fault good lack less justice by blast
qed

lemma the_prohibition_of_placing_final_hope_in_a_human_being_applies_to_self_as_well_as_neighbor:
  fixes self neighbor :: "'person"
    and human mayPlaceHope ultimate :: "'person \<Rightarrow> bool"
  assumes people: "human self \<and> human neighbor"
    and prophet: "\<forall>p. human p \<longrightarrow> \<not> mayPlaceHope p"
    and test: "\<forall>p. ultimate p \<longrightarrow> mayPlaceHope p"
  shows "(\<not> ultimate self \<and> \<not> ultimate neighbor) \<and> (\<forall>p. human p \<longrightarrow> \<not> ultimate p)"
proof -
 have exclude: "\<And>p. human p \<Longrightarrow> \<not> ultimate p"
  using prohibited_final_hope_excludes_enjoying_the_neighbor_as_end[where mayPlaceHope=mayPlaceHope and finalRest=ultimate] prophet test by blast
 show ?thesis using people exclude by blast
qed

lemma the_qualification_concerning_a_virtue_which_is_god_leaves_the_creaturely_means_rule_intact:
  fixes createdVirtue charity god :: "'good"
    and lovedForItself enjoyed :: "'good \<Rightarrow> bool"
    and orderedTo :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes worth: "lovedForItself createdVirtue"
    and through: "orderedTo createdVirtue god"
    and different: "god \<noteq> createdVirtue"
    and endRule: "\<forall>x y. enjoyed x \<longrightarrow> orderedTo x y \<longrightarrow> y = x"
    and divineEnd: "enjoyed god"
  shows "(lovedForItself createdVirtue \<and> \<not> enjoyed createdVirtue) \<and> (charity = god \<longrightarrow> enjoyed charity) \<and> (charity = god \<longrightarrow> charity \<noteq> createdVirtue)"
proof -
 note ordinary = virtue_can_be_loved_for_itself_without_final_enjoyment[where virtue=createdVirtue and beatitude=god and loved_for_itself=lovedForItself and enjoyed=enjoyed and referred=orderedTo, OF worth through different endRule[rule_format]]
 show ?thesis using ordinary divineEnd different by blast
qed

lemma the_present_knowledge_in_which_the_will_rests_does_not_require_the_full_vision_expected_after_the_journey:
  fixes pilgrim :: "'person"
    and god :: "'good"
    and knows restsIn :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and adheres enjoys sees fullyEnjoys :: "'person \<Rightarrow> bool"
  assumes faith: "knows pilgrim god \<and> restsIn pilgrim god"
    and love: "\<forall>p. knows p god \<longrightarrow> restsIn p god \<longrightarrow> adheres p"
    and here: "\<not> sees pilgrim"
    and presentJoy: "\<forall>p. adheres p \<longrightarrow> enjoys p"
    and vision: "\<forall>p. fullyEnjoys p \<longrightarrow> sees p"
  shows "(knows pilgrim god \<and> enjoys pilgrim \<and> \<not> fullyEnjoys pilgrim) \<and> \<not> (\<forall>p. knows p god \<longrightarrow> restsIn p god \<longrightarrow> sees p)"
proof -
 have adheresNow: "adheres pilgrim" using faith love by blast
 note result = pilgrim_enjoyment_without_the_fullness_of_vision[where pilgrim=pilgrim and adheres=adheres and enjoys=enjoys and sees=sees and fullyEnjoys=fullyEnjoys, OF adheresNow here presentJoy vision]
 show ?thesis using faith here result by blast
qed

lemma the_master_distinguishes_the_two_beneficiaries_of_neighborly_mercy_while_referring_both_divine_and_mutual_mercy_to_the_same_goodness:
  fixes god helper neighbor :: "'person"
    and act :: "'act"
    and mercyOf :: "'act \<Rightarrow> 'person"
    and serviceTo :: "'act \<Rightarrow> 'person \<Rightarrow> bool"
    and haveReward :: "'act \<Rightarrow> bool"
    and rewardOf :: "'act \<Rightarrow> 'person"
    and endOfMercy :: "'person \<Rightarrow> 'person"
    and receivesEnjoyment :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes purpose: "serviceTo act neighbor"
    and gift: "haveReward act"
    and highest: "\<forall>a. haveReward a \<longrightarrow> receivesEnjoyment (mercyOf a) (rewardOf a)"
    and giver: "mercyOf act = helper"
    and good: "rewardOf act = god"
    and common: "endOfMercy god = god \<and> endOfMercy helper = god"
    and divineMercy: "receivesEnjoyment neighbor (endOfMercy god)"
  shows "(serviceTo act neighbor \<and> receivesEnjoyment helper god \<and> receivesEnjoyment neighbor god) \<and> (endOfMercy helper = endOfMercy god) \<and> (\<exists>a. serviceTo a neighbor \<and> receivesEnjoyment (mercyOf a) (rewardOf a))"
proof -
 have reward: "receivesEnjoyment helper god" using highest gift giver good by metis
 have receive: "receivesEnjoyment neighbor god" using common divineMercy by simp
 have old: "\<exists>a. serviceTo a neighbor \<and> receivesEnjoyment (mercyOf a) (rewardOf a)"
  using reward_to_the_merciful_can_accompany_the_neighbors_benefit[where mercy=act and aidsNeighbor="\<lambda>a. serviceTo a neighbor" and rewarded=haveReward and benefitsGiver="\<lambda>a. receivesEnjoyment (mercyOf a) (rewardOf a)"] purpose gift highest by blast
 show ?thesis using purpose reward receive common old by simp
qed

lemma excluding_every_present_joy_in_the_reality_would_conflict_with_the_adherence_by_which_the_pilgrim_already_enjoys_god:
  fixes pilgrim :: "'person"
    and hopes adheres enjoys joyInObject :: "'person \<Rightarrow> bool"
  assumes hope: "hopes pilgrim"
    and love: "adheres pilgrim"
    and firstRule: "\<forall>p. adheres p \<longrightarrow> enjoys p"
    and secondRule: "\<forall>p. enjoys p \<longrightarrow> joyInObject p"
  shows "(enjoys pilgrim \<and> joyInObject pilgrim) \<and> \<not> (\<forall>p. hopes p \<longrightarrow> \<not> joyInObject p) \<and> ((\<not> joyInObject pilgrim) \<longrightarrow> \<not> enjoys pilgrim)"
  using assms by metis

lemma intrinsic_love_would_entail_enjoyment_for_the_virtues_only_if_the_unqualified_definition_were_sufficient:
  fixes virtue god :: "'good"
    and intrinsicallyLoved finallyEnjoyed :: "'good \<Rightarrow> bool"
    and ordered :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes worth: "intrinsicallyLoved virtue"
    and means: "ordered virtue god"
    and other: "god \<noteq> virtue"
    and criterion: "\<forall>x y. finallyEnjoyed x \<longrightarrow> ordered x y \<longrightarrow> y = x"
  shows "((\<forall>x. intrinsicallyLoved x \<longrightarrow> finallyEnjoyed x) \<longrightarrow> finallyEnjoyed virtue) \<and> (intrinsicallyLoved virtue \<and> \<not> finallyEnjoyed virtue) \<and> \<not> (\<forall>x. intrinsicallyLoved x \<longrightarrow> finallyEnjoyed x)"
proof -
 note counterexample = virtue_can_be_loved_for_itself_without_final_enjoyment[where virtue=virtue and beatitude=god and loved_for_itself=intrinsicallyLoved and enjoyed=finallyEnjoyed and referred=ordered, OF worth means other criterion[rule_format]]
 show ?thesis using worth counterexample by blast
qed

lemma the_fruit_designation_supports_intrinsic_love_independently_of_whether_a_witness_explicitly_denies_the_name_of_works:
  fixes print digital :: "'witness"
    and virtue :: "'good"
    and namesWorks namesFruit :: "'witness \<Rightarrow> 'good \<Rightarrow> bool"
    and sought loved :: "'good \<Rightarrow> bool"
  assumes printed: "\<not> namesWorks print virtue \<and> namesFruit print virtue"
    and electronic: "namesWorks digital virtue \<and> namesFruit digital virtue"
    and gloss: "\<forall>x. namesFruit print x \<longrightarrow> sought x"
    and love: "\<forall>x. sought x \<longrightarrow> loved x"
  shows "(loved virtue \<and> namesFruit print virtue \<and> namesFruit digital virtue) \<and> print \<noteq> digital \<and> \<not> (\<forall>w x. namesFruit w x \<longrightarrow> \<not> namesWorks w x)"
proof -
 note intrinsic = ambrosian_fruit_argument_reaches_intrinsic_love[where virtue=virtue and fruit="namesFruit print" and soughtForItself=sought and lovedForItself=loved]
 show ?thesis using intrinsic printed electronic gloss love by metis
qed

end
