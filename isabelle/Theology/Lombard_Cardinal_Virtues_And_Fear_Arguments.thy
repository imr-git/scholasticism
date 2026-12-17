theory Lombard_Cardinal_Virtues_And_Fear_Arguments
  imports Lombard_Perseverance_And_Divine_Love_Arguments
begin

lemma the_cessation_of_misery_ends_almsgiving_without_ending_justice:
  fixes glory :: "'state"
    and misery givesRelief subjectToGod just :: "'state \<Rightarrow> bool"
  assumes blessed: "\<not> misery glory"
    and relief: "\<forall>s. givesRelief s \<longrightarrow> misery s"
    and order: "subjectToGod glory"
    and justice: "\<forall>s. subjectToGod s \<longrightarrow> just s"
  shows "just glory \<and> \<not> givesRelief glory"
  using assms by metis

lemma prudence_can_order_goods_even_where_practical_danger_has_ceased:
  fixes glory :: "'state"
    and ordersGoods prudent danger :: "'state \<Rightarrow> bool"
  assumes ranking: "ordersGoods glory"
    and wise: "\<forall>s. ordersGoods s \<longrightarrow> prudent s"
    and secure: "\<not> danger glory"
  shows "prudent glory \<and> \<not> (\<forall>s. prudent s \<longrightarrow> danger s)"
  using assms by metis

lemma retention_of_reverence_preserves_a_use_of_fear_after_risk_of_separation_ceases:
  fixes glory :: "'state"
    and reverence giftFear separationRisk :: "'state \<Rightarrow> bool"
  assumes submission: "reverence glory"
    and useOfGift: "\<forall>s. reverence s \<longrightarrow> giftFear s"
    and security: "\<not> separationRisk glory"
  shows "giftFear glory \<and> \<not> (\<forall>s. giftFear s \<longrightarrow> separationRisk s)"
  using assms by metis

lemma servile_and_initial_fear_can_both_be_beginnings_without_coexisting_with_wisdom_in_the_same_way:
  fixes servile initial :: "'fear"
    and beginning coexistsWithWisdom prepares belongsToWisdom :: "'fear \<Rightarrow> bool"
  assumes first: "prepares servile"
    and second: "belongsToWisdom initial"
    and preparation: "\<forall>f. prepares f \<longrightarrow> beginning f"
    and inception: "\<forall>f. belongsToWisdom f \<longrightarrow> beginning f \<and> coexistsWithWisdom f"
    and departure: "\<not> coexistsWithWisdom servile"
  shows "(beginning servile \<and> beginning initial) \<and> servile \<noteq> initial"
  using assms by metis

lemma natural_aversion_to_death_in_christ_need_not_be_servile_fear:
  fixes christ :: "'person"
    and fearsPain fearsCondemnation servile :: "'person \<Rightarrow> bool"
  assumes nature: "fearsPain christ"
    and innocence: "\<not> fearsCondemnation christ"
    and criterion: "\<forall>p. servile p \<longrightarrow> fearsCondemnation p"
  shows "fearsPain christ \<and> \<not> (\<forall>p. fearsPain p \<longrightarrow> servile p)"
  using assms by metis

lemma bedes_two_names_and_the_fourfold_account_group_fears_differently:
  fixes servile initial :: "'kind"
    and classification :: "'kind \<Rightarrow> 'name"
  assumes distinct: "servile \<noteq> initial"
    and commonName: "classification servile = classification initial"
  shows "\<not> (\<forall>x y. classification x = classification y \<longrightarrow> x = y)"
  using assms by metis

lemma several_named_gifts_can_be_distributed_by_the_one_spirit:
  fixes wisdom understanding :: "'gift"
    and spirit :: "'giver"
    and distributor :: "'gift \<Rightarrow> 'giver"
  assumes distinct: "wisdom \<noteq> understanding"
    and wisdomGift: "distributor wisdom = spirit"
    and understandingGift: "distributor understanding = spirit"
  shows "(\<exists>x y. x \<noteq> y \<and> distributor x = distributor y) \<and> \<not> (\<forall>x y. distributor x = distributor y \<longrightarrow> x = y)"
  using assms by metis

lemma the_fear_of_punishment_excluded_by_perfect_charity_and_the_chaste_fear_praised_by_the_psalm_have_different_objects:
  fixes lover :: "'person"
    and penal chaste :: "'fear"
    and persists :: "'person \<Rightarrow> 'fear \<Rightarrow> bool"
    and concernsPenalty seeksCommunion :: "'fear \<Rightarrow> bool"
  assumes fearOfPenalty: "concernsPenalty penal"
    and desireForGood: "seeksCommunion chaste"
    and perfectLove: "\<not> persists lover penal"
    and psalm: "persists lover chaste"
  shows "(concernsPenalty penal \<and> \<not> persists lover penal) \<and> (seeksCommunion chaste \<and> persists lover chaste) \<and> penal \<noteq> chaste"
  using assms by metis

lemma the_angelic_possession_of_the_seven_gifts_refutes_their_necessary_incompatibility_with_glory:
  fixes angel saint :: "'recipient"
    and seven :: "'gift \<Rightarrow> bool"
    and glorified :: "'recipient \<Rightarrow> bool"
    and holds :: "'recipient \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes angelicGlory: "glorified angel"
    and ambrose: "\<forall>g. seven g \<longrightarrow> holds angel g"
    and humanGlory: "glorified saint"
    and commonGifts: "\<forall>x g. glorified x \<longrightarrow> seven g \<longrightarrow> holds angel g \<longrightarrow> holds x g"
  shows "(\<exists>x. glorified x \<and> (\<forall>g. seven g \<longrightarrow> holds x g)) \<and> (\<forall>g. seven g \<longrightarrow> holds saint g) \<and> \<not> (\<forall>x. glorified x \<longrightarrow> (\<exists>g. seven g \<and> \<not> holds x g))"
  using assms by blast

lemma the_spirit_resting_on_the_shoot_of_jesse_supports_each_gift_in_christ_including_fear:
  fixes christ :: "'person"
    and fear :: "'gift"
    and shoot :: "'person \<Rightarrow> bool"
    and seven :: "'gift \<Rightarrow> bool"
    and restsOn possessed :: "'person \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes messianic: "shoot christ"
    and isaiah: "\<forall>p g. shoot p \<longrightarrow> seven g \<longrightarrow> restsOn p g"
    and reading: "\<forall>p g. restsOn p g \<longrightarrow> possessed p g"
    and lastGift: "seven fear"
  shows "(\<forall>g. seven g \<longrightarrow> possessed christ g) \<and> possessed christ fear \<and> \<not> (\<forall>p. shoot p \<longrightarrow> \<not> possessed p fear)"
  using assms by blast

lemma the_cessation_of_fear_of_punishment_and_of_offense_does_not_entail_the_cessation_of_charity:
  fixes glory :: "'state"
    and fearsPenalty fearsOffense charity knowsGod :: "'state \<Rightarrow> bool"
  assumes first: "\<not> fearsPenalty glory"
    and second: "\<not> fearsOffense glory"
    and completion: "knowsGod glory"
    and wisdom: "\<forall>s. knowsGod s \<longrightarrow> charity s"
  shows "(\<not> fearsPenalty glory \<and> \<not> fearsOffense glory) \<and> charity glory \<and> \<not> (\<forall>s. charity s \<longrightarrow> fearsPenalty s \<or> fearsOffense s)"
  using assms by blast

lemma the_approach_to_the_temple_and_entry_into_the_house_distinguish_the_two_stages_of_fear:
  fixes journey arrival :: "'state"
    and towardTemple entersHouse protectiveFear friend :: "'state \<Rightarrow> bool"
  assumes approach: "towardTemple journey"
    and advance: "\<forall>s. towardTemple s \<longrightarrow> protectiveFear s"
    and promise: "entersHouse arrival"
    and fulfilled: "\<forall>s. entersHouse s \<longrightarrow> friend s"
    and perfectLove: "\<forall>s. friend s \<longrightarrow> \<not> protectiveFear s"
  shows "(protectiveFear journey \<and> \<not> protectiveFear arrival) \<and> journey \<noteq> arrival \<and> \<not> (\<forall>s. entersHouse s \<longrightarrow> protectiveFear s)"
  using assms by blast

lemma denying_every_use_of_fear_in_glory_would_exclude_the_full_sevenfold_gift:
  fixes blessed :: "'recipient"
    and fear :: "'gift"
    and seven :: "'gift \<Rightarrow> bool"
    and holds :: "'recipient \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes lastGift: "seven fear"
    and cessation: "\<not> holds blessed fear"
  shows "(\<exists>g. seven g \<and> \<not> holds blessed g) \<and> \<not> (\<forall>g. seven g \<longrightarrow> holds blessed g)"
  using assms by blast

lemma retaining_reverence_answers_the_missing_gift_objection_without_retaining_fear_of_offense:
  fixes fear :: "'gift"
    and glory :: "'state"
    and seven :: "'gift \<Rightarrow> bool"
    and holds :: "'state \<Rightarrow> 'gift \<Rightarrow> bool"
    and reverence separationRisk fearsOffense :: "'state \<Rightarrow> bool"
  assumes otherGifts: "\<forall>g. seven g \<longrightarrow> g \<noteq> fear \<longrightarrow> holds glory g"
    and submission: "reverence glory"
    and useOfGift: "\<forall>s. reverence s \<longrightarrow> holds s fear"
    and security: "\<not> separationRisk glory"
    and innocence: "\<not> fearsOffense glory"
  shows "(\<forall>g. seven g \<longrightarrow> holds glory g) \<and> holds glory fear \<and> (\<not> fearsOffense glory \<and> \<not> separationRisk glory) \<and> \<not> (\<forall>s. holds s fear \<longrightarrow> separationRisk s)"
proof -
 have retained: "holds glory fear \<and> \<not> (\<forall>s. holds s fear \<longrightarrow> separationRisk s)"
   by (rule retention_of_reverence_preserves_a_use_of_fear_after_risk_of_separation_ceases[where glory=glory and reverence=reverence and giftFear="\<lambda>s. holds s fear" and separationRisk=separationRisk, OF submission useOfGift security])
 show ?thesis using retained otherGifts security innocence by metis
qed

lemma the_effect_only_reading_of_fear_and_the_reading_of_a_persisting_gift_differ_despite_their_common_effect:
  fixes lombard effectOnly :: "'reading"
    and reverence giftInItself :: "'reading \<Rightarrow> bool"
  assumes shared: "reverence lombard \<and> reverence effectOnly"
    and habit: "giftInItself lombard"
    and restricted: "\<not> giftInItself effectOnly"
  shows "lombard \<noteq> effectOnly \<and> \<not> (\<forall>x. reverence x \<longrightarrow> giftInItself x) \<and> (\<exists>x. reverence x \<and> giftInItself x)"
  using assms by metis

lemma the_four_virtues_in_wisdom_can_be_recovered_under_two_different_latin_names:
  fixes sobriety prudence justice virtue :: "'name"
    and temperance prudential just strength :: "'virtue"
    and signifies :: "'name \<Rightarrow> 'virtue"
    and cited :: "'name \<Rightarrow> bool"
  assumes list: "cited sobriety \<and> cited prudence \<and> cited justice \<and> cited virtue"
    and first: "signifies sobriety = temperance"
    and second: "signifies prudence = prudential"
    and third: "signifies justice = just"
    and fourth: "signifies virtue = strength"
  shows "(\<exists>n. cited n \<and> signifies n = temperance) \<and> (\<exists>n. cited n \<and> signifies n = prudential) \<and> (\<exists>n. cited n \<and> signifies n = just) \<and> (\<exists>n. cited n \<and> signifies n = strength)"
  using assms by blast

lemma the_absence_of_the_occasions_for_four_earthly_exercises_does_not_by_itself_remove_every_virtue:
  fixes justice prudence fortitude temperance :: "'virtue"
    and earthlyAct earthlyOccasion presentInGlory :: "'virtue \<Rightarrow> bool"
  assumes conditions: "\<forall>v. earthlyAct v \<longrightarrow> earthlyOccasion v"
    and noEarthlyWork: "\<not> earthlyOccasion justice \<and> \<not> earthlyOccasion prudence \<and> \<not> earthlyOccasion fortitude \<and> \<not> earthlyOccasion temperance"
    and immortality: "presentInGlory justice"
  shows "(\<not> earthlyAct justice \<and> \<not> earthlyAct prudence \<and> \<not> earthlyAct fortitude \<and> \<not> earthlyAct temperance) \<and> \<not> (\<forall>v. \<not> earthlyAct v \<longrightarrow> \<not> presentInGlory v)"
  using assms by blast

lemma the_creator_whom_the_blessed_contemplate_is_the_ruler_in_subjection_to_whom_they_are_just:
  fixes glory :: "'state"
    and creator :: "'nature"
    and contemplates subjectTo :: "'state \<Rightarrow> 'nature \<Rightarrow> bool"
    and rules :: "'nature \<Rightarrow> bool"
    and misery givesRelief just :: "'state \<Rightarrow> bool"
  assumes vision: "contemplates glory creator"
    and government: "rules creator"
    and obedience: "\<forall>s n. contemplates s n \<longrightarrow> rules n \<longrightarrow> subjectTo s n"
    and criterion: "\<forall>s. subjectTo s creator \<longrightarrow> just s"
    and blessed: "\<not> misery glory"
    and relief: "\<forall>s. givesRelief s \<longrightarrow> misery s"
  shows "(contemplates glory creator \<and> subjectTo glory creator) \<and> just glory \<and> \<not> givesRelief glory"
proof -
 have submitted: "subjectTo glory creator" using vision government obedience by blast
 have enduring: "just glory \<and> \<not> givesRelief glory"
   by (rule the_cessation_of_misery_ends_almsgiving_without_ending_justice[where glory=glory and misery=misery and givesRelief=givesRelief and subjectToGod="\<lambda>s. subjectTo s creator" and just=just, OF blessed relief submitted criterion])
 show ?thesis using vision submitted enduring by blast
qed

lemma steadfast_adherence_and_ordered_delight_can_belong_to_glory_without_suffering_or_disordered_desire:
  fixes glory :: "'state"
    and adheres enjoysNoHarmfulDefect fortitude temperance suffers disorderedDesire :: "'state \<Rightarrow> bool"
  assumes steadfast: "adheres glory"
    and delight: "enjoysNoHarmfulDefect glory"
    and strength: "\<forall>s. adheres s \<longrightarrow> fortitude s"
    and moderation: "\<forall>s. enjoysNoHarmfulDefect s \<longrightarrow> temperance s"
    and blessed: "\<not> suffers glory \<and> \<not> disorderedDesire glory"
  shows "(fortitude glory \<and> temperance glory) \<and> \<not> (\<forall>s. fortitude s \<longrightarrow> suffers s) \<and> \<not> (\<forall>s. temperance s \<longrightarrow> disorderedDesire s)"
  using assms by blast

lemma a_choice_between_fortitude_and_its_present_exercise_misreads_the_four_pillars_of_the_veil:
  fixes heaven :: "'state"
    and ranksGoods prudent danger adheres strong :: "'state \<Rightarrow> bool"
  assumes heavenlyOrder: "ranksGoods heaven"
    and ordering: "\<forall>s. ranksGoods s \<longrightarrow> prudent s"
    and security: "\<not> danger heaven"
    and adherence: "adheres heaven"
    and fortitude: "\<forall>s. adheres s \<longrightarrow> strong s"
  shows "(prudent heaven \<and> strong heaven) \<and> \<not> (\<forall>s. prudent s \<longrightarrow> danger s) \<and> \<not> (\<forall>s. strong s \<longrightarrow> danger s)"
proof -
 have heavenly: "prudent heaven \<and> \<not> (\<forall>s. prudent s \<longrightarrow> danger s)"
   by (rule prudence_can_order_goods_even_where_practical_danger_has_ceased[where glory=heaven and ordersGoods=ranksGoods and prudent=prudent and danger=danger, OF heavenlyOrder ordering security])
 show ?thesis using heavenly security adherence fortitude by blast
qed

lemma a_virtue_can_have_some_exercises_of_the_way_and_all_its_exercises_of_glory_in_one_christ:
  fixes christ :: "'person"
    and earthly :: "'act"
    and ofGlory ofWay :: "'act \<Rightarrow> bool"
    and exercises :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
  assumes perfect: "\<forall>a. ofGlory a \<longrightarrow> exercises christ a"
    and way: "ofWay earthly"
    and temporal: "exercises christ earthly"
    and difference: "\<not> ofGlory earthly"
  shows "(\<forall>a. ofGlory a \<longrightarrow> exercises christ a) \<and> (\<exists>a. ofWay a \<and> exercises christ a) \<and> \<not> (\<forall>a. exercises christ a \<longrightarrow> ofGlory a)"
  using assms by blast

lemma the_truth_and_virtue_readings_of_wisdom_guide_the_reader_to_the_same_fourth_cardinal_virtue:
  fixes sobriety prudence justice virtue truth :: "'name"
    and temperance prudential just strength :: "'virtue"
    and signifies :: "'name \<Rightarrow> 'virtue"
    and firstList secondList :: "'name \<Rightarrow> bool"
  assumes firstWitness: "firstList sobriety \<and> firstList prudence \<and> firstList justice \<and> firstList virtue"
    and secondWitness: "secondList sobriety \<and> secondList prudence \<and> secondList justice \<and> secondList truth"
    and first: "signifies sobriety = temperance"
    and second: "signifies prudence = prudential"
    and third: "signifies justice = just"
    and usual: "signifies virtue = strength"
    and alternate: "signifies truth = strength"
    and distinctWords: "virtue \<noteq> truth"
  shows "(\<forall>x. x = temperance \<or> x = prudential \<or> x = just \<or> x = strength \<longrightarrow> (\<exists>n. firstList n \<and> signifies n = x) \<and> (\<exists>n. secondList n \<and> signifies n = x)) \<and> (virtue \<noteq> truth \<and> signifies virtue = signifies truth)"
proof -
 note one = the_four_virtues_in_wisdom_can_be_recovered_under_two_different_latin_names[where sobriety=sobriety and prudence=prudence and justice=justice and virtue=virtue and signifies=signifies and cited=firstList, OF firstWitness first second third usual]
 note two = the_four_virtues_in_wisdom_can_be_recovered_under_two_different_latin_names[where sobriety=sobriety and prudence=prudence and justice=justice and virtue=truth and signifies=signifies and cited=secondList, OF secondWitness first second third alternate]
 show ?thesis using one two distinctWords usual alternate by metis
qed

lemma justice_that_has_guided_the_mortal_life_can_endure_after_its_work_of_relief_has_ceased:
  fixes glory :: "'state"
    and justice :: "'virtue"
    and ledToEnd :: "'virtue \<Rightarrow> bool"
    and presentIn :: "'virtue \<Rightarrow> 'state \<Rightarrow> bool"
    and misery givesRelief subjectToGod :: "'state \<Rightarrow> bool"
  assumes guide: "ledToEnd justice"
    and blessed: "\<not> misery glory"
    and relief: "\<forall>s. givesRelief s \<longrightarrow> misery s"
    and order: "subjectToGod glory"
    and criterion: "\<forall>s. subjectToGod s \<longrightarrow> presentIn justice s"
  shows "(ledToEnd justice \<and> presentIn justice glory \<and> \<not> givesRelief glory) \<and> \<not> (\<forall>v. ledToEnd v \<longrightarrow> \<not> presentIn v glory)"
proof -
 have lasting: "presentIn justice glory \<and> \<not> givesRelief glory"
  by (rule the_cessation_of_misery_ends_almsgiving_without_ending_justice[where glory=glory and misery=misery and givesRelief=givesRelief and subjectToGod=subjectToGod and just="presentIn justice", OF blessed relief order criterion])
 show ?thesis using guide lasting by blast
qed

lemma calling_each_of_the_seven_a_virtue_does_not_identify_the_biblical_list_with_every_perfection_received_from_god:
  fixes justice fear :: "'quality"
    and enumerated infused goodAct gift virtue :: "'quality \<Rightarrow> bool"
  assumes perfections: "\<forall>q. enumerated q \<longrightarrow> goodAct q"
    and received: "\<forall>q. enumerated q \<longrightarrow> infused q"
    and genericVirtue: "\<forall>q. goodAct q \<longrightarrow> virtue q"
    and genericGift: "\<forall>q. infused q \<longrightarrow> gift q"
    and justiceCase: "infused justice \<and> goodAct justice \<and> \<not> enumerated justice"
    and fearInList: "enumerated fear"
  shows "(\<forall>q. enumerated q \<longrightarrow> gift q \<and> virtue q) \<and> (gift justice \<and> virtue justice \<and> \<not> enumerated justice) \<and> fear \<noteq> justice \<and> \<not> (\<forall>q. gift q \<longrightarrow> virtue q \<longrightarrow> enumerated q)"
  using assms by metis

lemma the_two_witnesses_to_isaiah_agree_about_fear_but_only_the_differentiated_reading_has_a_separate_place_for_piety:
  fixes piety fear :: "'gift"
    and firstFive greekLatin hebrew :: "'gift \<Rightarrow> bool"
  assumes different: "piety \<noteq> fear"
    and sixthName: "\<not> firstFive piety"
    and listSeven: "\<forall>g. greekLatin g \<longleftrightarrow> (firstFive g \<or> g = piety \<or> g = fear)"
    and repeatFear: "\<forall>g. hebrew g \<longleftrightarrow> (firstFive g \<or> g = fear)"
  shows "(greekLatin fear \<and> hebrew fear) \<and> (greekLatin piety \<and> \<not> hebrew piety) \<and> (\<forall>g. g \<noteq> piety \<longrightarrow> (greekLatin g \<longleftrightarrow> hebrew g)) \<and> \<not> (\<forall>g. greekLatin g \<longleftrightarrow> hebrew g)"
  using assms by metis

lemma a_change_in_the_referent_of_the_rod_leaves_the_sevenfold_endowment_of_the_flower_unchanged_in_jeromes_two_readings:
  fixes christ mary :: "'person"
    and unified marian :: "'reading"
    and rod flower :: "'reading \<Rightarrow> 'person"
    and fear :: "'gift"
    and seven :: "'gift \<Rightarrow> bool"
    and restsOn possessed :: "'person \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes persons: "mary \<noteq> christ"
    and oneRod: "rod unified = christ"
    and otherRod: "rod marian = mary"
    and flowers: "flower unified = christ \<and> flower marian = christ"
    and prophecy: "\<forall>r g. seven g \<longrightarrow> restsOn (flower r) g"
    and reading: "\<forall>p g. restsOn p g \<longrightarrow> possessed p g"
    and lastGift: "seven fear"
  shows "(rod unified \<noteq> rod marian \<and> flower unified = flower marian) \<and> (\<forall>g. seven g \<longrightarrow> possessed christ g) \<and> possessed christ fear \<and> \<not> (\<forall>r. rod r = flower r)"
proof -
 have identifying: "\<forall>p g. p = flower unified \<longrightarrow> seven g \<longrightarrow> restsOn p g" using prophecy by blast
 have title: "christ = flower unified" using flowers by simp
 note prior = the_spirit_resting_on_the_shoot_of_jesse_supports_each_gift_in_christ_including_fear[where christ=christ and fear=fear and shoot="\<lambda>p. p = flower unified" and seven=seven and restsOn=restsOn and possessed=possessed, OF title identifying reading lastGift]
 have different: "rod unified \<noteq> rod marian" using persons oneRod otherRod by simp
 have same: "flower unified = flower marian" using flowers by simp
 have apart: "rod marian \<noteq> flower marian" using persons otherRod flowers by simp
 have limit: "\<not> (\<forall>r. rod r = flower r)" using apart by blast
 show ?thesis using prior different same limit by blast
qed

lemma augustines_bristle_can_prepare_the_way_for_the_thread_without_remaining_while_the_thread_occupies_its_place:
  fixes earlier later :: "'stage"
    and bristle thread :: "'stage \<Rightarrow> bool"
    and servile initial :: "'fear"
    and beginning coexists prepares belongs :: "'fear \<Rightarrow> bool"
  assumes entry: "bristle earlier"
    and sewing: "thread later"
    and givesWay: "\<forall>t. thread t \<longrightarrow> \<not> bristle t"
    and first: "prepares servile"
    and second: "belongs initial"
    and preparation: "\<forall>f. prepares f \<longrightarrow> beginning f"
    and inception: "\<forall>f. belongs f \<longrightarrow> beginning f \<and> coexists f"
    and departure: "\<not> coexists servile"
  shows "(bristle earlier \<and> thread later \<and> \<not> bristle later \<and> earlier \<noteq> later) \<and> (beginning servile \<and> beginning initial) \<and> (servile \<noteq> initial \<and> \<not> (\<forall>f. beginning f \<longrightarrow> coexists f))"
proof -
 note kinds = servile_and_initial_fear_can_both_be_beginnings_without_coexisting_with_wisdom_in_the_same_way[where servile=servile and initial=initial and beginning=beginning and coexistsWithWisdom=coexists and prepares=prepares and belongsToWisdom=belongs, OF first second preparation inception departure]
 show ?thesis using entry sewing givesWay kinds departure by blast
qed

lemma the_two_wives_can_both_profess_fear_of_their_husbands_while_wishing_opposite_things_about_their_presence:
  fixes unfaithful faithful :: "'person"
    and penal chaste :: "'fear"
    and admitsFear fearsArrival fearsDeparture welcomes :: "'person \<Rightarrow> bool"
    and persists :: "'person \<Rightarrow> 'fear \<Rightarrow> bool"
    and concernsPenalty seeksCommunion :: "'fear \<Rightarrow> bool"
  assumes answers: "admitsFear unfaithful \<and> admitsFear faithful"
    and first: "fearsArrival unfaithful"
    and second: "fearsDeparture faithful"
    and burden: "\<forall>p. fearsArrival p \<longrightarrow> \<not> welcomes p"
    and presence: "\<forall>p. fearsDeparture p \<longrightarrow> welcomes p"
    and punishment: "concernsPenalty penal"
    and communion: "seeksCommunion chaste"
    and expelled: "\<not> persists faithful penal"
    and preserved: "persists faithful chaste"
  shows "(admitsFear unfaithful \<and> admitsFear faithful \<and> \<not> welcomes unfaithful \<and> welcomes faithful) \<and> (unfaithful \<noteq> faithful \<and> penal \<noteq> chaste) \<and> \<not> (\<forall>x y. admitsFear x \<longrightarrow> admitsFear y \<longrightarrow> (welcomes x \<longleftrightarrow> welcomes y))"
proof -
 have firstWife: "\<not> welcomes unfaithful" and secondWife: "welcomes faithful" using first second burden presence by blast+
 note scripture = the_fear_of_punishment_excluded_by_perfect_charity_and_the_chaste_fear_praised_by_the_psalm_have_different_objects[where lover=faithful and penal=penal and chaste=chaste and persists=persists and concernsPenalty=concernsPenalty and seeksCommunion=seeksCommunion, OF punishment communion expelled preserved]
 show ?thesis using answers firstWife secondWife scripture by blast
qed

lemma the_masters_test_of_believing_into_god_and_doing_good_well_excludes_merely_servile_fear_even_from_inchoate_charity:
  fixes beginner servant :: "'person"
    and hasCharity purelyServile assents trusts doesGood doesWell :: "'person \<Rightarrow> bool"
  assumes love: "hasCharity beginner"
    and motive: "purelyServile servant"
    and outward: "assents servant \<and> doesGood servant"
    and charity: "\<forall>p. hasCharity p \<longrightarrow> trusts p \<and> doesWell p"
    and servility: "\<forall>p. purelyServile p \<longrightarrow> \<not> trusts p \<and> \<not> doesWell p"
  shows "(trusts beginner \<and> doesWell beginner \<and> \<not> purelyServile beginner) \<and> (assents servant \<and> doesGood servant \<and> \<not> trusts servant \<and> \<not> doesWell servant) \<and> \<not> (\<forall>p. assents p \<longrightarrow> doesGood p \<longrightarrow> hasCharity p)"
  using assms by metis

lemma the_initial_fear_of_punishment_can_decrease_as_charity_grows_without_a_corresponding_loss_of_reverence:
  fixes early later :: "'stage"
    and dread :: "'stage \<Rightarrow> nat"
    and lovesJustice fearsOffence reveres :: "'stage \<Rightarrow> bool"
  assumes beginner: "lovesJustice early \<and> fearsOffence early"
    and penalty: "0 < dread early"
    and declines: "dread later < dread early"
    and love: "\<forall>t. lovesJustice t \<longrightarrow> reveres t"
    and persists: "reveres early \<longrightarrow> reveres later"
  shows "(lovesJustice early \<and> fearsOffence early \<and> 0 < dread early) \<and> (dread later < dread early \<and> reveres early \<and> reveres later) \<and> \<not> (\<forall>x y. dread y < dread x \<longrightarrow> \<not> reveres y)"
  using assms by metis

lemma the_culpable_fear_of_bodily_loss_in_the_fourfold_division_depends_on_the_fault_committed_to_avoid_it:
  fixes offender christ :: "'person"
    and fearsLoss abandonsRight worldly fearsCondemnation servile :: "'person \<Rightarrow> bool"
  assumes peril: "fearsLoss offender \<and> fearsLoss christ"
    and choice: "abandonsRight offender"
    and innocence: "\<not> abandonsRight christ"
    and world: "\<forall>p. worldly p \<longleftrightarrow> fearsLoss p \<and> abandonsRight p"
    and noSentence: "\<not> fearsCondemnation christ"
    and servileRule: "\<forall>p. servile p \<longrightarrow> fearsCondemnation p"
  shows "(worldly offender \<and> \<not> worldly christ) \<and> (fearsLoss christ \<and> \<not> (\<forall>p. fearsLoss p \<longrightarrow> servile p)) \<and> \<not> (\<forall>p. fearsLoss p \<longrightarrow> worldly p)"
proof -
 have threatened: "fearsLoss christ" using peril by blast
 note natural = natural_aversion_to_death_in_christ_need_not_be_servile_fear[where christ=christ and fearsPain=fearsLoss and fearsCondemnation=fearsCondemnation and servile=servile, OF threatened noSentence servileRule]
 show ?thesis using natural peril choice innocence world by blast
qed

lemma habitual_restraint_can_prepare_for_love_of_justice_before_the_good_previously_felt_as_hard_is_itself_loved:
  fixes early later :: "'stage"
    and dreads refrains repeats practices accustomed lovesJustice :: "'stage \<Rightarrow> bool"
  assumes penalty: "dreads early"
    and restraint: "\<forall>t. dreads t \<longrightarrow> refrains t"
    and repetition: "repeats early"
    and practice: "\<forall>t. refrains t \<longrightarrow> repeats t \<longrightarrow> practices t"
    and training: "\<forall>t. practices t \<longrightarrow> accustomed t"
    and burdensome: "\<not> lovesJustice early"
    and begins: "lovesJustice later"
  shows "(refrains early \<and> practices early \<and> accustomed early \<and> \<not> lovesJustice early) \<and> (lovesJustice later \<and> early \<noteq> later) \<and> \<not> (\<forall>t. accustomed t \<longrightarrow> lovesJustice t)"
  using assms by metis

lemma desiring_the_beloveds_presence_explains_fear_of_departure_without_making_punishment_its_motive:
  fixes faithful :: "'person"
    and lovesBeloved seeksPresence fearsDeparture fearsSentence :: "'person \<Rightarrow> bool"
  assumes love: "lovesBeloved faithful"
    and welcoming: "\<forall>p. lovesBeloved p \<longrightarrow> seeksPresence p"
    and loss: "\<forall>p. lovesBeloved p \<longrightarrow> fearsDeparture p"
    and uncondemned: "\<not> fearsSentence faithful"
  shows "(seeksPresence faithful \<and> fearsDeparture faithful \<and> \<not> fearsSentence faithful) \<and> \<not> (\<forall>p. fearsDeparture p \<longrightarrow> fearsSentence p) \<and> \<not> (\<forall>p. seeksPresence p \<longrightarrow> \<not> fearsDeparture p)"
  using assms by metis

end
