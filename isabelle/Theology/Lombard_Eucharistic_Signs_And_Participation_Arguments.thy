theory Lombard_Eucharistic_Signs_And_Participation_Arguments
  imports Lombard_Baptismal_Ministry_And_Confirmation_Arguments
begin

lemma an_initial_supper_after_food_is_compatible_with_an_apostolic_rule_of_fasting:
  fixes institution later :: "'celebration"
    and afterFood appropriatelyFasting :: "'celebration \<Rightarrow> bool"
  assumes supper: "afterFood institution"
    and apostolicOrder: "appropriatelyFasting later"
    and distinction: "\<forall>c. appropriatelyFasting c \<longrightarrow> \<not> afterFood c"
  shows "afterFood institution \<and> \<not> (\<forall>c. afterFood c)"
  using assms by metis

lemma the_body_received_and_the_unity_signified_are_distinguished_by_sacramental_containment:
  fixes body unity :: "'reality"
    and signifies contains :: "'reality \<Rightarrow> bool"
  assumes bodySign: "signifies body"
    and bodyPresent: "contains body"
    and churchSign: "signifies unity"
    and churchNotContained: "\<not> contains unity"
  shows "(signifies body \<and> contains body) \<and> (signifies unity \<and> \<not> contains unity) \<and> body \<noteq> unity"
  using assms by metis

lemma the_body_can_be_a_reality_of_one_sign_and_itself_a_sign_of_unity:
  fixes species body unity :: "'reality"
    and pointsTo :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes visible: "pointsTo species body"
    and ecclesial: "pointsTo body unity"
  shows "\<exists>r. pointsTo species r \<and> pointsTo r unity"
  using assms by metis

lemma an_unworthy_communicant_can_receive_the_contained_body_while_lacking_the_signified_union:
  fixes body unity :: "'reality"
    and signifies contains receives :: "'reality \<Rightarrow> bool"
  assumes bodilySign: "signifies body"
    and presence: "contains body"
    and ecclesialSign: "signifies unity"
    and uncontained: "\<not> contains unity"
    and underSpecies: "\<forall>x. contains x \<longrightarrow> receives x"
    and discord: "\<not> receives unity"
  shows "(receives body \<and> body \<noteq> unity) \<and> \<not> (\<forall>x. signifies x \<longrightarrow> receives x)"
proof -
  have earlier: "(signifies body \<and> contains body) \<and> (signifies unity \<and> \<not> contains unity) \<and> body \<noteq> unity"
    by (rule the_body_received_and_the_unity_signified_are_distinguished_by_sacramental_containment[where body=body and unity=unity and signifies=signifies and contains=contains, OF bodilySign presence ecclesialSign uncontained])
  show ?thesis using earlier underSpecies discord by blast
qed

lemma receiving_a_good_thing_to_ones_harm_does_not_make_the_received_thing_evil:
  fixes sacred :: "'object"
    and good harmfulReception :: "'object \<Rightarrow> bool"
  assumes holiness: "good sacred"
    and indignity: "harmfulReception sacred"
  shows "\<exists>x. harmfulReception x \<and> good x"
  using assms by metis

lemma the_two_senses_of_eating_allow_the_apparent_contradiction_in_both_directions:
  fixes member unworthy :: "'person"
    and sacramental spiritual :: "'person \<Rightarrow> bool"
  assumes joined: "spiritual member"
    and absent: "\<not> sacramental member"
    and external: "sacramental unworthy"
    and discord: "\<not> spiritual unworthy"
  shows "\<not> (\<forall>p. spiritual p \<longrightarrow> sacramental p) \<and> \<not> (\<forall>p. sacramental p \<longrightarrow> spiritual p)"
  using assms by metis

lemma the_order_of_sea_and_manna_supports_the_order_of_regeneration_and_eucharistic_food:
  fixes crossing manna baptism food :: "'stage"
    and prefigures :: "'stage \<Rightarrow> 'stage"
    and before :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes exodus: "before crossing manna"
    and interpreted: "\<forall>a b. before a b \<longrightarrow> before (prefigures a) (prefigures b)"
    and sea: "prefigures crossing = baptism"
    and bread: "prefigures manna = food"
  shows "before baptism food"
  using assms by metis

lemma a_prayer_in_the_liturgy_need_not_be_an_instituting_word_of_consecration:
  fixes institution intercession :: "'utterance"
    and partOfRite consecratory :: "'utterance \<Rightarrow> bool"
  assumes form: "consecratory institution"
    and prayer: "partOfRite intercession"
    and office: "\<not> consecratory intercession"
  shows "institution \<noteq> intercession \<and> \<not> (\<forall>u. partOfRite u \<longrightarrow> consecratory u)"
  using assms by metis

lemma the_earlier_figure_of_bread_and_wine_establishes_priority_in_figure:
  fixes offering mosaic :: "'rite"
    and date :: "'rite \<Rightarrow> nat"
    and foreshadowsEucharist belongsToMosaicOrder :: "'rite \<Rightarrow> bool"
  assumes figure: "foreshadowsEucharist offering"
    and law: "belongsToMosaicOrder mosaic"
    and earlier: "date offering < date mosaic"
  shows "(\<exists>r s. foreshadowsEucharist r \<and> belongsToMosaicOrder s \<and> date r < date s) \<and> offering \<noteq> mosaic"
proof
  show "\<exists>r s. foreshadowsEucharist r \<and> belongsToMosaicOrder s \<and> date r < date s"
    using figure law earlier by blast
  show "offering \<noteq> mosaic" using earlier by auto
qed

lemma receiving_the_source_of_grace_as_well_as_its_increase_exceeds_an_effect_only_account:
  fixes increase christ :: "'gift"
    and received aGraceEffect sourceOfGrace :: "'gift \<Rightarrow> bool"
  assumes increaseReceived: "received increase"
    and increaseIsGrace: "aGraceEffect increase"
    and communicant: "received christ"
    and source: "sourceOfGrace christ"
    and distinction: "\<forall>x. sourceOfGrace x \<longrightarrow> \<not> aGraceEffect x"
  shows "increase \<noteq> christ \<and> (\<exists>x. received x \<and> aGraceEffect x) \<and> \<not> (\<forall>x. received x \<longrightarrow> aGraceEffect x)"
  using assms by metis

lemma the_lamb_and_sea_point_to_distinct_gifts_through_the_blood_and_water_from_christs_side:
  fixes lamb sea :: "'figure"
    and blood water :: "'sign"
    and redemption ablution :: "'gift"
    and destroyer pursuers :: "'danger"
    and pointsTo :: "'figure \<Rightarrow> 'sign"
    and signifies :: "'sign \<Rightarrow> 'gift"
    and deliveredFrom :: "'figure \<Rightarrow> 'danger"
  assumes figures: "pointsTo lamb = blood \<and> pointsTo sea = water"
    and gifts: "signifies blood = redemption \<and> signifies water = ablution"
    and different: "redemption \<noteq> ablution"
    and exodus: "deliveredFrom lamb = destroyer \<and> deliveredFrom sea = pursuers"
    and dangers: "destroyer \<noteq> pursuers"
  shows "(signifies (pointsTo lamb) = redemption \<and> signifies (pointsTo sea) = ablution) \<and> blood \<noteq> water \<and> lamb \<noteq> sea \<and> deliveredFrom lamb \<noteq> deliveredFrom sea"
proof -
  have separate: "signifies blood \<noteq> signifies water \<and> blood \<noteq> water"
    by (rule redemption_and_cleansing_distinguish_the_two_signs_from_christs_side[where blood=blood and water=water and redemption=redemption and cleansing=ablution and signifies=signifies, OF gifts different])
  show ?thesis using separate figures gifts exodus dangers by metis
qed

lemma the_member_who_dies_before_eating_can_receive_the_benefit_of_the_unity_signified_by_the_eucharist:
  fixes departing :: "'person"
    and baptized incorporated diesInUnity receivesOrally participates sharesBenefit :: "'person \<Rightarrow> bool"
  assumes washing: "baptized departing"
    and membership: "\<forall>p. baptized p \<longrightarrow> incorporated p"
    and abides: "diesInUnity departing"
    and beforeMeal: "\<not> receivesOrally departing"
    and fellowship: "\<forall>p. incorporated p \<longrightarrow> diesInUnity p \<longrightarrow> participates p"
    and signified: "\<forall>p. participates p \<longrightarrow> sharesBenefit p"
  shows "(incorporated departing \<and> participates departing \<and> sharesBenefit departing \<and> \<not> receivesOrally departing) \<and> \<not> (\<forall>p. sharesBenefit p \<longrightarrow> receivesOrally p)"
  using assms by metis

lemma the_confession_at_the_table_names_an_ecclesial_unity_that_the_discordant_recipient_can_contradict:
  fixes species body unity :: "'reality"
    and person :: "'person"
    and pointsTo :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and communicates assentsToUnity seeksDivision maintainsUnity :: "'person \<Rightarrow> bool"
  assumes visible: "pointsTo species body"
    and ecclesial: "pointsTo body unity"
    and receives: "communicates person"
    and confession: "\<forall>p. communicates p \<longrightarrow> assentsToUnity p"
    and disorder: "seeksDivision person"
    and incompatible: "\<forall>p. seeksDivision p \<longrightarrow> \<not> maintainsUnity p"
  shows "(\<exists>r. pointsTo species r \<and> pointsTo r unity) \<and> (assentsToUnity person \<and> \<not> maintainsUnity person) \<and> \<not> (\<forall>p. assentsToUnity p \<longrightarrow> maintainsUnity p)"
proof -
 note sign = the_body_can_be_a_reality_of_one_sign_and_itself_a_sign_of_unity[where species=species and body=body and unity=unity and pointsTo=pointsTo, OF visible ecclesial]
 show ?thesis using sign receives confession disorder incompatible by blast
qed

lemma death_before_the_meal_and_discord_at_the_meal_supply_opposite_witnesses_about_the_two_modes_of_participation:
  fixes departing daily :: "'person"
    and baptized incorporated diesInUnity receivesOrally participates sharesBenefit discordant :: "'person \<Rightarrow> bool"
  assumes washing: "baptized departing"
    and membership: "\<forall>p. baptized p \<longrightarrow> incorporated p"
    and abides: "diesInUnity departing"
    and beforeMeal: "\<not> receivesOrally departing"
    and fellowship: "\<forall>p. incorporated p \<longrightarrow> diesInUnity p \<longrightarrow> participates p"
    and signified: "\<forall>p. participates p \<longrightarrow> sharesBenefit p"
    and dailyMeal: "receivesOrally daily"
    and division: "discordant daily"
    and exclusion: "\<forall>p. discordant p \<longrightarrow> \<not> participates p"
  shows "(departing \<noteq> daily \<and> sharesBenefit departing) \<and> \<not> (\<forall>p. participates p \<longrightarrow> receivesOrally p) \<and> \<not> (\<forall>p. receivesOrally p \<longrightarrow> participates p)"
proof -
 note death = the_member_who_dies_before_eating_can_receive_the_benefit_of_the_unity_signified_by_the_eucharist[where departing=departing and baptized=baptized and incorporated=incorporated and diesInUnity=diesInUnity and receivesOrally=receivesOrally and participates=participates and sharesBenefit=sharesBenefit, OF washing membership abides beforeMeal fellowship signified]
 have part: "participates departing" and benefit: "sharesBenefit departing" using death by blast+
 have excluded: "\<not> participates daily" using division exclusion by blast
 note neither = the_two_senses_of_eating_allow_the_apparent_contradiction_in_both_directions[where member=departing and unworthy=daily and sacramental=receivesOrally and spiritual=participates, OF part beforeMeal dailyMeal excluded]
 show ?thesis using neither benefit beforeMeal dailyMeal by metis
qed

lemma the_names_of_bread_and_wine_can_remain_with_the_appearances_after_the_named_substances_have_ceased_to_remain:
  fixes loaf cup :: "'appearance"
    and bread wine :: "'substance"
    and formerlyOf bearsNameOf :: "'appearance \<Rightarrow> 'substance \<Rightarrow> bool"
    and remains :: "'substance \<Rightarrow> bool"
  assumes former: "formerlyOf loaf bread \<and> formerlyOf cup wine"
    and retains: "\<forall>x s. formerlyOf x s \<longrightarrow> bearsNameOf x s"
    and conversion: "\<not> remains bread \<and> \<not> remains wine"
  shows "(bearsNameOf loaf bread \<and> \<not> remains bread) \<and> (bearsNameOf cup wine \<and> \<not> remains wine) \<and> \<not> (\<forall>x s. bearsNameOf x s \<longrightarrow> remains s)"
  using assms by metis

lemma an_appearance_can_remind_the_beholder_of_a_sacred_reality_without_the_sensible_appearance_being_that_reality:
  fixes appearance body :: "'thing"
    and seen considered sacred :: "'thing \<Rightarrow> bool"
    and signifies :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes sensible: "seen appearance"
    and further: "\<not> seen body"
    and meaning: "signifies appearance body"
    and thinking: "\<forall>s r. seen s \<longrightarrow> signifies s r \<longrightarrow> considered r"
    and holy: "sacred body"
  shows "(seen appearance \<and> considered body \<and> sacred body) \<and> appearance \<noteq> body \<and> \<not> (\<forall>s r. seen s \<longrightarrow> signifies s r \<longrightarrow> seen r)"
  using assms by metis

lemma the_spear_and_the_spiritual_food_in_jeromes_twofold_reading_do_not_alone_supply_the_ecclesial_identification:
  fixes crucified unity :: "'reality"
    and signifies contains :: "'reality \<Rightarrow> bool"
    and spiritualTermInFirst spiritualTermInSecond :: "'reality"
    and takenOrally :: "'reality \<Rightarrow> bool"
  assumes bodilySign: "signifies crucified"
    and present: "contains crucified"
    and ecclesial: "signifies unity"
    and uncontained: "\<not> contains unity"
    and master: "spiritualTermInFirst = unity"
    and food: "takenOrally spiritualTermInSecond"
    and community: "\<not> takenOrally unity"
  shows "(signifies crucified \<and> contains crucified \<and> signifies unity \<and> \<not> contains unity) \<and> crucified \<noteq> unity \<and> spiritualTermInFirst \<noteq> spiritualTermInSecond"
proof -
 note distinction = the_body_received_and_the_unity_signified_are_distinguished_by_sacramental_containment[where body=crucified and unity=unity and signifies=signifies and contains=contains, OF bodilySign present ecclesial uncontained]
 show ?thesis using distinction master food community by metis
qed

lemma failure_of_salutary_effect_in_the_unworthy_recipient_does_not_remove_the_reality_of_the_body_received:
  fixes body unity :: "'reality"
    and signifies contains receives :: "'reality \<Rightarrow> bool"
    and salutaryEffect :: "bool"
  assumes bodilySign: "signifies body"
    and presence: "contains body"
    and ecclesialSign: "signifies unity"
    and uncontained: "\<not> contains unity"
    and underSpecies: "\<forall>x. contains x \<longrightarrow> receives x"
    and discord: "\<not> receives unity"
    and fruit: "salutaryEffect \<longrightarrow> receives unity"
  shows "(receives body \<and> body \<noteq> unity \<and> \<not> salutaryEffect) \<and> \<not> (receives body \<longrightarrow> salutaryEffect) \<and> \<not> (\<forall>x. signifies x \<longrightarrow> receives x)"
proof -
 note reality = an_unworthy_communicant_can_receive_the_contained_body_while_lacking_the_signified_union[where body=body and unity=unity and signifies=signifies and contains=contains and receives=receives, OF bodilySign presence ecclesialSign uncontained underSpecies discord]
 show ?thesis using reality discord fruit by blast
qed

lemma the_person_named_as_the_one_believed_in_and_eaten_remains_christ_under_both_readings_of_the_bread_clause:
  fixes homily master :: "'reading"
    and christ :: "'person"
    and believedIn eatenInwardly :: "'reading \<Rightarrow> 'person"
    and mentionsWine :: "'reading \<Rightarrow> bool"
  assumes first: "believedIn homily = christ"
    and second: "believedIn master = christ"
    and exegesis: "\<forall>r. eatenInwardly r = believedIn r"
    and living: "\<not> mentionsWine homily"
    and twoSpecies: "mentionsWine master"
  shows "(eatenInwardly homily = christ \<and> eatenInwardly master = christ) \<and> (homily \<noteq> master \<and> eatenInwardly homily = eatenInwardly master) \<and> \<not> (\<forall>r s. eatenInwardly r = eatenInwardly s \<longrightarrow> (mentionsWine r \<longleftrightarrow> mentionsWine s))"
  using assms by metis

lemma unwilling_sacramental_reception_is_possible_in_augustines_example_while_the_interior_eating_described_as_belief_requires_willing:
  fixes reluctant believer :: "'recipient"
    and comesToAltar receivesSacrament believesInChrist willing eatsInwardly :: "'recipient \<Rightarrow> bool"
  assumes unwilling: "\<not> willing reluctant"
    and external: "comesToAltar reluctant \<and> receivesSacrament reluctant"
    and heart: "\<forall>p. believesInChrist p \<longrightarrow> willing p"
    and feeding: "\<forall>p. eatsInwardly p \<longleftrightarrow> believesInChrist p"
    and faith: "believesInChrist believer"
  shows "(receivesSacrament reluctant \<and> \<not> eatsInwardly reluctant) \<and> (eatsInwardly believer \<and> willing believer) \<and> \<not> (\<forall>p. comesToAltar p \<longrightarrow> eatsInwardly p)"
  using assms by metis

lemma sacramental_reception_without_abiding_does_not_disprove_the_promise_about_the_person_who_eats_in_the_spiritual_sense:
  fixes body unity :: "'reality"
    and signifies contains receives :: "'reality \<Rightarrow> bool"
    and eatsToLife :: "bool"
  assumes bodySign: "signifies body"
    and presence: "contains body"
    and unitySign: "signifies unity"
    and uncontained: "\<not> contains unity"
    and underSpecies: "\<forall>x. contains x \<longrightarrow> receives x"
    and discord: "\<not> receives unity"
    and abiding: "eatsToLife \<longrightarrow> receives unity"
  shows "(receives body \<and> \<not> eatsToLife) \<and> \<not> (receives body \<longrightarrow> eatsToLife) \<and> \<not> (\<forall>x. signifies x \<longrightarrow> receives x)"
proof -
 note recipient = an_unworthy_communicant_can_receive_the_contained_body_while_lacking_the_signified_union[where body=body and unity=unity and signifies=signifies and contains=contains and receives=receives, OF bodySign presence unitySign uncontained underSpecies discord]
 show ?thesis using recipient discord abiding by blast
qed

lemma the_priests_reporting_the_evangelists_and_speaking_the_instituting_words_distinguishes_two_voices_within_one_rite:
  fixes narrative institution petition :: "'utterance"
    and supper later :: "'occasion"
    and inRite consecratory :: "'utterance \<Rightarrow> bool"
    and uses :: "'occasion \<Rightarrow> 'utterance \<Rightarrow> bool"
  assumes words: "consecratory institution"
    and report: "inRite narrative \<and> \<not> consecratory narrative"
    and prayer: "inRite petition \<and> \<not> consecratory petition"
    and voice: "uses supper institution \<and> uses later institution"
    and repetition: "supper \<noteq> later"
  shows "(narrative \<noteq> institution \<and> institution \<noteq> petition) \<and> \<not> (\<forall>v. inRite v \<longrightarrow> consecratory v) \<and> (\<exists>t. t \<noteq> supper \<and> uses t institution) \<and> uses supper institution"
proof -
 note prior = a_prayer_in_the_liturgy_need_not_be_an_instituting_word_of_consecration[where institution=institution and intercession=petition and partOfRite=inRite and consecratory=consecratory, OF words conjunct1[OF prayer] conjunct2[OF prayer]]
 show ?thesis using prior report words voice repetition by metis
qed

lemma the_cup_after_supper_alone_does_not_fix_the_position_of_other_food_while_matthews_meal_scene_supplies_that_order:
  fixes literal sacramental :: "'ordering"
    and cupAfterSupper mealBeforeBread :: "'ordering \<Rightarrow> bool"
  assumes evidence: "cupAfterSupper literal \<and> cupAfterSupper sacramental"
    and matthew: "mealBeforeBread literal"
    and otherReading: "\<not> mealBeforeBread sacramental"
  shows "(literal \<noteq> sacramental \<and> cupAfterSupper literal \<and> mealBeforeBread literal) \<and> \<not> (\<forall>r. cupAfterSupper r \<longrightarrow> mealBeforeBread r) \<and> \<not> (\<forall>r. cupAfterSupper r \<longrightarrow> \<not> mealBeforeBread r)"
  using assms by metis

lemma the_last_action_at_the_institution_and_the_first_food_in_the_later_discipline_serve_different_ends:
  fixes supper ordinary :: "'celebration"
    and afterFood fasting finalMemorial honorsFirst :: "'celebration \<Rightarrow> bool"
  assumes meal: "afterFood supper"
    and discipline: "fasting ordinary"
    and fastRule: "\<forall>t. fasting t \<longrightarrow> \<not> afterFood t"
    and farewell: "finalMemorial supper"
    and precedence: "\<forall>t. fasting t \<longrightarrow> honorsFirst t"
  shows "(afterFood supper \<and> finalMemorial supper) \<and> (honorsFirst ordinary \<and> \<not> afterFood ordinary) \<and> supper \<noteq> ordinary \<and> \<not> (\<forall>t. afterFood t)"
proof -
 note initial = an_initial_supper_after_food_is_compatible_with_an_apostolic_rule_of_fasting[where institution=supper and later=ordinary and afterFood=afterFood and appropriatelyFasting=fasting, OF meal discipline fastRule]
 have subsequent: "honorsFirst ordinary \<and> \<not> afterFood ordinary" using fastRule discipline precedence by blast
 show ?thesis using initial subsequent farewell by blast
qed

lemma an_anniversary_permission_can_leave_both_the_general_fasting_custom_and_the_absence_of_a_compulsory_prior_meal_intact:
  fixes ordinary annual :: "'occasion"
    and premealPermitted premealRequired requiredFast :: "'occasion \<Rightarrow> bool"
  assumes disciplined: "requiredFast ordinary"
    and restriction: "\<forall>t. requiredFast t \<longrightarrow> \<not> premealPermitted t"
    and tolerated: "premealPermitted annual"
    and noCoercion: "\<not> premealRequired annual"
  shows "(ordinary \<noteq> annual \<and> \<not> premealPermitted ordinary \<and> premealPermitted annual) \<and> \<not> (\<forall>t. premealPermitted t \<longrightarrow> premealRequired t) \<and> \<not> (\<forall>t. requiredFast t)"
  using assms by metis

end
