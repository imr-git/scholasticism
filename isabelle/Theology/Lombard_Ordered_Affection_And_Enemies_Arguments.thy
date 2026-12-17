theory Lombard_Ordered_Affection_And_Enemies_Arguments
  imports Lombard_Two_Commands_And_Neighbor_Arguments
begin

lemma sharing_in_the_ultimate_good_gives_the_neighbor_priority_over_a_bodily_good:
  fixes god neighbor body :: "'object"
    and shares :: "'object \<Rightarrow> bool"
    and preferred :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes participant: "shares neighbor"
    and instrument: "\<not> shares body"
    and ranking: "\<forall>x y. shares x \<longrightarrow> \<not> shares y \<longrightarrow> preferred x y"
    and supreme: "preferred god neighbor"
    and transitive: "\<forall>x y z. preferred x y \<longrightarrow> preferred y z \<longrightarrow> preferred x z"
  shows "preferred neighbor body \<and> preferred god body"
  using assms by metis

lemma wishing_equal_beatitude_does_not_force_equal_intensity_of_affection:
  fixes parent stranger :: "'person"
    and life :: "'good"
    and wished :: "'person \<Rightarrow> 'good"
    and intensity :: "'person \<Rightarrow> nat"
  assumes toParent: "wished parent = life"
    and toOther: "wished stranger = life"
    and degree: "intensity stranger < intensity parent"
  shows "wished parent = wished stranger \<and> \<not> (\<forall>p q. wished p = wished q \<longrightarrow> intensity p = intensity q)"
  using assms by (metis less_irrefl)

lemma love_of_an_enemy_as_human_can_coexist_with_rejection_of_the_enemys_fault:
  fixes enemy :: "'person"
    and human vicious loveNature rejectFault :: "'person \<Rightarrow> bool"
  assumes neighbor: "human enemy"
    and vice: "vicious enemy"
    and precept: "\<forall>p. human p \<longrightarrow> loveNature p"
    and right: "\<forall>p. vicious p \<longrightarrow> rejectFault p"
  shows "loveNature enemy \<and> rejectFault enemy"
  using assms by metis

lemma the_beginning_of_charity_can_precede_readiness_to_lay_down_ones_life:
  fixes beginning :: "'stage"
    and love perfect ready :: "'stage \<Rightarrow> bool"
  assumes seed: "love beginning"
    and notReady: "\<not> ready beginning"
    and measure: "\<forall>t. perfect t \<longrightarrow> ready t"
  shows "love beginning \<and> \<not> (\<forall>t. love t \<longrightarrow> perfect t)"
  using assms by metis

lemma a_universal_command_to_love_includes_the_enemy_even_when_few_fulfill_it_perfectly:
  fixes enemy :: "'person"
    and neighbor commanded perfectlyLoved :: "'person \<Rightarrow> bool"
  assumes included: "neighbor enemy"
    and precept: "\<forall>p. neighbor p \<longrightarrow> commanded p"
    and shortfall: "\<not> perfectlyLoved enemy"
  shows "commanded enemy \<and> \<not> (\<forall>p. commanded p \<longrightarrow> perfectlyLoved p)"
  using assms by metis

lemma a_wider_love_can_encompass_an_enemy_without_claiming_that_the_enemy_is_loved_more_intensely:
  fixes friend enemy :: "'person"
    and narrow broad :: "'person \<Rightarrow> bool"
    and intensity :: "'person \<Rightarrow> nat"
  assumes friends: "narrow friend"
    and includesFriends: "\<forall>p. narrow p \<longrightarrow> broad p"
    and added: "broad enemy \<and> \<not> narrow enemy"
    and degree: "intensity enemy < intensity friend"
  shows "(broad friend \<and> broad enemy) \<and> (\<exists>p. broad p \<and> \<not> narrow p) \<and> intensity enemy < intensity friend"
  using assms by metis

lemma special_honor_for_parents_does_not_settle_the_disputed_intensity_of_affection:
  fixes parent stranger :: "'person"
    and outward affection :: "'person \<Rightarrow> nat"
  assumes preference: "outward stranger < outward parent"
    and parity: "affection stranger = affection parent"
  shows "\<not> (\<forall>x y. outward x < outward y \<longrightarrow> affection x < affection y)"
  using preference parity by (metis less_irrefl)

lemma knowledge_of_which_good_to_do_can_leave_the_order_of_doing_it_unknown:
  fixes actor :: "'agent"
    and knowsGood knowsOrder understandsFully :: "'agent \<Rightarrow> bool"
  assumes good: "knowsGood actor"
    and missing: "\<not> knowsOrder actor"
    and full: "\<forall>p. understandsFully p \<longrightarrow> knowsOrder p"
  shows "knowsGood actor \<and> \<not> understandsFully actor \<and> \<not> (\<forall>p. knowsGood p \<longrightarrow> understandsFully p)"
  using assms by metis

lemma forgiving_a_repentant_petitioner_can_fulfill_the_prayer_before_love_of_an_active_enemy_is_perfect:
  fixes enmity petition :: "'stage"
    and hostile sincerelyRepents forgivesHeartily keepsPledge :: "'stage \<Rightarrow> bool"
    and perfectEnemyLove :: "bool"
  assumes earlier: "hostile enmity"
    and later: "sincerelyRepents petition"
    and changed: "\<forall>t. sincerelyRepents t \<longrightarrow> \<not> hostile t"
    and forgiven: "forgivesHeartily petition"
    and pledge: "\<forall>t. sincerelyRepents t \<longrightarrow> forgivesHeartily t \<longrightarrow> keepsPledge t"
    and imperfect: "\<not> perfectEnemyLove"
  shows "enmity \<noteq> petition \<and> (keepsPledge petition \<and> \<not> hostile petition) \<and> \<not> ((\<exists>t. keepsPledge t) \<longrightarrow> perfectEnemyLove)"
  using assms by metis

lemma a_spiritual_bond_may_rank_above_a_bodily_bond_without_erasing_the_recognized_maternal_relation:
  fixes mother disciple :: "'person"
    and flesh heart :: "'bond"
    and tied :: "'person \<Rightarrow> 'bond \<Rightarrow> bool"
    and holier :: "'bond \<Rightarrow> 'bond \<Rightarrow> bool"
    and recognizedAsMother spiritualKin :: "'person \<Rightarrow> bool"
  assumes body: "tied mother flesh"
    and discipleship: "tied disciple heart"
    and ranking: "holier heart flesh"
    and disciples: "\<forall>p. tied p heart \<longrightarrow> spiritualKin p"
    and cross: "recognizedAsMother mother"
  shows "spiritualKin disciple \<and> (\<exists>p. tied p flesh \<and> recognizedAsMother p) \<and> \<not> (holier heart flesh \<longrightarrow> (\<forall>p. tied p flesh \<longrightarrow> \<not> recognizedAsMother p))"
  using assms by blast

lemma galatians_priority_in_assistance_is_consistent_with_the_same_good_willed_to_everyone:
  fixes member other :: "'person"
    and beatitude :: "'good"
    and wishes :: "'person \<Rightarrow> 'good"
    and aidGiven affection :: "'person \<Rightarrow> nat"
  assumes everyone: "\<forall>p. wishes p = beatitude"
    and household: "aidGiven other < aidGiven member"
    and equalInward: "affection other = affection member"
  shows "wishes member = wishes other \<and> (\<exists>p q. aidGiven p < aidGiven q \<and> wishes p = wishes q) \<and> \<not> (\<forall>p q. aidGiven p < aidGiven q \<longrightarrow> affection p < affection q)"
proof -
 have boundary: "\<not> (\<forall>p q. aidGiven p < aidGiven q \<longrightarrow> affection p < affection q)"
   by (rule special_honor_for_parents_does_not_settle_the_disputed_intensity_of_affection[where parent=member and stranger=other and outward=aidGiven and affection=affection, OF household equalInward])
 show ?thesis using boundary everyone household by metis
qed

lemma the_quantitative_reading_of_love_as_oneself_and_the_reading_by_the_good_willed_have_different_consequences:
  fixes self brother god :: "'person"
    and life :: "'good"
    and goodWished :: "'person \<Rightarrow> 'good"
    and firstReading secondReading :: "'person \<Rightarrow> nat"
  assumes measure: "firstReading brother = firstReading self"
    and above: "firstReading self < firstReading god"
    and sameGood: "goodWished self = life \<and> goodWished brother = life"
    and order: "secondReading brother < secondReading self"
    and supreme: "secondReading self < secondReading god"
  shows "firstReading brother < firstReading god \<and> secondReading brother < secondReading god \<and> goodWished brother = goodWished self \<and> \<not> (\<forall>p q. goodWished p = goodWished q \<longrightarrow> secondReading p = secondReading q) \<and> firstReading brother = firstReading self"
proof -
 have second: "goodWished self = goodWished brother \<and> \<not> (\<forall>p q. goodWished p = goodWished q \<longrightarrow> secondReading p = secondReading q)"
   by (rule wishing_equal_beatitude_does_not_force_equal_intensity_of_affection[where parent=self and stranger=brother and life=life and wished=goodWished and intensity=secondReading]; use sameGood order in blast)
 show ?thesis using second measure above order supreme by (auto intro: less_trans)
qed

lemma the_common_class_of_neighbor_leaves_open_whether_two_neighbors_are_loved_with_equal_affection:
  fixes first second :: "'person"
    and neighborClass :: "'class"
    and place :: "'person \<Rightarrow> 'class"
    and life :: "'good"
    and wished :: "'person \<Rightarrow> 'good"
    and intensity :: "'person \<Rightarrow> nat"
  assumes classification: "place first = neighborClass \<and> place second = neighborClass"
    and shared: "wished first = life \<and> wished second = life"
    and caseOfDifference: "intensity second < intensity first"
  shows "(place first = place second \<and> wished first = wished second) \<and> \<not> (\<forall>p q. place p = place q \<longrightarrow> wished p = wished q \<longrightarrow> intensity p = intensity q)"
proof -
 have ends: "wished first = wished second"
  using wishing_equal_beatitude_does_not_force_equal_intensity_of_affection[where parent=first and stranger=second and life=life and wished=wished and intensity=intensity] shared caseOfDifference by blast
 have beside: "place first = place second" using classification by simp
 show ?thesis using beside ends caseOfDifference by (metis less_irrefl)
qed

lemma the_exception_for_mourning_a_relative_gives_a_difference_of_duty_but_requires_an_additional_premise_to_measure_affection:
  fixes relative other :: "'person"
    and mayApproach :: "'person \<Rightarrow> bool"
    and outward affection :: "'person \<Rightarrow> nat"
  assumes kin: "mayApproach relative"
    and restriction: "\<not> mayApproach other"
    and obligation: "outward other < outward relative"
    and equalAffection: "affection other = affection relative"
  shows "(relative \<noteq> other \<and> mayApproach relative) \<and> \<not> (\<forall>p q. outward p < outward q \<longrightarrow> affection p < affection q)"
proof -
 have limit: "\<not> (\<forall>p q. outward p < outward q \<longrightarrow> affection p < affection q)"
  by (rule special_honor_for_parents_does_not_settle_the_disputed_intensity_of_affection[where parent=relative and stranger=other and outward=outward and affection=affection, OF obligation equalAffection])
 show ?thesis using limit kin restriction by blast
qed

lemma the_good_household_member_and_the_bad_child_preclude_an_unconditional_rule_of_kinship_priority:
  fixes child member :: "'person"
    and isChild isHousehold good bad :: "'person \<Rightarrow> bool"
    and preferred :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes family: "isChild child \<and> isHousehold member"
    and standing: "bad child \<and> good member"
    and exception: "\<forall>c h. isChild c \<longrightarrow> bad c \<longrightarrow> isHousehold h \<longrightarrow> good h \<longrightarrow> preferred h c"
    and asymmetric: "\<forall>p q. preferred p q \<longrightarrow> \<not> preferred q p"
  shows "preferred member child \<and> \<not> preferred child member \<and> \<not> (\<forall>c h. isChild c \<longrightarrow> isHousehold h \<longrightarrow> preferred c h)"
  using assms by blast

lemma the_absence_of_as_yourself_in_the_enemy_precept_does_not_withdraw_the_general_neighbor_precept:
  fixes enemy :: "'person"
    and neighbor namedInEnemyPrecept textRepeatsAsSelf mustLoveAsSelf :: "'person \<Rightarrow> bool"
  assumes included: "neighbor enemy"
    and special: "namedInEnemyPrecept enemy"
    and omission: "\<not> textRepeatsAsSelf enemy"
    and general: "\<forall>p. neighbor p \<longrightarrow> mustLoveAsSelf p"
  shows "(namedInEnemyPrecept enemy \<and> mustLoveAsSelf enemy) \<and> \<not> (\<forall>p. namedInEnemyPrecept p \<longrightarrow> \<not> textRepeatsAsSelf p \<longrightarrow> \<not> mustLoveAsSelf p)"
  using assms by blast

lemma on_the_reported_two_grade_reading_the_positive_duty_of_enemy_love_has_a_narrower_scope_than_the_ban_on_hatred:
  fixes beginner mature :: "'disciple"
    and harmless enemy :: "'neighbor"
    and perfect :: "'disciple \<Rightarrow> bool"
    and required advised mustNotHate :: "'disciple \<Rightarrow> 'neighbor \<Rightarrow> bool"
  assumes grades: "\<not> perfect beginner \<and> perfect mature"
    and nonhostile: "required beginner harmless"
    and gradeRule: "\<forall>p. required p enemy \<longleftrightarrow> perfect p"
    and counsel: "\<forall>p. \<not> perfect p \<longrightarrow> advised p enemy"
    and negative: "\<forall>p. \<not> perfect p \<longrightarrow> mustNotHate p enemy"
  shows "(required mature enemy \<and> \<not> required beginner enemy) \<and> (advised beginner enemy \<and> mustNotHate beginner enemy) \<and> (required beginner harmless \<and> harmless \<noteq> enemy)"
  using assms by metis

lemma on_lombards_reading_an_imperfect_believer_is_still_bound_to_love_an_enemy_as_a_neighbor:
  fixes beginner :: "'disciple"
    and enemy :: "'person"
    and perfect :: "'disciple \<Rightarrow> bool"
    and neighbor :: "'person \<Rightarrow> bool"
    and required fullyLoves :: "'disciple \<Rightarrow> 'person \<Rightarrow> bool"
  assumes beginning: "\<not> perfect beginner"
    and included: "neighbor enemy"
    and general: "\<forall>d p. neighbor p \<longrightarrow> required d p"
    and unfinished: "\<not> fullyLoves beginner enemy"
  shows "(required beginner enemy \<and> \<not> fullyLoves beginner enemy) \<and> \<not> (\<forall>d. required d enemy \<longrightarrow> perfect d) \<and> \<not> (\<forall>p. required beginner p \<longrightarrow> fullyLoves beginner p)"
proof -
 note positive = a_universal_command_to_love_includes_the_enemy_even_when_few_fulfill_it_perfectly[where enemy=enemy and neighbor=neighbor and commanded="required beginner" and perfectlyLoved="fullyLoves beginner", OF included _ unfinished]
 have shared: "\<forall>p. neighbor p \<longrightarrow> required beginner p" using general by blast
 show ?thesis using positive[OF shared] beginning unfinished by blast
qed

lemma remission_in_the_adult_petitioner_exposes_the_conflict_only_if_the_enchiridion_denies_even_initial_enemy_love:
  fixes petitioner enemy :: "'person"
    and adult pardoned charity :: "'person \<Rightarrow> bool"
    and loves fullyLoves :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes age: "adult petitioner"
    and prayer: "pardoned petitioner"
    and necessity: "\<forall>p. adult p \<longrightarrow> pardoned p \<longrightarrow> charity p"
    and imperfect: "\<not> fullyLoves petitioner enemy"
  shows "(charity petitioner \<and> \<not> fullyLoves petitioner enemy) \<and> \<not> (\<forall>p. charity p \<longrightarrow> fullyLoves p enemy) \<and> ((\<forall>p. \<not> fullyLoves p enemy \<longrightarrow> \<not> loves p enemy) \<longrightarrow> (\<exists>p. charity p \<and> \<not> loves p enemy))"
  using assms by metis

lemma the_refusal_to_release_a_repentant_debtor_defeats_the_petition_on_its_own_stated_terms:
  fixes creditor debtor :: "'person"
    and requests remissionGiven :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and repents receivesPardon :: "'person \<Rightarrow> bool"
  assumes intercession: "requests debtor creditor"
    and sincerity: "repents debtor"
    and refusal: "\<not> remissionGiven creditor debtor"
    and condition: "\<forall>p q. receivesPardon p \<longrightarrow> requests q p \<longrightarrow> repents q \<longrightarrow> remissionGiven p q"
  shows "\<not> receivesPardon creditor \<and> \<not> (\<forall>p q. requests q p \<longrightarrow> repents q \<longrightarrow> receivesPardon p)"
  using assms by metis

lemma enemy_love_is_the_end_to_which_every_believer_is_to_tend_even_when_few_attain_its_perfect_exercise:
  fixes faithful :: "'person"
    and believes shouldPursue accomplished :: "'person \<Rightarrow> bool"
  assumes disciple: "believes faithful"
    and goal: "\<forall>p. believes p \<longrightarrow> shouldPursue p"
    and progress: "\<not> accomplished faithful"
  shows "(shouldPursue faithful \<and> \<not> accomplished faithful) \<and> \<not> (\<forall>p. shouldPursue p \<longrightarrow> accomplished p) \<and> \<not> (\<forall>p. \<not> accomplished p \<longrightarrow> \<not> shouldPursue p)"
  using assms by metis

lemma the_friendship_sought_by_the_gift_can_begin_after_the_giver_already_loves_the_recipient:
  fixes before after :: "'time"
    and loved sinful hostile reconciled receivesGift returnsLove intendsFriendship :: "'time \<Rightarrow> bool"
  assumes abiding: "\<forall>t. loved t"
    and oldFault: "sinful before"
    and enmity: "\<forall>t. sinful t \<longrightarrow> hostile t"
    and newPeace: "reconciled after"
    and restored: "\<forall>t. reconciled t \<longrightarrow> \<not> hostile t"
    and death: "receivesGift before"
    and incompatible: "\<forall>t. hostile t \<longrightarrow> \<not> returnsLove t"
    and endOfGift: "\<forall>t. receivesGift t \<longrightarrow> hostile t \<longrightarrow> intendsFriendship t"
    and response: "\<forall>t. reconciled t \<longrightarrow> returnsLove t"
  shows "(receivesGift before \<and> intendsFriendship before \<and> loved before \<and> \<not> returnsLove before) \<and> (returnsLove after \<and> loved after) \<and> \<not> (\<forall>t. intendsFriendship t \<longrightarrow> returnsLove t)"
proof -
 note earlier = giving_ones_life_for_a_person_still_hostile_excludes_a_restriction_to_persons_already_friendly[where before=before and after=after and loved=loved and sinful=sinful and hostile=hostile and reconciled=reconciled and receivesGift=receivesGift, OF abiding oldFault enmity newPeace restored death]
 show ?thesis using earlier incompatible endOfGift response newPeace by blast
qed

lemma the_greatest_bodily_gift_is_maximal_among_the_goods_one_may_expose_for_a_neighbors_sake:
  fixes god neighbor body :: "'object"
    and gift :: "'act"
    and shares :: "'object \<Rightarrow> bool"
    and preferred :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
    and loss :: "'act \<Rightarrow> nat"
    and admissible losesSoul :: "'act \<Rightarrow> bool"
  assumes participant: "shares neighbor"
    and instrument: "\<not> shares body"
    and ranking: "\<forall>x y. shares x \<longrightarrow> \<not> shares y \<longrightarrow> preferred x y"
    and supreme: "preferred god neighbor"
    and transitive: "\<forall>x y z. preferred x y \<longrightarrow> preferred y z \<longrightarrow> preferred x z"
    and offer: "admissible gift"
    and order: "\<forall>x. loss gift < loss x \<longrightarrow> losesSoul x"
    and limit: "\<forall>x. admissible x \<longrightarrow> \<not> losesSoul x"
  shows "preferred neighbor body \<and> admissible gift \<and> (\<forall>x. admissible x \<longrightarrow> loss x \<le> loss gift) \<and> \<not> (\<exists>x. admissible x \<and> loss gift < loss x)"
proof -
 note placement = sharing_in_the_ultimate_good_gives_the_neighbor_priority_over_a_bodily_good[where god=god and neighbor=neighbor and body=body and shares=shares and preferred=preferred, OF participant instrument ranking supreme transitive]
 have upper: "\<forall>x. admissible x \<longrightarrow> loss x \<le> loss gift" using order limit by (meson not_le)
 show ?thesis using placement offer upper by auto
qed

lemma pauls_willingness_to_remain_for_the_church_can_express_the_love_that_makes_him_ready_to_die:
  fixes paul :: "'person"
    and desiresDeparture readyToDie neededByOthers choosesToRemain demandsImmediateDeparture :: "'person \<Rightarrow> bool"
  assumes desire: "desiresDeparture paul"
    and devotion: "readyToDie paul"
    and need: "neededByOthers paul"
    and service: "\<forall>p. readyToDie p \<longrightarrow> neededByOthers p \<longrightarrow> choosesToRemain p"
    and contrary: "\<forall>p. choosesToRemain p \<longrightarrow> \<not> demandsImmediateDeparture p"
  shows "(desiresDeparture paul \<and> readyToDie paul \<and> choosesToRemain paul) \<and> \<not> (\<forall>p. desiresDeparture p \<longrightarrow> demandsImmediateDeparture p) \<and> \<not> (\<forall>p. readyToDie p \<longrightarrow> \<not> choosesToRemain p)"
  using assms by metis

lemma the_two_bonds_in_the_case_of_the_good_stranger_and_the_wrongdoing_relative_supply_opposite_rankings_until_a_criterion_is_fixed:
  fixes relative stranger :: "'person"
    and kinOf goodInCharity :: "'person \<Rightarrow> bool"
    and byBlood byCharity :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes family: "kinOf relative \<and> \<not> kinOf stranger"
    and conduct: "goodInCharity stranger \<and> \<not> goodInCharity relative"
    and bloodRule: "\<forall>p q. kinOf p \<longrightarrow> \<not> kinOf q \<longrightarrow> byBlood p q"
    and heartRule: "\<forall>p q. goodInCharity p \<longrightarrow> \<not> goodInCharity q \<longrightarrow> byCharity p q"
    and asymmetric: "\<forall>p q. byCharity p q \<longrightarrow> \<not> byCharity q p"
  shows "(byBlood relative stranger \<and> byCharity stranger relative) \<and> relative \<noteq> stranger \<and> \<not> (\<forall>p q. byBlood p q \<longrightarrow> byCharity p q)"
  using assms by metis

lemma spiritual_kinship_can_be_affirmed_of_a_disciple_while_recognition_at_the_cross_preserves_the_obligation_toward_christs_mother:
  fixes mother disciple :: "'person"
    and flesh heart :: "'bond"
    and tied :: "'person \<Rightarrow> 'bond \<Rightarrow> bool"
    and holier :: "'bond \<Rightarrow> 'bond \<Rightarrow> bool"
    and recognizedAsMother spiritualKin owedHonor :: "'person \<Rightarrow> bool"
  assumes body: "tied mother flesh"
    and discipleship: "tied disciple heart"
    and ranking: "holier heart flesh"
    and disciples: "\<forall>p. tied p heart \<longrightarrow> spiritualKin p"
    and cross: "recognizedAsMother mother"
    and command: "\<forall>p. recognizedAsMother p \<longrightarrow> owedHonor p"
  shows "(spiritualKin disciple \<and> owedHonor mother) \<and> (\<exists>p. tied p flesh \<and> recognizedAsMother p) \<and> \<not> (holier heart flesh \<longrightarrow> (\<forall>p. tied p flesh \<longrightarrow> \<not> owedHonor p))"
proof -
 note kin = a_spiritual_bond_may_rank_above_a_bodily_bond_without_erasing_the_recognized_maternal_relation[where mother=mother and disciple=disciple and flesh=flesh and heart=heart and tied=tied and holier=holier and recognizedAsMother=recognizedAsMother and spiritualKin=spiritualKin, OF body discipleship ranking disciples cross]
 show ?thesis using kin command cross ranking body by blast
qed

lemma the_apostles_wish_of_a_common_perfection_need_not_assign_the_same_present_gift_or_the_same_intensity_of_affection_to_everyone:
  fixes relative stranger :: "'person"
    and beatitude :: "'good"
    and wished :: "'person \<Rightarrow> 'good"
    and intensity :: "'person \<Rightarrow> nat"
    and gift :: "'person \<Rightarrow> 'gift"
  assumes one: "wished relative = beatitude"
    and other: "wished stranger = beatitude"
    and warmth: "intensity stranger < intensity relative"
    and distribution: "gift relative \<noteq> gift stranger"
  shows "(wished relative = wished stranger \<and> gift relative \<noteq> gift stranger) \<and> \<not> (\<forall>p q. wished p = wished q \<longrightarrow> intensity p = intensity q) \<and> \<not> (\<forall>p q. wished p = wished q \<longrightarrow> gift p = gift q)"
proof -
 note ends = wishing_equal_beatitude_does_not_force_equal_intensity_of_affection[where parent=relative and stranger=stranger and life=beatitude and wished=wished and intensity=intensity, OF one other warmth]
 show ?thesis using ends distribution by blast
qed

end
