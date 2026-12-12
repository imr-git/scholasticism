theory Knowledge_Disputed
  imports Understanding_And_Judgment_Disputed Faith_Knowledge
begin

lemma limiting_science_to_the_effect_of_a_natural_demonstration_would_exclude_an_infused_gift:
  fixes arisesFromReason exceedsNaturalPower gift :: "'h \<Rightarrow> bool"
    and knowledge :: "'h"
  assumes "arisesFromReason knowledge"
    "\<forall> h. arisesFromReason h \<longrightarrow> \<not> exceedsNaturalPower h"
    "\<forall> h. gift h \<longrightarrow> exceedsNaturalPower h"
  shows "\<not> gift knowledge"
  using assms by blast

lemma a_believer_without_augustines_science_would_refute_a_universal_gift_if_the_senses_coincided:
  fixes saint possessesScience :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "saint believer"
    "\<not> possessesScience believer"
  shows "\<not> (\<forall> p. saint p \<longrightarrow> possessesScience p)"
  using assms by blast

lemma a_uniqueness_assumption_would_leave_no_second_gift_ordered_to_faith:
  fixes orderedToFaith :: "'g \<Rightarrow> bool"
    and understanding knowledge :: "'g"
  assumes "orderedToFaith understanding"
    "knowledge \<noteq> understanding"
    "\<forall> g h. orderedToFaith g \<longrightarrow> orderedToFaith h \<longrightarrow> g = h"
  shows "\<not> orderedToFaith knowledge"
  using assms by blast

lemma isaiahs_list_of_gifts_includes_knowledge:
  fixes listedAmongSeven giftOfSpirit :: "'g \<Rightarrow> bool"
    and knowledge :: "'g"
  assumes "listedAmongSeven knowledge"
    "\<forall> g. listedAmongSeven g \<longrightarrow> giftOfSpirit g"
  shows "giftOfSpirit knowledge"
  using assms by blast

lemma a_certain_judgment_need_not_come_through_a_discursive_demonstration:
  fixes certain discursive :: "'a \<Rightarrow> bool"
    and divineJudgment :: "'a"
  assumes "certain divineJudgment"
    "\<not> discursive divineJudgment"
  shows "\<not> (\<forall> a. certain a \<longrightarrow> discursive a)"
  using assms by blast

lemma knowing_what_to_believe_does_not_entail_ability_to_defend_the_faith_in_public:
  fixes discernsCredenda canDefendPublicly :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "discernsCredenda believer"
    "\<not> canDefendPublicly believer"
  shows "\<not> (\<forall> p. discernsCredenda p \<longrightarrow> canDefendPublicly p)"
  using assms by blast

lemma more_than_one_gift_can_be_ordered_to_the_perfection_of_one_theological_virtue:
  fixes perfects :: "'g \<Rightarrow> 'v \<Rightarrow> bool"
    and understanding knowledge :: "'g"
    and faith :: "'v"
  assumes "perfects understanding faith"
    "perfects knowledge faith"
    "understanding \<noteq> knowledge"
  shows "\<exists> v. \<exists> g h. g \<noteq> h \<and> perfects g v \<and> perfects h v"
  using assms by blast

lemma transfer_of_the_proper_object_from_faith_to_what_nourishes_it_would_assign_the_same_object_to_knowledge:
  fixes nourishes :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and hasDivineObject :: "'h \<Rightarrow> bool"
    and knowledge faith :: "'h"
  assumes "nourishes knowledge faith"
    "hasDivineObject faith"
    "\<forall> h k. nourishes h k \<longrightarrow> hasDivineObject k \<longrightarrow> hasDivineObject h"
  shows "hasDivineObject knowledge"
  using assms by blast

lemma ranking_one_discipline_higher_does_not_transfer_metaphysics_subject_without_an_additional_premise:
  fixes outranks :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and treatsDivine :: "'h \<Rightarrow> bool"
    and gift metaphysics :: "'h"
  assumes "outranks gift metaphysics"
    "treatsDivine metaphysics"
    "\<forall> h k. outranks h k \<longrightarrow> treatsDivine k \<longrightarrow> treatsDivine h"
  shows "treatsDivine gift"
  using assms by blast

lemma created_effects_can_supply_an_inference_concerning_their_divine_source:
  fixes created :: "'o \<Rightarrow> bool"
    and discloses :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and effect divineSource :: "'o"
  assumes "created effect"
    "discloses effect divineSource"
  shows "\<exists> x. created x \<and> discloses x divineSource"
  using assms by blast

lemma augustine_assigns_divine_and_human_matters_distinct_proper_names_of_cognition:
  fixes divine human properToWisdom properToKnowledge :: "'o \<Rightarrow> bool"
    and ultimate creature :: "'o"
  assumes "divine ultimate \<and> human creature"
    "\<forall> x. divine x \<longrightarrow> properToWisdom x"
    "\<forall> x. human x \<longrightarrow> properToKnowledge x"
  shows "properToWisdom ultimate \<and> properToKnowledge creature"
  using assms by blast

lemma an_act_in_the_believer_can_be_temporal_while_having_an_eternal_object:
  fixes temporal :: "'a \<Rightarrow> bool"
    and eternal :: "'c \<Rightarrow> bool"
    and about :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and act :: "'a"
    and article :: "'c"
  assumes "temporal act"
    "eternal article"
    "about act article"
  shows "\<exists> a c. temporal a \<and> eternal c \<and> about a c"
  using assms by blast

lemma the_generic_name_of_science_does_not_identify_its_formal_ground:
  fixes scienceBroadly judgesThroughCreatures specialGift :: "'h \<Rightarrow> bool"
    and judgmentFromHigherCause :: "'h"
  assumes "scienceBroadly judgmentFromHigherCause"
    "\<not> judgesThroughCreatures judgmentFromHigherCause"
    "\<forall> h. specialGift h \<longrightarrow> judgesThroughCreatures h"
  shows "\<exists> h. scienceBroadly h \<and> \<not> specialGift h"
  using assms by blast

lemma the_subject_matter_and_the_means_of_demonstration_can_place_one_argument_under_different_descriptions:
  fixes aboutNaturalThings proceedsByMathematics mathematicallyClassified :: "'a \<Rightarrow> bool"
    and mixedScience :: "'a"
  assumes "aboutNaturalThings mixedScience"
    "proceedsByMathematics mixedScience"
    "\<forall> a. proceedsByMathematics a \<longrightarrow> mathematicallyClassified a"
  shows "\<exists> a. aboutNaturalThings a \<and> mathematicallyClassified a"
  using assms by blast

lemma if_assigning_action_to_knowledge_were_exclusive_the_gift_would_be_wholly_practical:
  fixes directsAction onlyPractical :: "'h \<Rightarrow> bool"
    and gift :: "'h"
  assumes "directsAction gift"
    "\<forall> h. directsAction h \<longrightarrow> onlyPractical h"
  shows "onlyPractical gift"
  using assms by blast

lemma guiding_piety_supplies_a_practical_use_of_knowledge:
  fixes directsPiety practicalUse :: "'h \<Rightarrow> bool"
    and knowledge :: "'h"
  assumes "directsPiety knowledge"
    "\<forall> h. directsPiety h \<longrightarrow> practicalUse h"
  shows "\<exists> h. directsPiety h \<and> practicalUse h"
  using assms by blast

lemma a_person_can_know_the_good_without_carrying_it_out:
  fixes knowsGood performsGood :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "knowsGood hearer"
    "\<not> performsGood hearer"
  shows "\<not> (\<forall> p. knowsGood p \<longrightarrow> performsGood p)"
  using assms by blast

lemma a_remedy_for_ignorance_in_both_domains_must_reach_both_domains:
  fixes overcomesAllIgnorance reachesSpeculation reachesPractice :: "'h \<Rightarrow> bool"
    and knowledge :: "'h"
  assumes "overcomesAllIgnorance knowledge"
    "\<forall> h. overcomesAllIgnorance h \<longrightarrow> reachesSpeculation h"
    "\<forall> h. overcomesAllIgnorance h \<longrightarrow> reachesPractice h"
  shows "reachesSpeculation knowledge \<and> reachesPractice knowledge"
  using assms by blast

lemma extending_to_action_and_being_exclusively_ordered_to_action_are_different:
  fixes extendsToAction hasSpeculativeWork exclusivelyPractical :: "'h \<Rightarrow> bool"
    and knowledge :: "'h"
  assumes "extendsToAction knowledge"
    "hasSpeculativeWork knowledge"
    "\<forall> h. exclusivelyPractical h \<longrightarrow> \<not> hasSpeculativeWork h"
  shows "\<exists> h. extendsToAction h \<and> \<not> exclusivelyPractical h"
  using assms by blast

lemma directing_piety_can_be_a_practical_extension_of_a_gift_that_also_engages_speculation:
  fixes extendsToAction hasSpeculativeWork exclusivelyPractical :: "'h \<Rightarrow> bool"
    and knowledge :: "'h"
  assumes "extendsToAction knowledge"
    "hasSpeculativeWork knowledge"
    "\<forall> h. exclusivelyPractical h \<longrightarrow> \<not> hasSpeculativeWork h"
  shows "\<exists> h. extendsToAction h \<and> \<not> exclusivelyPractical h"
  using assms by (rule extending_to_action_and_being_exclusively_ordered_to_action_are_different)

lemma possessing_speculative_information_is_weaker_than_receiving_a_graciously_right_judgment:
  fixes hasInformation rightJudgment hasGift :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasInformation person"
    "\<not> rightJudgment person"
    "\<forall> p. hasGift p \<longrightarrow> rightJudgment p"
  shows "\<exists> p. hasInformation p \<and> \<not> hasGift p"
  using assms by blast

lemma the_priority_of_knowing_goods_would_favor_joy_under_the_objections_correspondence_rule:
  fixes primarilyRevealsGoods pairedWithJoy :: "'h \<Rightarrow> bool"
    and knowledge :: "'h"
  assumes "primarilyRevealsGoods knowledge"
    "\<forall> h. primarilyRevealsGoods h \<longrightarrow> pairedWithJoy h"
  shows "pairedWithJoy knowledge"
  using assms by blast

lemma joy_in_the_work_of_contemplation_would_exclude_sorrow_if_their_objects_were_identical:
  fixes joyfulAsConsideration sorrowfulAtSubject :: "'a \<Rightarrow> bool"
    and consideration :: "'a"
  assumes "joyfulAsConsideration consideration"
    "\<forall> a. joyfulAsConsideration a \<longrightarrow> \<not> sorrowfulAtSubject a"
  shows "\<not> sorrowfulAtSubject consideration"
  using assms by blast

lemma restricting_the_correspondence_to_speculation_alone_would_remove_the_motive_for_mourning:
  fixes speculativeOnly recommendsAvoidance givesGroundForPracticalMourning :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "speculativeOnly act"
    "\<forall> a. speculativeOnly a \<longrightarrow> \<not> recommendsAvoidance a"
    "\<forall> a. givesGroundForPracticalMourning a \<longrightarrow> recommendsAvoidance a"
  shows "\<not> givesGroundForPracticalMourning act"
  using assms by blast

lemma recognizing_a_previously_pursued_apparent_good_as_harmful_can_supply_grounds_for_mourning:
  fixes pursuedAsGood recognizedHarm groundsMourning :: "'o \<Rightarrow> bool"
    and formerAim :: "'o"
  assumes "pursuedAsGood formerAim"
    "recognizedHarm formerAim"
    "\<forall> x. pursuedAsGood x \<longrightarrow> recognizedHarm x \<longrightarrow> groundsMourning x"
  shows "groundsMourning formerAim"
  using assms by blast

lemma judgment_about_created_goods_can_lead_from_grief_over_error_to_consolation_in_their_right_use:
  fixes recognizesError grieves rightlyOrdersCreatures consoled :: "'t \<Rightarrow> bool"
    and early later :: "'t"
  assumes "recognizesError early"
    "rightlyOrdersCreatures later"
    "\<forall> t. recognizesError t \<longrightarrow> grieves t"
    "\<forall> t. rightlyOrdersCreatures t \<longrightarrow> consoled t"
  shows "grieves early \<and> consoled later"
  using assms by blast

lemma joy_in_knowing_a_truth_is_compatible_with_grief_about_the_event_known:
  fixes knows :: "'a \<Rightarrow> 'o \<Rightarrow> bool"
    and enjoysKnowing :: "'a \<Rightarrow> bool"
    and grievesAt :: "'o \<Rightarrow> bool"
    and insight :: "'a"
    and wrong :: "'o"
  assumes "knows insight wrong"
    "enjoysKnowing insight"
    "grievesAt wrong"
  shows "\<exists> a x. knows a x \<and> enjoysKnowing a \<and> grievesAt x"
  using assms by blast

lemma judgment_about_the_use_of_creatures_bears_on_the_beatitude_of_the_wayfarer:
  fixes rightlyUsesCreatures rightlyOrderedAffection servesPresentBeatitude :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "rightlyUsesCreatures conduct"
    "rightlyOrderedAffection conduct"
    "\<forall> a. rightlyUsesCreatures a \<longrightarrow> rightlyOrderedAffection a \<longrightarrow> servesPresentBeatitude a"
  shows "servesPresentBeatitude conduct"
  using assms by blast

end
