theory Acts_And_The_Grounds_Of_Love_Disputed
  imports Union_Benefit_And_Glory_Disputed Charity_And_Loving
begin

lemma the_same_person_can_have_better_charity_and_be_more_lovable_while_the_two_comparisons_have_different_roles:
  fixes better greaterCharity moreLovable :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and one other :: "'p"
  assumes "better one other"
    "\<forall> x y. better x y \<longrightarrow> greaterCharity x y"
    "\<forall> x y. better x y \<longrightarrow> moreLovable x y"
  shows "greaterCharity one other \<and> moreLovable one other"
  using assms by blast

lemma the_popularity_argument_needs_a_bridge_from_a_widely_desired_object_to_the_good_of_this_virtue:
  fixes commonlyDesired fitsNature fitsCharity :: "'a \<Rightarrow> bool"
    and receivingLove :: "'a"
  assumes "commonlyDesired receivingLove"
    "\<forall> a. commonlyDesired a \<longrightarrow> fitsNature a"
    "\<forall> a. fitsNature a \<longrightarrow> fitsCharity a"
  shows "fitsCharity receivingLove"
  using assms by blast

lemma the_inference_from_loving_first_to_final_priority_requires_treating_an_inducement_as_an_end:
  fixes induces endOf prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and beingLoved loving :: "'a"
  assumes "induces beingLoved loving"
    "\<forall> a b. induces a b \<longrightarrow> endOf a b"
    "\<forall> a b. endOf a b \<longrightarrow> prior a b"
  shows "prior beingLoved loving"
  using assms by blast

lemma aristotles_description_of_friendship_applies_to_charity_given_its_identification_as_a_friendship:
  fixes friendship expressedPrimarilyInLoving :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "friendship charity"
    "\<forall> h. friendship h \<longrightarrow> expressedPrimarilyInLoving h"
  shows "expressedPrimarilyInLoving charity"
  using assms by blast

lemma greater_lovableness_of_the_object_does_not_supply_every_lover_with_adequate_capacity:
  fixes lovable :: "'p \<Rightarrow> bool"
    and adequatelyLoves :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and better lesser :: "'p"
  assumes "lovable better"
    "\<not> adequatelyLoves lesser better"
  shows "\<not> (\<forall> lover object. lovable object \<longrightarrow> adequatelyLoves lover object)"
  using assms by blast

lemma honor_as_evidence_of_goodness_and_the_act_of_virtue_as_a_good_have_distinct_reasons_for_desire:
  fixes soughtForEvidence goodAsExercise :: "'a \<Rightarrow> bool"
    and reception activity :: "'a"
  assumes "soughtForEvidence reception"
    "goodAsExercise activity"
    "\<not> soughtForEvidence activity"
  shows "(\<exists> a. goodAsExercise a \<and> \<not> soughtForEvidence a) \<and> reception \<noteq> activity"
  using assms by blast

lemma being_loved_can_occasion_an_act_of_loving_without_being_the_end_of_that_act:
  fixes prompts soughtAsEnd :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and earlierLove response :: "'a"
  assumes "prompts earlierLove response"
    "\<not> soughtAsEnd earlierLove response"
  shows "\<not> (\<forall> a b. prompts a b \<longrightarrow> soughtAsEnd a b)"
  using assms by blast

lemma two_exhaustive_definitions_by_wishing_good_would_identify_love_and_benevolence:
  fixes loving wishingGood benevolence :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. loving a \<longleftrightarrow> wishingGood a"
    "\<forall> a. benevolence a \<longleftrightarrow> wishingGood a"
  shows "\<forall> a. loving a \<longleftrightarrow> benevolence a"
  using assms by blast

lemma locating_charitable_love_in_the_will_puts_it_under_the_objections_broad_account_of_benevolence:
  fixes actOfCharity actOfWill tendsToGood benevolent :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. actOfCharity a \<longrightarrow> actOfWill a"
    "\<forall> a. actOfWill a \<longrightarrow> tendsToGood a"
    "\<forall> a. actOfWill a \<longrightarrow> tendsToGood a \<longrightarrow> benevolent a"
  shows "\<forall> a. actOfCharity a \<longrightarrow> benevolent a"
  using assms by blast

lemma the_first_two_marks_in_aristotles_list_fall_under_goodwill_to_the_friend:
  fixes wantsGood wantsLife goodwill :: "'p \<Rightarrow> bool"
    and friend :: "'p"
  assumes "wantsGood friend \<and> wantsLife friend"
    "\<forall> p. wantsGood p \<longrightarrow> wantsLife p \<longrightarrow> goodwill p"
  shows "goodwill friend"
  using assms by blast

lemma a_beginning_of_friendship_can_be_present_before_the_love_characteristic_of_friendship:
  fixes hasBeginning hasFriendship charitableLove :: "'p \<Rightarrow> bool"
    and newcomer :: "'p"
  assumes "hasBeginning newcomer"
    "\<not> hasFriendship newcomer"
    "\<forall> p. charitableLove p \<longrightarrow> hasFriendship p"
  shows "\<exists> p. hasBeginning p \<and> \<not> charitableLove p"
  using assms by blast

lemma a_feature_manifesting_love_need_not_be_its_exhaustive_definition:
  fixes wishesWell united charitableLove :: "'p \<Rightarrow> bool"
    and stranger :: "'p"
  assumes "wishesWell stranger"
    "\<not> united stranger"
    "\<forall> p. charitableLove p \<longrightarrow> united p"
  shows "wishesWell stranger \<and> \<not> charitableLove stranger"
  using assms by (rule benevolence_without_affective_union_does_not_suffice_for_the_act_of_love)

lemma adding_affective_union_to_an_act_of_will_gives_the_distinguishing_condition_in_the_reply:
  fixes willsGood united loves :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. loves p \<longleftrightarrow> willsGood p \<and> united p"
  shows "\<forall> p. willsGood p \<longrightarrow> (loves p \<longleftrightarrow> united p)"
  using assms by blast

lemma treating_a_friend_as_oneself_explains_how_the_five_marks_express_affective_union:
  fixes actsTowardAsSelf united :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and marksFromSelf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and agent friend :: "'p"
  assumes "marksFromSelf agent friend"
    "\<forall> a b. marksFromSelf a b \<longrightarrow> actsTowardAsSelf a b"
    "\<forall> a b. actsTowardAsSelf a b \<longrightarrow> united a b"
  shows "united agent friend"
  using assms by blast

lemma gregorys_route_from_familiar_to_unfamiliar_would_determine_the_reason_for_love_under_the_proposed_transfer:
  fixes learnedThrough lovedFor :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and divine familiar :: "'o"
  assumes "learnedThrough divine familiar"
    "\<forall> a b. learnedThrough a b \<longrightarrow> lovedFor a b"
  shows "lovedFor divine familiar"
  using assms by blast

lemma the_argument_from_romans_transfers_the_route_of_knowledge_to_the_ground_of_love:
  fixes knownThrough lovedBecauseOf :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and god works :: "'o"
  assumes "knownThrough god works"
    "\<forall> a b. knownThrough a b \<longrightarrow> lovedBecauseOf a b"
  shows "lovedBecauseOf god works"
  using assms by blast

lemma the_objection_from_hope_and_fear_takes_their_objects_for_the_final_reasons_for_charity:
  fixes prepares :: "'h \<Rightarrow> bool"
    and objectOf finalReason :: "'h \<Rightarrow> 'o \<Rightarrow> bool"
    and hope fear :: "'h"
    and reward penalty :: "'o"
  assumes "prepares hope \<and> prepares fear"
    "objectOf hope reward \<and> objectOf fear penalty"
    "\<forall> h x. prepares h \<longrightarrow> objectOf h x \<longrightarrow> finalReason h x"
  shows "finalReason hope reward \<and> finalReason fear penalty"
  using assms by blast

lemma augustines_definition_of_fruition_takes_its_object_as_loved_for_its_own_sake:
  fixes toBeEnjoyed lovedForItself :: "'o \<Rightarrow> bool"
    and god :: "'o"
  assumes "toBeEnjoyed god"
    "\<forall> x. toBeEnjoyed x \<longrightarrow> lovedForItself x"
  shows "lovedForItself god"
  using assms by blast

lemma a_familiar_thing_can_dispose_a_lover_without_conferring_the_goodness_of_the_thing_loved:
  fixes disposes sourceOfGoodness :: "'g \<Rightarrow> bool"
    and familiar :: "'g"
  assumes "disposes familiar"
    "\<not> sourceOfGoodness familiar"
  shows "\<not> (\<forall> g. disposes g \<longrightarrow> sourceOfGoodness g)"
  using assms by (rule a_benefit_can_dispose_the_lover_without_causing_divine_goodness)

lemma johns_witnesses_can_learn_from_testimony_and_later_speak_from_their_own_acquaintance:
  fixes reliesOnReport personallyAcquainted :: "'s \<Rightarrow> bool"
    and earlier later :: "'s"
  assumes "reliesOnReport earlier"
    "personallyAcquainted later \<and> \<not> reliesOnReport later"
  shows "earlier \<noteq> later \<and> (\<exists> s. personallyAcquainted s \<and> \<not> reliesOnReport s)"
  using assms by blast

lemma hope_and_fear_may_each_prepare_a_lover_while_their_objects_supply_no_ultimate_end_for_charity:
  fixes prepares fixesFinalEnd :: "'h \<Rightarrow> bool"
    and hope fear :: "'h"
  assumes "prepares hope \<and> prepares fear"
    "\<forall> h. prepares h \<longrightarrow> \<not> fixesFinalEnd h"
  shows "(prepares hope \<and> \<not> fixesFinalEnd hope) \<and> prepares fear \<and> \<not> fixesFinalEnd fear"
  using assms by blast

lemma the_objection_from_enigmatic_knowledge_requires_immediate_knowledge_for_every_immediate_love:
  fixes knowsDirectly lovesDirectly :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "\<not> knowsDirectly pilgrim"
    "\<forall> p. lovesDirectly p \<longrightarrow> knowsDirectly p"
  shows "\<not> lovesDirectly pilgrim"
  using assms by blast

lemma the_argument_from_the_greater_difficulty_of_love_needs_a_shared_scale_of_capacity:
  fixes possible :: "'a \<Rightarrow> bool"
    and harder :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and directLove directKnowledge :: "'a"
  assumes "harder directLove directKnowledge"
    "\<not> possible directKnowledge"
    "\<forall> a b. harder a b \<longrightarrow> possible a \<longrightarrow> possible b"
  shows "\<not> possible directLove"
  using assms by blast

lemma the_objection_from_sins_separation_measures_immediate_union_by_the_faults_location:
  fixes chieflyAffected directlyUnites :: "'f \<Rightarrow> bool"
    and will :: "'f"
  assumes "chieflyAffected will"
    "\<forall> f. chieflyAffected f \<longrightarrow> \<not> directlyUnites f"
  shows "\<not> directlyUnites will"
  using assms by blast

lemma pauls_endurance_of_charity_rules_out_every_such_act_being_in_the_class_of_mediation_that_ceases:
  fixes whollyDependentOnPassingMedium ceases :: "'a \<Rightarrow> bool"
    and charity :: "'a"
  assumes "\<not> ceases charity"
    "\<forall> a. whollyDependentOnPassingMedium a \<longrightarrow> ceases a"
  shows "\<not> whollyDependentOnPassingMedium charity"
  using assms by blast

lemma the_object_reached_through_an_effect_can_be_the_first_direct_object_of_love:
  fixes learnsBy :: "'p \<Rightarrow> 'o \<Rightarrow> 'o \<Rightarrow> bool"
    and terminatesIn directlyLoves :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and person :: "'p"
    and effect cause :: "'o"
  assumes "learnsBy person effect cause"
    "\<forall> p x y. learnsBy p x y \<longrightarrow> terminatesIn p y"
    "\<forall> p y. terminatesIn p y \<longrightarrow> directlyLoves p y"
  shows "learnsBy person effect cause \<and> directlyLoves person cause"
  using assms by blast

lemma the_created_effect_and_the_divine_end_are_traversed_in_opposite_orders_by_knowledge_and_love:
  fixes knowledgePasses loveExtends :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and creature god :: "'o"
  assumes "knowledgePasses creature god"
    "loveExtends god creature"
    "creature \<noteq> god"
  shows "\<exists> a b. a \<noteq> b \<and> knowledgePasses a b \<and> loveExtends b a"
  using assms by blast

lemma acquaintance_alone_can_coexist_with_the_aversion_that_charity_overcomes:
  fixes knowledgeable charity averted :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "knowledgeable person"
    "averted person"
    "\<forall> p. charity p \<longrightarrow> \<not> averted p"
  shows "\<exists> p. knowledgeable p \<and> \<not> charity p"
  using assms by blast

end
