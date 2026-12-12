theory Friendship_And_Participation_Disputed
  imports Promise_Admonition_And_Demonstration_Disputed Charity_As_Friendship Lombard_Indwelling_Charity_Arguments
begin

lemma the_objection_from_daniel_would_exclude_friendship_if_its_shared_life_had_to_be_bodily:
  fixes bodilyCompany friendship :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and human god :: "'p"
  assumes "\<not> bodilyCompany human god"
    "\<forall> p q. friendship p q \<longrightarrow> bodilyCompany p q"
  shows "\<not> friendship human god"
  using assms by blast

lemma the_command_to_love_enemies_exceeds_the_range_of_direct_reciprocal_goodwill:
  fixes lovesForGod returnsGoodwill :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person enemy :: "'p"
  assumes "lovesForGod person enemy"
    "\<not> returnsGoodwill enemy person"
  shows "\<not> (\<forall> p q. lovesForGod p q \<longrightarrow> returnsGoodwill q p)"
  using assms by blast

lemma the_threefold_division_would_exclude_charity_if_each_relation_had_to_fit_one_of_the_objectors_restricted_kinds:
  fixes friendship useful pleasant virtuous :: "'r \<Rightarrow> bool"
    and charitableRelation :: "'r"
  assumes "\<forall> r. friendship r \<longrightarrow> useful r \<or> pleasant r \<or> virtuous r"
    "\<not> useful charitableRelation \<and> \<not> pleasant charitableRelation"
    "\<not> virtuous charitableRelation"
  shows "\<not> friendship charitableRelation"
  using assms by blast

lemma johns_change_from_servants_to_friends_is_read_as_describing_a_relation_grounded_in_charity:
  fixes calledFriend charityGrounded :: "'p \<Rightarrow> bool"
    and disciple :: "'p"
  assumes "calledFriend disciple"
    "\<forall> p. calledFriend p \<longrightarrow> charityGrounded p"
  shows "\<exists> p. calledFriend p \<and> charityGrounded p"
  using assms by blast

lemma shared_spiritual_life_can_ground_friendship_in_the_absence_of_bodily_company:
  assumes divineLove: "wishes god human" and humanLove: "wishes human god"
    and fellowship: "communicates god human beatitude"
    and common: "\<And>giver receiver g. communicates giver receiver g \<Longrightarrow>
      shares giver g \<and> shares receiver g"
    and noBodilyCompany: "\<not> bodilyCompany human god"
  shows "friends_through wishes shares beatitude human god \<and> \<not> bodilyCompany human god"
proof
  show "friends_through wishes shares beatitude human god"
    by (rule reciprocity_and_communicated_beatitude_ground_friendship[where communicates=communicates, OF divineLove humanLove fellowship common])
  show "\<not> bodilyCompany human god" by (rule noBodilyCompany)
qed

lemma the_extension_of_friendship_through_a_friend_can_include_an_enemy_who_does_not_reciprocate:
  fixes friends belongsTo lovedForFriendsSake returnsGoodwill :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and person god enemy :: "'p"
  assumes "friends person god"
    "belongsTo enemy god"
    "\<forall> p q r. friends p q \<longrightarrow> belongsTo r q \<longrightarrow> lovedForFriendsSake p r"
    "\<not> returnsGoodwill enemy person"
  shows "\<exists> q. lovedForFriendsSake person q \<and> \<not> returnsGoodwill q person"
  using assms by blast

lemma a_secondary_recipient_of_love_can_lack_the_virtue_that_qualifies_the_principal_friend:
  fixes principalFriend virtuous :: "'p \<Rightarrow> bool"
    and relatedTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and loveThroughFriend :: "'p \<Rightarrow> bool"
    and friend neighbor :: "'p"
  assumes "principalFriend friend"
    "relatedTo neighbor friend"
    "\<forall> p q. principalFriend p \<longrightarrow> relatedTo q p \<longrightarrow> loveThroughFriend q"
    "\<not> virtuous neighbor"
  shows "\<not> (\<forall> p. loveThroughFriend p \<longrightarrow> virtuous p)"
  using assms by blast

lemma the_augustinian_argument_from_neighbor_love_reuses_lombards_identification_of_charity_and_god:
  fixes lover :: "'p"
    and neighbor charity god :: "'o"
    and loves :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "loves lover neighbor"
    "\<forall> p. loves p neighbor \<longrightarrow> loves p charity"
    "charity = god"
  shows "loves lover god"
  using assms by (rule loving_the_charity_of_neighbor_love_reaches_god_on_lombards_reading)

lemma calling_god_and_charity_life_would_identify_them_if_giving_life_had_one_undifferentiated_unique_subject:
  fixes givesLifeTo :: "'c \<Rightarrow> 'p \<Rightarrow> bool"
    and god charity :: "'c"
    and soul :: "'p"
  assumes "givesLifeTo god soul"
    "givesLifeTo charity soul"
    "\<forall> x y p. givesLifeTo x p \<longrightarrow> givesLifeTo y p \<longrightarrow> x = y"
  shows "god = charity"
  using assms by blast

lemma the_inference_from_an_infinite_end_to_an_uncreated_form_requires_intrinsic_infinite_power_in_the_form:
  fixes reachesInfiniteGood intrinsicallyInfinite created :: "'c \<Rightarrow> bool"
    and charity :: "'c"
  assumes "reachesInfiniteGood charity"
    "\<forall> c. reachesInfiniteGood c \<longrightarrow> intrinsicallyInfinite c"
    "\<forall> c. created c \<longrightarrow> \<not> intrinsicallyInfinite c"
  shows "\<not> created charity"
  using assms by blast

lemma augustines_description_in_on_christian_doctrine_classifies_the_movement_to_enjoy_god_as_created:
  fixes movementOfSoul divineEnjoyment created :: "'a \<Rightarrow> bool"
    and charityAct :: "'a"
  assumes "movementOfSoul charityAct \<and> divineEnjoyment charityAct"
    "\<forall> a. movementOfSoul a \<longrightarrow> created a"
  shows "\<exists> a. divineEnjoyment a \<and> created a"
  using assms by blast

datatype 'p charity_under_a_description = DivineSource | ReceivedForm 'p
fun source_of_charity :: "'p charity_under_a_description \<Rightarrow> 'p charity_under_a_description" where
  "source_of_charity DivineSource = DivineSource" |
  "source_of_charity (ReceivedForm p) = DivineSource"

lemma common_divine_origin_can_be_modeled_without_numerical_identity_of_the_received_form_with_its_source:
  "source_of_charity (ReceivedForm person) = source_of_charity DivineSource \<and>
   ReceivedForm person \<noteq> DivineSource"
  by simp

lemma efficient_and_formal_life_giving_need_not_have_identical_bearers:
  fixes efficient formal :: "'c \<Rightarrow> 'p \<Rightarrow> bool"
    and god charity :: "'c"
    and soul :: "'p"
  assumes "efficient god soul"
    "formal charity soul"
    "god \<noteq> charity"
  shows "\<not> (\<forall> x y p. efficient x p \<longrightarrow> formal y p \<longrightarrow> x = y)"
  using assms by blast

lemma the_source_of_a_forms_efficacy_can_have_a_power_not_intrinsic_to_the_form:
  fixes producedBy :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and unitesTo :: "'c \<Rightarrow> 'g \<Rightarrow> bool"
    and efficaciousFor :: "'c \<Rightarrow> 'g \<Rightarrow> bool"
    and form agent :: "'c"
    and god :: "'g"
  assumes "producedBy form agent"
    "unitesTo form god"
    "\<forall> f a g. producedBy f a \<longrightarrow> unitesTo f g \<longrightarrow> efficaciousFor a g"
  shows "efficaciousFor agent god"
  using assms by blast

lemma absence_from_the_philosophers_two_lists_excludes_friendship_only_if_those_lists_are_exhaustive:
  fixes moral intellectual virtue :: "'h \<Rightarrow> bool"
    and friendship :: "'h"
  assumes "\<not> moral friendship \<and> \<not> intellectual friendship"
    "\<forall> h. virtue h \<longrightarrow> moral h \<or> intellectual h"
  shows "\<not> virtue friendship"
  using assms by blast

lemma putting_joy_after_love_excludes_love_as_virtue_only_if_last_means_last_effect:
  fixes hasFurtherEffect virtue :: "'h \<Rightarrow> bool"
    and love :: "'h"
  assumes "hasFurtherEffect love"
    "\<forall> h. virtue h \<longrightarrow> \<not> hasFurtherEffect h"
  shows "\<not> virtue love"
  using assms by blast

lemma a_ranking_of_every_accident_below_its_subject_would_exclude_charity_as_an_accidental_habit:
  fixes accident surpassesSubject virtue :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "surpassesSubject charity"
    "\<forall> h. accident h \<longrightarrow> \<not> surpassesSubject h"
    "\<forall> h. virtue h \<longrightarrow> accident h"
  shows "\<not> virtue charity"
  using assms by blast

lemma augustine_attributes_the_union_with_god_to_a_right_affection_of_love:
  fixes affectionOfCharity rightlyDirected unitesToGod :: "'a \<Rightarrow> bool"
    and love :: "'a"
  assumes "affectionOfCharity love"
    "\<forall> a. affectionOfCharity a \<longrightarrow> rightlyDirected a \<and> unitesToGod a"
  shows "\<exists> a. rightlyDirected a \<and> unitesToGod a"
  using assms by blast

lemma giving_a_free_benefit_to_another_need_not_be_discharging_a_legal_debt:
  fixes offeredAsBenefit legallyOwed :: "'a \<Rightarrow> bool"
    and favor :: "'a"
  assumes "offeredAsBenefit favor"
    "\<not> legallyOwed favor"
  shows "\<not> (\<forall> a. offeredAsBenefit a \<longrightarrow> legallyOwed a)"
  using assms by blast

lemma having_a_later_effect_is_compatible_with_perfection_of_the_power_producing_it:
  fixes perfectsPower producesLaterJoy :: "'a \<Rightarrow> bool"
    and love :: "'a"
  assumes "perfectsPower love"
    "producesLaterJoy love"
  shows "\<not> (\<forall> a. producesLaterJoy a \<longrightarrow> \<not> perfectsPower a)"
  using assms by blast

lemma inhering_in_a_subject_can_coexist_with_a_likeness_received_from_a_higher_source:
  fixes inheresIn :: "'f \<Rightarrow> 's \<Rightarrow> bool"
    and receivedFromAbove hasHigherLikeness :: "'f \<Rightarrow> bool"
    and light :: "'f"
    and transparent :: "'s"
  assumes "inheresIn light transparent"
    "receivedFromAbove light"
    "\<forall> f. receivedFromAbove f \<longrightarrow> hasHigherLikeness f"
  shows "\<exists> f s. inheresIn f s \<and> hasHigherLikeness f"
  using assms by blast

lemma the_definition_objection_excludes_specificity_only_if_no_specific_virtue_can_enter_a_general_definition:
  fixes inGeneralDefinition specific :: "'v \<Rightarrow> bool"
    and charity :: "'v"
  assumes "inGeneralDefinition charity"
    "\<forall> v. inGeneralDefinition v \<longrightarrow> \<not> specific v"
  shows "\<not> specific charity"
  using assms by blast

lemma having_general_scope_excludes_a_special_virtue_only_if_commanding_and_eliciting_are_identified:
  fixes governs elicits :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and special :: "'v \<Rightarrow> bool"
    and charity :: "'v"
  assumes "\<forall> a. governs charity a"
    "\<forall> v a. governs v a \<longrightarrow> elicits v a"
    "\<forall> v. (\<forall> a. elicits v a) \<longrightarrow> \<not> special v"
  shows "\<not> special charity"
  using assms by blast

lemma a_general_command_yields_a_general_virtue_only_if_the_scope_of_the_precept_fixes_its_species:
  fixes universallyCommanded generalVirtue :: "'v \<Rightarrow> bool"
    and charity :: "'v"
  assumes "universallyCommanded charity"
    "\<forall> v. universallyCommanded v \<longrightarrow> generalVirtue v"
  shows "generalVirtue charity"
  using assms by blast

lemma pauls_enumeration_with_faith_and_hope_grants_charity_a_specific_place_under_the_rule_of_coordination:
  fixes numberedWithSpecificVirtues generalGenus :: "'v \<Rightarrow> bool"
    and charity :: "'v"
  assumes "numberedWithSpecificVirtues charity"
    "\<forall> v. numberedWithSpecificVirtues v \<longrightarrow> \<not> generalGenus v"
  shows "\<not> generalGenus charity"
  using assms by blast

lemma mention_in_a_definition_can_record_a_dependency_without_making_two_virtues_identical:
  fixes dependsOn namedInAccount :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and moral prudence :: "'v"
  assumes "dependsOn moral prudence"
    "\<forall> x y. dependsOn x y \<longrightarrow> namedInAccount y x"
    "moral \<noteq> prudence"
  shows "\<exists> x y. namedInAccount y x \<and> x \<noteq> y"
  using assms by blast

lemma the_art_responsible_for_a_final_end_can_direct_an_act_proper_to_a_subordinate_art:
  fixes directs elicits :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and directingArt subordinateArt :: "'v"
    and act :: "'a"
  assumes "directs directingArt act"
    "elicits subordinateArt act"
    "directingArt \<noteq> subordinateArt"
  shows "\<not> (\<forall> v w a. directs v a \<longrightarrow> elicits w a \<longrightarrow> v = w)"
  using assms by blast

lemma all_precepts_can_have_charity_as_end_without_being_one_and_the_same_precept:
  fixes endOf :: "'c \<Rightarrow> 'g"
    and first second :: "'c"
    and charity :: "'g"
  assumes "\<forall> c. endOf c = charity"
    "first \<noteq> second"
  shows "\<not> (\<forall> x y. endOf x = endOf y \<longrightarrow> x = y)"
  using assms by metis

end
