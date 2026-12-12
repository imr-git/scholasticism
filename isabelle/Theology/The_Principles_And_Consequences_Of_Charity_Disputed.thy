theory The_Principles_And_Consequences_Of_Charity_Disputed
  imports Truth_Stewardship_And_Occasions_Of_Harm_Disputed Charity_Precepts Moral_Decalogue
begin

lemma the_objection_from_charitys_role_as_form_takes_exclusion_of_a_mode_from_one_precept_as_universal:
  fixes modeOfOtherAct commanded :: "'a \<Rightarrow> bool"
    and love :: "'a"
  assumes "modeOfOtherAct love"
    "\<forall> a. modeOfOtherAct a \<longrightarrow> \<not> commanded a"
  shows "\<not> commanded love"
  using assms by blast

lemma the_objection_from_second_corinthians_requires_every_obligation_to_exclude_freedom:
  fixes freeSpirit imposed :: "'a \<Rightarrow> bool"
    and loving :: "'a"
  assumes "freeSpirit loving"
    "\<forall> a. imposed a \<longrightarrow> \<not> freeSpirit a"
  shows "\<not> imposed loving"
  using assms by blast

lemma the_absence_of_separate_numbering_in_the_decalogue_tells_against_a_principal_precept_only_under_a_listing_assumption:
  fixes separatelyNumbered principal :: "'c \<Rightarrow> bool"
    and charity :: "'c"
  assumes "\<not> separatelyNumbered charity"
    "\<forall> c. principal c \<longrightarrow> separatelyNumbered c"
  shows "\<not> principal charity"
  using assms by blast

lemma deuteronomys_requirement_to_love_god_falls_under_the_account_of_a_divine_precept:
  fixes requiredByGod underPrecept :: "'a \<Rightarrow> bool"
    and love :: "'a"
  assumes "requiredByGod love"
    "\<forall> a. requiredByGod a \<longrightarrow> underPrecept a"
  shows "underPrecept love"
  using assms by blast

lemma honoring_a_parent_can_meet_its_particular_requirement_while_falling_short_of_the_distinct_precept_of_charity:
  fixes honors meetsHonor hasCharity meetsCharity :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "honors act"
    "\<forall> a. honors a \<longrightarrow> meetsHonor a"
    "\<not> hasCharity act"
    "\<forall> a. meetsCharity a \<longrightarrow> hasCharity a"
  shows "meetsHonor act \<and> \<not> meetsCharity act"
  using assms by (rule the_precept_of_charity_differs_from_a_particular_duty)

lemma a_precept_fulfilled_through_the_persons_own_will_provides_a_case_of_obligation_compatible_with_freedom:
  fixes underObligation freelyWilled fulfillsLove :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "underObligation act"
    "fulfillsLove act"
    "\<forall> a. fulfillsLove a \<longrightarrow> freelyWilled a"
  shows "\<exists> a. underObligation a \<and> freelyWilled a"
  using assms by blast

lemma an_end_to_which_every_decalogue_precept_is_ordered_need_not_be_one_more_numbered_entry:
  fixes numbered :: "'c \<Rightarrow> bool"
    and isEndOf :: "'e \<Rightarrow> 'c \<Rightarrow> bool"
    and charity :: "'e"
    and first second :: "'c"
  assumes "numbered first \<and> numbered second"
    "\<forall> c. numbered c \<longrightarrow> isEndOf charity c"
  shows "isEndOf charity first \<and> isEndOf charity second"
  using assms by blast

lemma the_objection_from_one_virtue_infers_one_command_only_by_identifying_precepts_whenever_they_direct_to_one_virtue:
  fixes directsTo :: "'c \<Rightarrow> 'v"
    and first second :: "'c"
    and charity :: "'v"
  assumes "directsTo first = charity \<and> directsTo second = charity"
    "\<forall> a b. directsTo a = directsTo b \<longrightarrow> a = b"
  shows "first = second"
  using assms by metis

lemma the_objection_from_augustine_requires_direction_to_the_same_end_to_make_every_further_express_precept_superfluous:
  fixes directedToGod needsFurtherLesson :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "directedToGod learner"
    "\<forall> p. directedToGod p \<longrightarrow> \<not> needsFurtherLesson p"
  shows "\<not> needsFurtherLesson learner"
  using assms by blast

lemma the_objection_from_luke_reads_the_command_about_relatives_as_a_case_of_love_of_god_without_love_of_neighbor:
  fixes lovesGod lovesNeighbor :: "'p \<Rightarrow> bool"
    and disciple :: "'p"
  assumes "lovesGod disciple"
    "\<not> lovesNeighbor disciple"
  shows "\<not> (\<forall> p. lovesGod p \<longrightarrow> lovesNeighbor p)"
  using assms by blast

lemma the_objection_from_romans_moves_from_fulfillment_by_neighbor_love_to_the_sufficiency_of_one_express_lesson:
  fixes expressesFulfillment sufficientAlone :: "'c \<Rightarrow> bool"
    and neighborPrecept :: "'c"
  assumes "expressesFulfillment neighborPrecept"
    "\<forall> c. expressesFulfillment c \<longrightarrow> sufficientAlone c"
  shows "sufficientAlone neighborPrecept"
  using assms by blast

lemma first_johns_command_makes_love_of_the_brother_an_express_requirement_for_the_one_who_loves_god:
  fixes lovesGod owesLoveOfBrother :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "lovesGod believer"
    "\<forall> p. lovesGod p \<longrightarrow> owesLoveOfBrother p"
  shows "owesLoveOfBrother believer"
  using assms by blast

lemma one_virtue_can_direct_two_distinct_acts_to_one_end_without_identifying_the_acts:
  fixes virtueOf :: "'a \<Rightarrow> 'v"
    and orderedTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and neighbor divine :: "'a"
    and charity :: "'v"
  assumes "virtueOf neighbor = charity \<and> virtueOf divine = charity"
    "orderedTo neighbor divine"
    "\<forall> a. \<not> orderedTo a a"
  shows "virtueOf neighbor = virtueOf divine \<and> neighbor \<noteq> divine"
  using assms by metis

lemma both_precepts_can_belong_to_the_deductive_teaching_even_when_only_one_was_stated_as_a_principle:
  "(\<forall>p. in_teaching p) \<and> \<not> (\<forall>p. presented_precept p)"
proof -
  note earlier = a_consequence_of_a_precept_need_not_have_been_expressly_presented
  have god: "in_teaching Love_God" by (rule in_teaching.stated, simp add: presented_precept_def)
  have both: "\<forall>p. in_teaching p"
  proof
    fix p
    show "in_teaching p" using god conjunct1[OF earlier] by (cases p) simp_all
  qed
  from both conjunct2[OF earlier] show ?thesis by blast
qed

lemma the_relevant_disorder_in_leaving_a_means_is_measured_by_its_relation_to_the_end:
  fixes abandonsNecessaryMeans departsFromEnd disorderedHere :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "abandonsNecessaryMeans act"
    "\<forall> a. abandonsNecessaryMeans a \<longrightarrow> departsFromEnd a"
    "\<forall> a. departsFromEnd a \<longrightarrow> disorderedHere a"
  shows "disorderedHere act"
  using assms by blast

lemma including_an_end_in_a_means_does_not_require_the_two_precepts_to_be_the_same_item_in_instruction:
  fixes containsInVirtue :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and god neighbor :: "'c"
  assumes "containsInVirtue god neighbor"
    "containsInVirtue neighbor god"
    "god \<noteq> neighbor"
  shows "\<exists> x y. x \<noteq> y \<and> containsInVirtue x y \<and> containsInVirtue y x"
  using assms by blast

lemma a_distinct_precept_for_each_object_would_require_distinct_precepts_for_loving_oneself_and_ones_body:
  fixes assigned :: "'o \<Rightarrow> 'c"
    and self body :: "'o"
  assumes "self \<noteq> body"
    "\<forall> x y. assigned x = assigned y \<longrightarrow> x = y"
  shows "assigned self \<noteq> assigned body"
  using assms by blast

lemma the_objection_from_joy_peace_and_beneficence_requires_separate_principal_commands_for_consequences_of_love:
  fixes actOfCharity needsPrincipalCommand :: "'a \<Rightarrow> bool"
    and joy peace benefit :: "'a"
  assumes "actOfCharity joy \<and> actOfCharity peace \<and> actOfCharity benefit"
    "\<forall> a. actOfCharity a \<longrightarrow> needsPrincipalCommand a"
  shows "needsPrincipalCommand joy \<and> needsPrincipalCommand peace \<and> needsPrincipalCommand benefit"
  using assms by blast

lemma the_objection_from_positive_and_negative_precepts_requires_every_prohibition_to_be_separately_counted:
  fixes affirmative excludesEvil :: "'c \<Rightarrow> bool"
    and love :: "'c"
  assumes "affirmative love"
    "\<forall> c. affirmative c \<longrightarrow> \<not> excludesEvil c"
  shows "\<not> excludesEvil love"
  using assms by blast

lemma matthews_twofold_command_is_read_as_a_common_ground_for_law_and_prophets:
  fixes belongsToLawOrProphets dependsOnTwo :: "'t \<Rightarrow> bool"
    and lawText propheticText :: "'t"
  assumes "belongsToLawOrProphets lawText \<and> belongsToLawOrProphets propheticText"
    "\<forall> t. belongsToLawOrProphets t \<longrightarrow> dependsOnTwo t"
  shows "dependsOnTwo lawText \<and> dependsOnTwo propheticText"
  using assms by blast

lemma natural_self_love_can_remain_present_while_its_mode_still_requires_ordering:
  fixes lovesSelf lovesBody lovesInOrder :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "lovesSelf person \<and> lovesBody person"
    "\<not> lovesInOrder person"
  shows "\<not> (\<forall> p. lovesSelf p \<longrightarrow> lovesBody p \<longrightarrow> lovesInOrder p)"
  using assms by blast

lemma three_scriptural_precepts_can_express_separately_three_consequences_of_the_same_act_of_love:
  fixes entersAsEffect explicitlyCommanded :: "'a \<Rightarrow> bool"
    and joy peace beneficence :: "'a"
  assumes "entersAsEffect joy \<and> entersAsEffect peace \<and> entersAsEffect beneficence"
    "explicitlyCommanded joy"
    "explicitlyCommanded peace"
    "explicitlyCommanded beneficence"
  shows "(entersAsEffect joy \<and> explicitlyCommanded joy) \<and> (entersAsEffect peace \<and> explicitlyCommanded peace) \<and> (entersAsEffect beneficence \<and> explicitlyCommanded beneficence)"
  using assms by blast

lemma an_affirmative_requirement_can_exclude_hatred_as_a_consequence_while_leviticus_also_names_it_expressly:
  fixes fulfillsLove hatesBrother :: "'p \<Rightarrow> bool"
    and hatredExplicitlyForbidden :: "bool"
  assumes "\<forall> p. fulfillsLove p \<longrightarrow> \<not> hatesBrother p"
    "hatredExplicitlyForbidden"
  shows "(\<forall> p. fulfillsLove p \<longrightarrow> \<not> hatesBrother p) \<and> hatredExplicitlyForbidden"
  using assms by blast

end
