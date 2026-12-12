theory Hatred_Its_Gravity_And_Its_Causes_Disputed
  imports Hatred_And_The_Description_Of_Its_Object_Disputed
begin

lemma the_argument_from_first_john_requires_its_moral_identification_to_preserve_the_relevant_rank:
  fixes rank :: "'a \<Rightarrow> 'r"
    and gravest :: "'r \<Rightarrow> bool"
    and hatred homicide :: "'a"
  assumes "rank hatred = rank homicide"
    "gravest (rank homicide)"
  shows "gravest (rank hatred)"
  using assms by simp

lemma the_inference_from_love_as_the_end_of_service_uses_a_reversal_rule_for_opposites:
  fixes orderedTo better worse :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and opposite :: "'a \<Rightarrow> 'a"
    and service love :: "'a"
  assumes "orderedTo service love"
    "\<forall> a b. orderedTo a b \<longrightarrow> better b a"
    "\<forall> a b. better a b \<longrightarrow> worse (opposite a) (opposite b)"
  shows "worse (opposite love) (opposite service)"
  using assms by blast

lemma augustines_criterion_of_harm_can_rank_an_external_injury_above_the_unexpressed_hatred:
  fixes moreLoss worseForRecipient :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and injury hatred :: "'a"
  assumes "moreLoss injury hatred"
    "\<forall> a b. moreLoss a b \<longrightarrow> worseForRecipient a b"
  shows "\<not> (\<forall> a. \<not> worseForRecipient a hatred)"
  using assms by blast

lemma the_second_opposing_argument_locates_hatred_among_interior_movements_in_the_comparison_attributed_to_chrysostom:
  fixes interior external :: "'a \<Rightarrow> bool"
    and lighterOnThisReading :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and hatred homicide :: "'a"
  assumes "interior hatred"
    "external homicide"
    "\<forall> a b. interior a \<longrightarrow> external b \<longrightarrow> lighterOnThisReading a b"
  shows "lighterOnThisReading hatred homicide"
  using assms by blast

lemma the_two_rankings_used_in_the_objections_cannot_be_identified_when_they_reverse_a_pair:
  fixes worseInWill greaterHarm :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and hatred injury :: "'a"
  assumes "worseInWill hatred injury"
    "greaterHarm injury hatred"
    "\<forall> a b. greaterHarm a b \<longrightarrow> \<not> greaterHarm b a"
  shows "\<not> (\<forall> a b. worseInWill a b \<longrightarrow> greaterHarm a b)"
  using assms by (rule the_disorder_of_a_will_and_the_harm_suffered_follow_different_comparisons)

lemma the_objection_from_charitys_priority_transfers_generative_priority_to_its_direct_opposite:
  fixes principal :: "'v \<Rightarrow> bool"
    and capital :: "'f \<Rightarrow> bool"
    and opposite :: "'v \<Rightarrow> 'f"
    and charity :: "'v"
  assumes "principal charity"
    "\<forall> v. principal v \<longrightarrow> capital (opposite v)"
  shows "capital (opposite charity)"
  using assms by blast

lemma the_objection_from_romans_seeks_a_correspondence_between_priority_among_passions_and_priority_among_vices:
  fixes priorPassion :: "'p \<Rightarrow> bool"
    and followsPassion :: "'v \<Rightarrow> 'p \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
    and passion :: "'p"
    and vice :: "'v"
  assumes "priorPassion passion"
    "followsPassion vice passion"
    "\<forall> v p. followsPassion v p \<longrightarrow> priorPassion p \<longrightarrow> capital v"
  shows "capital vice"
  using assms by blast

lemma taking_moral_evil_as_the_object_of_hatred_would_establish_capital_status_only_with_an_extra_causal_rule:
  fixes primaryRegardingEvil usualSource capital :: "'v \<Rightarrow> bool"
    and hatred :: "'v"
  assumes "primaryRegardingEvil hatred"
    "\<forall> v. primaryRegardingEvil v \<longrightarrow> usualSource v"
    "\<forall> v. usualSource v \<longrightarrow> capital v"
  shows "capital hatred"
  using assms by blast

lemma gregorys_omission_of_hatred_excludes_it_when_his_enumeration_exhausts_the_capital_vices:
  fixes enumerated capital :: "'v \<Rightarrow> bool"
    and hatred :: "'v"
  assumes "\<not> enumerated hatred"
    "\<forall> v. capital v \<longrightarrow> enumerated v"
  shows "\<not> capital hatred"
  using assms by blast

lemma the_natural_priority_of_love_makes_its_loss_later_in_the_order_of_dissolution:
  fixes priorFormation laterLoss :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and naturalLove lesser :: "'v"
  assumes "priorFormation naturalLove lesser"
    "\<forall> x y. priorFormation x y \<longrightarrow> laterLoss x y"
    "\<forall> x y. laterLoss x y \<longrightarrow> \<not> laterLoss y x"
  shows "\<not> laterLoss lesser naturalLove"
  using assms by (rule what_is_lost_last_need_not_initiate_the_loss_of_virtue)

lemma aversion_to_a_natural_harm_and_aversion_to_a_connatural_good_presuppose_different_conditions:
  fixes naturalGood naturallyHarmful hated :: "'o \<Rightarrow> bool"
    and requiresCorruption :: "'o \<Rightarrow> bool"
    and health injury :: "'o"
  assumes "naturalGood health"
    "hated health"
    "naturallyHarmful injury"
    "\<forall> x. naturalGood x \<longrightarrow> hated x \<longrightarrow> requiresCorruption x"
    "\<forall> x. naturallyHarmful x \<longrightarrow> \<not> requiresCorruption x"
  shows "requiresCorruption health \<and> \<not> requiresCorruption injury"
  using assms by blast

lemma apparent_evil_can_be_a_real_connatural_good_and_so_fails_to_entail_true_evil:
  fixes trueGood appearsEvil trueEvil :: "'o \<Rightarrow> bool"
    and object :: "'o"
  assumes "trueGood object"
    "appearsEvil object"
    "\<forall> x. trueGood x \<longrightarrow> \<not> trueEvil x"
  shows "\<not> (\<forall> x. appearsEvil x \<longrightarrow> trueEvil x)"
  using assms by blast

lemma the_objection_from_the_presence_of_a_hated_evil_assumes_one_exclusive_order_of_affective_causation:
  fixes causes :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and hatred enviousSorrow :: "'p"
  assumes "causes hatred enviousSorrow"
    "\<forall> p q. causes p q \<longrightarrow> \<not> causes q p"
  shows "\<not> causes enviousSorrow hatred"
  using assms by blast

lemma the_argument_from_the_remoteness_of_god_requires_envy_to_address_the_ultimate_object_directly:
  fixes proximate envied :: "'o \<Rightarrow> bool"
    and envyExplainsHatredOf :: "'o \<Rightarrow> bool"
    and god neighbor :: "'o"
  assumes "\<not> proximate god"
    "\<forall> x. envied x \<longrightarrow> proximate x"
    "envyExplainsHatredOf neighbor \<longrightarrow> envied god"
  shows "\<not> envyExplainsHatredOf neighbor"
  using assms by blast

lemma augustines_observation_that_anger_grows_into_hatred_excludes_envy_only_if_causes_are_unique:
  fixes producesHatred :: "'c \<Rightarrow> bool"
    and anger envy :: "'c"
  assumes "producesHatred anger"
    "\<forall> x y. producesHatred x \<longrightarrow> producesHatred y \<longrightarrow> x = y"
    "anger \<noteq> envy"
  shows "\<not> producesHatred envy"
  using assms by blast

lemma gregorys_genealogy_gives_hatred_a_source_in_envy_without_requiring_uniqueness_of_cause:
  fixes givesRiseTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and envy hatred :: "'v"
  assumes "givesRiseTo envy hatred"
  shows "\<exists> v. givesRiseTo v hatred"
  using assms by blast

lemma the_order_from_love_to_joy_and_the_move_from_joy_to_renewed_love_can_both_hold:
  fixes nextLove :: nat
  assumes reflection: "Moral_Passion_Order.stage Joy < nextLove"
  shows "Moral_Passion_Order.stage Love < nextLove"
proof -
  from love_desire_enjoyment have earlier: "Moral_Passion_Order.stage Love < Moral_Passion_Order.stage Desire" and later: "Moral_Passion_Order.stage Desire < Moral_Passion_Order.stage Joy" by auto
  from earlier later have "Moral_Passion_Order.stage Love < Moral_Passion_Order.stage Joy" by (rule less_trans)
  from this reflection show ?thesis by (rule less_trans)
qed

lemma envy_of_a_neighbor_can_be_an_indirect_cause_of_aversion_to_god_apprehended_in_an_effect:
  fixes reaches :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and envy neighborHatred divineAversion :: "'c"
  assumes "reaches envy neighborHatred"
    "reaches neighborHatred divineAversion"
    "\<forall> x y z. reaches x y \<longrightarrow> reaches y z \<longrightarrow> reaches x z"
  shows "reaches envy divineAversion"
  using assms by blast

lemma the_sources_in_envy_and_persistent_anger_can_explain_hatred_under_different_descriptions:
  fixes envied appearsEvil objectOfAversion persistsInAnger unmeasuredIllWill :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "envied good"
    "\<forall> g. envied g \<longrightarrow> appearsEvil g"
    "\<forall> g. appearsEvil g \<longrightarrow> objectOfAversion g"
    "persistsInAnger good"
    "\<forall> g. persistsInAnger g \<longrightarrow> unmeasuredIllWill g"
  shows "objectOfAversion good \<and> unmeasuredIllWill good"
proof (rule conjI)
  from assms(1-3) show "objectOfAversion good" by (rule envy_can_turn_anothers_good_into_an_object_of_hatred)
  from assms(4,5) show "unmeasuredIllWill good" by blast
qed

end
