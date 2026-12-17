theory Unity_And_Comparisons_Of_Gravity_Disputed
  imports Truth_Manner_And_Contention_Disputed Charity_And_Schism
begin

lemma isaiahs_account_of_separation_supports_the_generalization_only_if_every_separation_counts_as_schism:
  fixes sin separates schism :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sin a \<longrightarrow> separates a"
    "\<forall> a. separates a \<longrightarrow> schism a"
  shows "\<forall> a. sin a \<longrightarrow> schism a"
  using assms by blast

lemma the_objection_from_ambrose_would_classify_every_fault_as_schism_if_any_disobedience_were_sufficient:
  fixes sin disobedience schism :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sin a \<longrightarrow> disobedience a"
    "\<forall> a. disobedience a \<longrightarrow> schism a"
  shows "\<forall> a. sin a \<longrightarrow> schism a"
  using assms by blast

lemma sharing_the_effect_of_division_would_identify_two_vices_only_if_that_effect_determined_the_kind:
  fixes effect :: "'k \<Rightarrow> 'r"
    and schism heresy :: "'k"
    and separation :: "'r"
  assumes "effect schism = separation"
    "effect heresy = separation"
    "\<forall> a b. effect a = effect b \<longrightarrow> a = b"
  shows "schism = heresy"
  using assms by metis

lemma augustines_example_allows_rupture_of_communion_while_professed_belief_and_rite_are_shared:
  fixes separates sharesFaith sharesRite departsInDoctrine :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "separates person \<and> sharesFaith person \<and> sharesRite person"
    "\<forall> p. sharesFaith p \<longrightarrow> \<not> departsInDoctrine p"
  shows "\<exists> p. separates p \<and> sharesRite p \<and> \<not> departsInDoctrine p"
  using assms by blast

lemma an_incidental_division_following_a_disordered_choice_can_fall_short_of_the_intent_specifying_schism:
  fixes divides intendsSeparation schismProper :: "'a \<Rightarrow> bool"
    and choice :: "'a"
  assumes "divides choice"
    "\<not> intendsSeparation choice"
    "\<forall> a. schismProper a \<longrightarrow> intendsSeparation a"
  shows "divides choice \<and> \<not> schismProper choice"
  using assms by (rule disrupting_unity_as_an_intended_end_differs_from_incidental_disagreement)

lemma disobedience_without_refusal_of_judgment_furnishes_the_reply_with_a_counterexample:
  fixes disobeys refusesJudgment schismProper :: "'a \<Rightarrow> bool"
    and breach :: "'a"
  assumes "disobeys breach"
    "\<not> refusesJudgment breach"
    "\<forall> a. schismProper a \<longrightarrow> refusesJudgment a"
  shows "\<not> (\<forall> a. disobeys a \<longrightarrow> schismProper a)"
  using assms by blast

lemma a_one_way_inclusion_from_heresy_to_schism_can_coexist_with_an_earlier_rupture_before_doctrinal_departure:
  fixes schismatic heretical sharesDoctrine :: "'p \<Rightarrow> bool"
    and initial :: "'p"
  assumes "\<forall> p. heretical p \<longrightarrow> schismatic p"
    "schismatic initial"
    "sharesDoctrine initial"
    "\<forall> p. sharesDoctrine p \<longrightarrow> \<not> heretical p"
  shows "(\<forall> p. heretical p \<longrightarrow> schismatic p) \<and> \<not> (\<forall> p. schismatic p \<longrightarrow> heretical p)"
  using assms by blast

lemma the_comparison_between_exodus_and_numbers_requires_an_order_reflecting_reading_of_the_narrated_consequences:
  fixes consequence :: "'f \<Rightarrow> 'p"
    and moreSevere :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and schism idolatry :: "'f"
  assumes "moreSevere (consequence schism) (consequence idolatry)"
    "\<forall> x y. moreSevere (consequence x) (consequence y) \<longrightarrow> graver x y"
  shows "graver schism idolatry"
  using assms by blast

lemma the_objection_from_the_common_good_compares_ecclesial_unity_to_the_good_of_a_single_believer:
  fixes objectOf :: "'f \<Rightarrow> 'g"
    and greater :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and schism unbelief :: "'f"
    and common personal :: "'g"
  assumes "objectOf schism = common"
    "objectOf unbelief = personal"
    "greater common personal"
    "\<forall> x y. greater (objectOf x) (objectOf y) \<longrightarrow> graver x y"
  shows "graver schism unbelief"
  using assms by metis

lemma the_objection_from_charitys_excellence_requires_each_offense_to_oppose_the_virtue_under_its_highest_object:
  fixes higherVirtue :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and contrary :: "'f \<Rightarrow> 'v"
    and graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and charity faith :: "'v"
    and schism unbelief :: "'f"
  assumes "higherVirtue charity faith"
    "contrary schism = charity"
    "contrary unbelief = faith"
    "\<forall> x y. higherVirtue (contrary x) (contrary y) \<longrightarrow> graver x y"
  shows "graver schism unbelief"
  using assms by metis

lemma the_opposing_argument_counts_doctrinal_departure_as_an_additional_disorder_in_the_comparison:
  fixes addsErrorTo graver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and heresy schism :: "'f"
  assumes "addsErrorTo heresy schism"
    "\<forall> x y. addsErrorTo x y \<longrightarrow> graver x y"
  shows "graver heresy schism"
  using assms by blast

lemma the_ten_tribes_example_does_not_isolate_the_consequence_of_separation_alone:
  fixes division idolatry separationAlone :: "'e \<Rightarrow> bool"
    and tenTribes :: "'e"
  assumes "division tenTribes \<and> idolatry tenTribes"
    "\<forall> e. separationAlone e \<longrightarrow> \<not> idolatry e"
  shows "division tenTribes \<and> \<not> separationAlone tenTribes"
  using assms by blast

lemma the_common_good_of_a_community_may_exceed_a_members_good_yet_be_ordered_to_a_higher_end:
  fixes outranks :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and divineTruth ecclesialUnity membersGood :: "'g"
  assumes "outranks ecclesialUnity membersGood"
    "outranks divineTruth ecclesialUnity"
    "\<forall> x y z. outranks x y \<longrightarrow> outranks y z \<longrightarrow> outranks x z"
  shows "outranks divineTruth membersGood \<and> outranks ecclesialUnity membersGood"
  using assms by blast

lemma a_comparison_with_charitys_secondary_object_does_not_measure_every_offense_against_its_principal_object:
  fixes objectOf :: "'f \<Rightarrow> 'g"
    and outranks :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and graverByKind :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and unbelief division :: "'f"
    and divineTruth sharedUnity :: "'g"
  assumes "objectOf unbelief = divineTruth"
    "objectOf division = sharedUnity"
    "outranks divineTruth sharedUnity"
    "\<forall> x y. outranks (objectOf x) (objectOf y) \<longrightarrow> graverByKind x y"
  shows "graverByKind unbelief division"
  using assms by metis

end
