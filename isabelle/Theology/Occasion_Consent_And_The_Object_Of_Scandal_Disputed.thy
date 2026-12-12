theory Occasion_Consent_And_The_Object_Of_Scandal_Disputed
  imports Civil_And_Ecclesial_Unity_Disputed Charity_And_Scandal Lombard_Providence
begin

lemma the_objection_from_augustines_broader_definition_of_sin_requires_every_mode_of_a_genus_to_occur_in_the_species:
  fixes inwardOnly outward strictScandal :: "'a \<Rightarrow> bool"
    and thought :: "'a"
  assumes "inwardOnly thought"
    "strictScandal thought"
    "\<forall> a. inwardOnly a \<longrightarrow> \<not> outward a"
  shows "\<not> (\<forall> a. strictScandal a \<longrightarrow> outward a)"
  using assms by blast

lemma taking_less_upright_as_strictly_below_the_best_would_include_genuinely_virtuous_acts_in_that_description:
  fixes virtuous :: "'a \<Rightarrow> bool"
    and moreUpright :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and better lesser :: "'a"
  assumes "virtuous lesser"
    "moreUpright better lesser"
  shows "\<exists> a. virtuous a \<and> (\<exists> b. moreUpright b a)"
  using assms by blast

lemma the_objection_to_occasion_in_the_definition_depends_on_equating_every_occasion_with_an_accident_of_its_subject:
  fixes accidental canSpecify :: "'f \<Rightarrow> bool"
    and occasion :: "'f"
  assumes "accidental occasion"
    "\<forall> f. accidental f \<longrightarrow> \<not> canSpecify f"
  shows "\<not> canSpecify occasion"
  using assms by blast

lemma allowing_any_deed_to_be_taken_as_an_occasion_would_count_every_deed_only_if_taking_implied_giving:
  fixes canBeTaken culpablyGives :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. canBeTaken a"
    "\<forall> a. canBeTaken a \<longrightarrow> culpablyGives a"
  shows "\<forall> a. culpablyGives a"
  using assms by blast

lemma the_argument_from_romans_fourteen_questions_a_definition_that_identifies_three_terms_in_the_enumeration:
  fixes offended scandalized :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "offended response"
    "\<not> scandalized response"
  shows "\<not> (\<forall> a. offended a \<longleftrightarrow> scandalized a)"
  using assms by blast

lemma jeromes_reading_of_matthew_places_a_word_or_deed_between_the_other_person_and_a_possible_fall:
  fixes wordOrDeed givesOccasion fitsJerome :: "'a \<Rightarrow> bool"
    and obstacle :: "'a"
  assumes "wordOrDeed obstacle"
    "givesOccasion obstacle"
    "\<forall> a. wordOrDeed a \<longrightarrow> givesOccasion a \<longrightarrow> fitsJerome a"
  shows "fitsJerome obstacle"
  using assms by blast

lemma an_unexpressed_thought_cannot_function_as_an_outward_example_to_another:
  fixes unexpressed perceptibleToOther givesExample :: "'a \<Rightarrow> bool"
    and thought :: "'a"
  assumes "unexpressed thought"
    "\<forall> a. unexpressed a \<longrightarrow> \<not> perceptibleToOther a"
    "\<forall> a. givesExample a \<longrightarrow> perceptibleToOther a"
  shows "\<not> givesExample thought"
  using assms by blast

lemma a_normative_defect_and_a_lower_rank_among_upright_acts_are_logically_different:
  fixes surpassed hasAppearanceOfWrong intrinsicallyWrong lessRightHere :: "'a \<Rightarrow> bool"
    and goodAct :: "'a"
  assumes "surpassed goodAct"
    "\<not> intrinsicallyWrong goodAct"
    "\<not> hasAppearanceOfWrong goodAct"
    "\<forall> a. lessRightHere a \<longrightarrow> intrinsicallyWrong a \<or> hasAppearanceOfWrong a"
  shows "surpassed goodAct \<and> \<not> lessRightHere goodAct"
  using assms by blast

lemma another_persons_outward_example_can_supply_an_occasion_without_determining_the_response_of_the_will:
  fixes givesOccasion actualFall :: "'a \<Rightarrow> bool"
    and exampleToOther :: "'a"
  assumes "givesOccasion exampleToOther"
    "\<not> actualFall exampleToOther"
  shows "\<not> (\<forall> a. givesOccasion a \<longrightarrow> actualFall a)"
  using assms by (rule a_stumbling_block_provides_an_occasion_without_necessitating_a_fall)

datatype reception_of_occasion = FollowsInducement | ResistsInducement | EnviesUprightDeed

fun active_and_passive_scandal :: "reception_of_occasion \<Rightarrow> bool \<times> bool" where
  "active_and_passive_scandal FollowsInducement = (True,True)" |
  "active_and_passive_scandal ResistsInducement = (True,False)" |
  "active_and_passive_scandal EnviesUprightDeed = (False,True)"

lemma the_three_cases_named_in_the_reply_separate_active_and_passive_scandal_in_both_directions:
  "(\<exists>r. active_and_passive_scandal r = (True,True)) \<and>
    \<not> (\<forall>r. fst (active_and_passive_scandal r) \<longrightarrow> snd (active_and_passive_scandal r)) \<and>
    \<not> (\<forall>r. snd (active_and_passive_scandal r) \<longrightarrow> fst (active_and_passive_scandal r))"
proof -
  have joint: "\<exists>r. active_and_passive_scandal r = (True,True)" by (rule exI[of _ FollowsInducement], simp)
  have active_only: "\<not> (fst (active_and_passive_scandal ResistsInducement) \<longrightarrow> snd (active_and_passive_scandal ResistsInducement))" by simp
  have passive_only: "\<not> (snd (active_and_passive_scandal EnviesUprightDeed) \<longrightarrow> fst (active_and_passive_scandal EnviesUprightDeed))" by simp
  from joint active_only passive_only show ?thesis by blast
qed

lemma indignation_at_anothers_fault_can_occur_without_the_spiritual_fall_at_issue_in_scandal:
  fixes indignant actualFall strictScandal :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "indignant response"
    "\<not> actualFall response"
    "\<forall> a. strictScandal a \<longrightarrow> actualFall a"
  shows "\<exists> a. indignant a \<and> \<not> strictScandal a"
  using assms by blast

lemma the_objection_from_matthews_necessity_requires_absolute_necessitation_to_exclude_the_voluntary:
  fixes necessitated voluntary fault :: "'a \<Rightarrow> bool"
    and event :: "'a"
  assumes "necessitated event"
    "\<forall> a. necessitated a \<longrightarrow> \<not> voluntary a"
    "\<forall> a. fault a \<longrightarrow> voluntary a"
  shows "\<not> fault event"
  using assms by blast

lemma the_objection_from_peters_concern_treats_every_use_of_scandal_as_the_same_culpable_kind:
  fixes movedByAffection calledScandal sinful :: "'a \<Rightarrow> bool"
    and protest :: "'a"
  assumes "movedByAffection protest"
    "calledScandal protest"
    "\<forall> a. movedByAffection a \<longrightarrow> \<not> sinful a"
  shows "\<exists> a. calledScandal a \<and> \<not> sinful a"
  using assms by blast

lemma the_physical_analogy_allows_a_stumble_without_a_fall:
  fixes stumbles falls :: "'a \<Rightarrow> bool"
    and footsteps :: "'a"
  assumes "stumbles footsteps"
    "\<not> falls footsteps"
  shows "\<not> (\<forall> a. stumbles a \<longrightarrow> falls a)"
  using assms by blast

lemma the_opposing_argument_reasons_from_defective_rectitude_to_the_fault_of_scandal:
  fixes scandal hasDefect sinful :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. scandal a \<longrightarrow> hasDefect a"
    "\<forall> a. hasDefect a \<longrightarrow> sinful a"
  shows "\<forall> a. scandal a \<longrightarrow> sinful a"
  using assms by blast

lemma the_foreknown_occurrence_in_matthew_eighteen_does_not_remove_the_contingency_of_the_event_across_alternatives:
  fixes foreknown occurs :: "'w \<Rightarrow> bool"
    and actual :: "'w"
  assumes "\<forall> w. foreknown w \<longrightarrow> occurs w"
    "foreknown actual"
    "\<exists> w. \<not> occurs w"
  shows "occurs actual \<and> (\<exists> w. \<not> occurs w \<and> \<not> foreknown w)"
  using assms by (rule foreknowledge_is_infallible_in_each_circumstance)

lemma peters_affectionate_objection_can_be_an_impediment_under_the_broader_use_of_scandal:
  fixes motivatedByCare impedes calledScandalBroadly :: "'a \<Rightarrow> bool"
    and protest :: "'a"
  assumes "motivatedByCare protest"
    "impedes protest"
    "\<forall> a. impedes a \<longrightarrow> calledScandalBroadly a"
  shows "motivatedByCare protest \<and> calledScandalBroadly protest"
  using assms by blast

lemma a_spiritual_stumble_implies_some_hindrance_even_when_it_does_not_complete_a_grave_fall:
  fixes spiritualStumble hindersProgress someFault :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. spiritualStumble a \<longrightarrow> hindersProgress a"
    "\<forall> a. hindersProgress a \<longrightarrow> someFault a"
  shows "\<forall> a. spiritualStumble a \<longrightarrow> someFault a"
  using assms by blast

lemma the_generalization_identifies_sin_and_scandal_only_if_defective_rectitude_suffices_for_scandal:
  fixes sin deficient scandal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sin a \<longrightarrow> deficient a"
    "\<forall> a. deficient a \<longrightarrow> scandal a"
  shows "\<forall> a. sin a \<longrightarrow> scandal a"
  using assms by blast

lemma the_argument_from_aristotles_separability_condition_needs_the_impossibility_of_scandal_apart_from_another_fault:
  fixes distinctKind canOccurApart :: "'v \<Rightarrow> bool"
    and scandal :: "'v"
  assumes "\<forall> v. distinctKind v \<longrightarrow> canOccurApart v"
    "\<not> canOccurApart scandal"
  shows "\<not> distinctKind scandal"
  using assms by blast

lemma public_visibility_alone_cannot_specify_a_distinct_fault_under_the_objections_reading:
  fixes specifiedByVisibility distinctive :: "'a \<Rightarrow> bool"
    and scandal :: "'a"
  assumes "specifiedByVisibility scandal"
    "\<forall> a. specifiedByVisibility a \<longrightarrow> \<not> distinctive a"
  shows "\<not> distinctive scandal"
  using assms by blast

lemma romans_fourteen_is_read_as_opposing_the_fault_in_question_to_the_requirement_of_charity:
  fixes opposedToCharity distinctive :: "'v \<Rightarrow> bool"
    and offense :: "'v"
  assumes "opposedToCharity offense"
    "\<forall> v. opposedToCharity v \<longrightarrow> distinctive v"
  shows "distinctive offense"
  using assms by blast

lemma a_shared_material_occasion_leaves_the_specific_intention_of_harming_a_neighbor_underdetermined:
  fixes occasion intendsFall :: "'a \<Rightarrow> bool"
    and deliberate incidental :: "'a"
  assumes "occasion incidental"
    "intendsFall deliberate"
    "\<not> intendsFall incidental"
  shows "deliberate \<noteq> incidental \<and> occasion incidental"
  using assms by (rule the_intended_spiritual_harm_gives_one_form_of_scandal_its_specific_object)

lemma an_act_with_an_appearance_of_wrong_can_give_scandal_even_when_its_underlying_deed_lacks_that_fault:
  fixes givesOccasion intrinsicallyWrong :: "'a \<Rightarrow> bool"
    and outwardDeed :: "'a"
  assumes "givesOccasion outwardDeed"
    "\<not> intrinsicallyWrong outwardDeed"
  shows "\<not> (\<forall> a. givesOccasion a \<longrightarrow> intrinsicallyWrong a)"
  using assms by blast

lemma publicness_does_not_suffice_for_the_specific_fault_without_the_defining_intention:
  fixes public intendsFall scandalByIntention :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "public act"
    "\<not> intendsFall act"
    "\<forall> a. scandalByIntention a \<longrightarrow> intendsFall a"
  shows "public act \<and> \<not> scandalByIntention act"
  using assms by blast

end
