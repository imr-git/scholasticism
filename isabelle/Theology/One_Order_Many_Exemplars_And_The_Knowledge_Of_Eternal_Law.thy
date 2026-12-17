theory One_Order_Many_Exemplars_And_The_Knowledge_Of_Eternal_Law
  imports Aquinas_TheFirstTruthAndManyReflectedTruths Aquinas_OneInteriorWordAndTheManyThingsItExpresses Aquinas_ExemplarsAndTheOrderOfAWhole Learning_Virtue_Under_Law_And_The_Acts_Proper_To_A_Lawgiver
begin

lemma two_distinct_proper_exemplars_cannot_both_be_identical_to_a_single_rule:
  fixes first second law :: "'k"
  assumes "first \<noteq> second"
  shows "\<not> (first = law \<and> second = law)"
  using assms by metis

lemma distinct_exemplars_of_particular_natures_can_order_their_effects_to_one_common_good:
  fixes first second :: "'p"
    and mode :: "'p \<Rightarrow> 'k"
    and ideaOf :: "'k \<Rightarrow> 'p \<Rightarrow> bool"
    and means :: "'p \<Rightarrow> 'k"
    and aim :: "'p \<Rightarrow> 'e"
    and common :: "'e"
  assumes "mode first \<noteq> mode second"
    "\<forall> x. ideaOf (mode x) x"
    "means first = means second"
    "aim first = common"
    "aim second = common"
  shows "(\<exists> f g. f \<noteq> g \<and> ideaOf f first \<and> ideaOf g second) \<and> aim first = aim second"
proof -
  note many = one_essence_can_be_considered_under_several_creaturely_modes_of_imitation[where first=first and second=second and mode=mode and ideaOf=ideaOf and means=means, OF assms(1-3)]
  from many assms(4,5) show ?thesis by auto
qed

lemma identifying_an_essential_ratio_with_a_personal_word_requires_that_what_is_promulgated_in_the_word_share_its_personal_predication:
  fixes law ratio word :: "'k"
    and expressedBy :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and personal :: "'k \<Rightarrow> bool"
  assumes "expressedBy law word"
    "personal word"
    "\<forall> x w. expressedBy x w \<longrightarrow> personal w \<longrightarrow> personal x"
    "\<not> personal ratio"
  shows "law \<noteq> ratio"
  using assms by metis

lemma one_personal_word_can_express_diverse_creatures_and_an_essential_rule_without_making_every_content_a_personal_name:
  fixes first second law :: "'p"
    and word :: "'k"
    and through knownIn :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
    and exemplar respect :: "'p \<Rightarrow> 'k"
    and personalContent :: "'p \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "through first word \<and> through second word"
    "\<forall> x. through x word \<longrightarrow> exemplar x = word"
    "\<forall> x. through x word \<longrightarrow> knownIn x (exemplar x)"
    "respect first \<noteq> respect second"
    "knownIn law word"
    "\<not> personalContent law"
  shows "(knownIn first word \<and> knownIn second word) \<and> knownIn law word \<and> \<not> (\<forall> p. knownIn p word \<longrightarrow> personalContent p)"
proof -
  note contents = two_different_ideal_respects_can_terminate_in_one_word_as_divine_art[where first=first and second=second and word=word and through=through and knownIn=knownIn and exemplar=exemplar and respect=respect, OF assms(1-5)]
  from contents assms(6,7) show ?thesis by blast
qed

lemma a_conceptual_difference_between_truth_and_reason_excludes_their_identity_as_a_reality_only_under_an_extra_premise:
  fixes law truth reason :: "'k"
    and differsInAccount :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "law = truth"
    "differsInAccount truth reason"
    "\<forall> x y. differsInAccount x y \<longrightarrow> x \<noteq> y"
  shows "law \<noteq> reason"
  using assms by metis

lemma god_measures_a_created_intellect_even_where_a_created_judgment_receives_its_truth_from_what_is_judged:
  fixes god being understanding mind fact :: "'k"
    and measures :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "god = being"
    "being = understanding"
    "\<forall> x. x \<noteq> god \<longrightarrow> measures understanding x"
    "mind \<noteq> god"
    "measures fact mind"
    "\<not> measures fact god"
  shows "(measures god mind \<and> measures fact mind) \<and> \<not> (\<forall> x. measures x mind \<longrightarrow> measures x god)"
proof -
  note first = identity_of_divine_being_and_understanding_yields_one_measure_for_every_created_being_and_knower[where god=god and divineBeing=being and understanding=understanding and createdIntellect=mind and measures=measures, OF assms(1-4)]
  from first assms(5,6) show ?thesis by blast
qed

lemma augustines_unvarying_obligation_follows_the_identification_of_eternal_law_with_the_highest_reason:
  fixes law highest :: "'k"
    and owesObedience :: "'t \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "law = highest"
    "\<forall> t. owesObedience t highest"
  shows "\<forall> t. owesObedience t law"
  using assms by metis

lemma the_spirits_exclusive_knowledge_in_first_corinthians_challenges_created_knowledge_if_every_mode_of_knowing_is_treated_as_immediate:
  fixes hearer spirit :: "'p"
    and knows reachesDepth :: "'p \<Rightarrow> bool"
  assumes "hearer \<noteq> spirit"
    "\<forall> p. reachesDepth p \<longrightarrow> p = spirit"
    "\<forall> p. knows p \<longrightarrow> reachesDepth p"
  shows "\<not> knows hearer"
  using assms by blast

lemma created_effects_can_manifest_something_of_god_to_a_person_who_lacks_direct_knowledge_of_the_divine_depths:
  fixes reader :: "'p"
    and effect :: "'e"
    and perceives manifests :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and knowsThroughEffect directlyKnows :: "'p \<Rightarrow> bool"
  assumes "perceives reader effect"
    "\<forall> p e. perceives p e \<longrightarrow> manifests p e"
    "\<forall> p e. manifests p e \<longrightarrow> knowsThroughEffect p"
    "\<not> directlyKnows reader"
  shows "(knowsThroughEffect reader \<and> \<not> directlyKnows reader) \<and> \<not> (\<forall> p. knowsThroughEffect p \<longrightarrow> directlyKnows p)"
  using assms by blast

lemma ignorance_of_one_part_of_the_world_order_excludes_knowledge_of_the_law_only_if_every_knower_must_grasp_every_part:
  fixes learner :: "'p"
    and hidden :: "'e"
    and knowsLaw :: "'p \<Rightarrow> bool"
    and understands :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> understands learner hidden"
    "\<forall> p. knowsLaw p \<longrightarrow> (\<forall> e. understands p e)"
  shows "\<not> knowsLaw learner"
  using assms by blast

lemma knowing_a_rule_from_its_manifest_effects_can_leave_part_of_the_order_it_directs_uncomprehended:
  fixes learner :: "'p"
    and visible hidden :: "'e"
    and knows :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and participates graspsAll :: "'p \<Rightarrow> bool"
  assumes "knows learner visible"
    "\<forall> p. knows p visible \<longrightarrow> participates p"
    "\<not> knows learner hidden"
    "\<forall> p. graspsAll p \<longrightarrow> knows p hidden"
  shows "(participates learner \<and> \<not> graspsAll learner) \<and> visible \<noteq> hidden"
  using assms by metis

lemma the_prohibition_on_judging_eternal_law_implies_ignorance_only_if_the_judgment_tied_to_knowledge_is_the_prohibited_judgment:
  fixes subject :: "'p"
    and knows judges :: "'p \<Rightarrow> bool"
  assumes "\<not> judges subject"
    "\<forall> p. knows p \<longrightarrow> judges p"
  shows "\<not> knows subject"
  using assms by blast

lemma discriminating_whether_a_statement_is_true_does_not_put_the_knower_in_a_position_to_revise_the_standard:
  fixes subject :: "'p"
    and knows discerns superior revises :: "'p \<Rightarrow> bool"
  assumes "knows subject"
    "\<forall> p. knows p \<longrightarrow> discerns p"
    "\<not> superior subject"
    "\<forall> p. revises p \<longrightarrow> superior p"
  shows "(discerns subject \<and> \<not> revises subject) \<and> \<not> (\<forall> p. discerns p \<longrightarrow> revises p)"
  using assms by blast

lemma augustines_impressed_notion_supplies_a_mode_of_knowledge_for_the_person_in_whom_it_is_present:
  fixes learner :: "'p"
    and carriesNotion recognizesRule :: "'p \<Rightarrow> bool"
  assumes "carriesNotion learner"
    "\<forall> p. carriesNotion p \<longrightarrow> recognizesRule p"
  shows "recognizesRule learner"
  using assms by blast

lemma the_disordered_impulse_yields_a_counterexample_to_derivation_if_its_resistance_to_god_is_the_respect_under_which_it_is_called_law:
  fixes impulse :: "'k"
    and calledLaw contrary derived :: "'k \<Rightarrow> bool"
  assumes "calledLaw impulse"
    "contrary impulse"
    "\<forall> x. contrary x \<longrightarrow> \<not> derived x"
  shows "\<not> (\<forall> x. calledLaw x \<longrightarrow> derived x)"
  using assms by blast

lemma the_fomes_derives_from_eternal_justice_as_a_penalty_while_its_inclination_against_reason_cannot_supply_a_rule_for_action:
  fixes fomes :: "'i"
    and oppositional rational penal named derivedAsPenalty :: "'i \<Rightarrow> bool"
  assumes "oppositional fomes"
    "penal fomes"
    "\<forall> x. rational x \<longrightarrow> \<not> oppositional x"
    "\<forall> x. penal x \<longrightarrow> named x"
    "\<forall> x. penal x \<longrightarrow> derivedAsPenalty x"
  shows "(derivedAsPenalty fomes \<and> named fomes \<and> \<not> rational fomes) \<and> \<not> (\<forall> x. derivedAsPenalty x \<longrightarrow> rational x)"
proof -
  note distinction = the_penal_origin_of_the_fomes_can_explain_its_name_as_law_without_giving_its_disordered_inclination_directive_authority[where fomes=fomes and opposesReason=oppositional and directlyRational=rational and penalConsequence=penal and calledLawByOrigin=named, OF assms(1-4)]
  from distinction assms(2,5) show ?thesis by blast
qed

lemma isaiahs_indictment_of_an_unjust_statute_excludes_unqualified_derivation_of_everything_called_law_from_justice:
  fixes statute :: "'n"
    and calledLaw unjust derivedAsJust :: "'n \<Rightarrow> bool"
  assumes "calledLaw statute \<and> unjust statute"
    "\<forall> n. derivedAsJust n \<longrightarrow> \<not> unjust n"
  shows "\<not> (\<forall> n. calledLaw n \<longrightarrow> derivedAsJust n)"
  using assms by blast

lemma an_unjust_enactment_can_retain_the_likeness_conferred_by_public_office_while_lacking_the_rectitude_required_of_law:
  fixes statute :: "'n"
    and ruler :: "'p"
    and issues :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and holdsOffice :: "'p \<Rightarrow> bool"
    and resemblesLaw deviates rightlyOrders :: "'n \<Rightarrow> bool"
  assumes "issues ruler statute"
    "holdsOffice ruler"
    "\<forall> p n. holdsOffice p \<longrightarrow> issues p n \<longrightarrow> resemblesLaw n"
    "deviates statute"
    "\<forall> n. rightlyOrders n \<longrightarrow> \<not> deviates n"
  shows "(resemblesLaw statute \<and> \<not> rightlyOrders statute) \<and> \<not> (\<forall> n. resemblesLaw n \<longrightarrow> rightlyOrders n)"
  using assms by blast

lemma a_civil_law_that_leaves_a_fault_unpunished_cannot_duplicate_every_consequence_of_providence:
  fixes deed :: "'a"
    and civilSanction providentialJudgment :: "'a \<Rightarrow> bool"
  assumes "\<not> civilSanction deed"
    "providentialJudgment deed"
  shows "\<not> (\<forall> a. providentialJudgment a \<longrightarrow> civilSanction a)"
  using assms by blast

lemma civil_toleration_from_limited_competence_can_fulfill_a_higher_order_without_approving_the_deed_tolerated:
  fixes deed :: "'a"
    and civilCompetence intervenes approves reprobated conforms :: "'a \<Rightarrow> bool"
  assumes "\<not> civilCompetence deed"
    "\<forall> a. intervenes a \<longrightarrow> civilCompetence a"
    "reprobated deed"
    "\<forall> a. reprobated a \<longrightarrow> \<not> approves a"
    "\<forall> a. \<not> civilCompetence a \<longrightarrow> \<not> intervenes a \<longrightarrow> conforms a"
  shows "(\<not> intervenes deed \<and> conforms deed \<and> \<not> approves deed) \<and> \<not> (\<forall> a. \<not> intervenes a \<longrightarrow> approves a)"
  using assms by blast

lemma the_wisdom_speaking_in_proverbs_supplies_the_source_of_just_decrees_by_legislators:
  fixes statute :: "'n"
    and wisdom law :: "'k"
    and just :: "'n \<Rightarrow> bool"
    and authorizedBy :: "'n \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "just statute"
    "\<forall> n. just n \<longrightarrow> authorizedBy n wisdom"
    "wisdom = law"
  shows "authorizedBy statute law"
  using assms by metis

end
