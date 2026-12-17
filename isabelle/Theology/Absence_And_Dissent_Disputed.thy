theory Absence_And_Dissent_Disputed
  imports Knowledge_Disputed Faith_Unbelief
begin

lemma if_lack_of_a_gracious_gift_were_the_whole_case_no_contrary_to_nature_would_follow:
  fixes contraryToNature sinful :: "'a \<Rightarrow> bool"
    and privation :: "'a"
  assumes "\<not> contraryToNature privation"
    "\<forall> a. sinful a \<longrightarrow> contraryToNature a"
  shows "\<not> sinful privation"
  using assms by blast

lemma when_hearing_is_unavailable_a_voluntariness_requirement_blocks_imputing_failure_to_assent:
  fixes hasHeard couldAssent culpablyFails :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> hasHeard person"
    "\<forall> p. couldAssent p \<longrightarrow> hasHeard p"
    "\<forall> p. culpablyFails p \<longrightarrow> couldAssent p"
  shows "\<not> culpablyFails person"
  using assms by blast

lemma a_universal_reduction_to_capital_vices_would_exclude_a_case_belonging_to_none:
  fixes sinful :: "'a \<Rightarrow> bool"
    and arisesFrom :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and unbelief :: "'a"
  assumes "\<forall> a. sinful a \<longrightarrow> (\<exists> v. arisesFrom a v)"
    "\<not> (\<exists> v. arisesFrom unbelief v)"
  shows "\<not> sinful unbelief"
  using assms by blast

lemma opposition_to_a_virtue_supplies_a_ground_for_the_classification_of_deliberate_resistance:
  fixes virtue :: "'v \<Rightarrow> bool"
    and opposes :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and vicious :: "'a \<Rightarrow> bool"
    and faith :: "'v"
    and resistance :: "'a"
  assumes "virtue faith"
    "opposes resistance faith"
    "\<forall> a v. virtue v \<longrightarrow> opposes a v \<longrightarrow> vicious a"
  shows "vicious resistance"
  using assms by blast

lemma capacity_to_receive_a_word_and_already_possessing_the_gift_are_distinct:
  fixes activelyResists opposesNaturalOpenness personallyHasGift :: "'a \<Rightarrow> bool"
    and resistant :: "'a"
  assumes "activelyResists resistant"
    "\<forall> a. activelyResists a \<longrightarrow> opposesNaturalOpenness a"
    "\<not> personallyHasGift resistant"
  shows "opposesNaturalOpenness resistant \<and> \<not> personallyHasGift resistant"
  using assms by blast

lemma the_hearing_objection_establishes_the_case_of_bare_absence_before_proposal:
  fixes heard lacksFaith resists :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> heard person"
    "lacksFaith person"
    "\<forall> p. resists p \<longrightarrow> heard p"
  shows "lacksFaith person \<and> \<not> resists person"
  using assms by (rule absence_before_preaching_does_not_imply_refusal)

lemma a_fault_can_arise_from_pride_without_being_identical_to_its_cause:
  fixes arisesFrom :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and capital :: "'f \<Rightarrow> bool"
    and pride presumption :: "'f"
  assumes "arisesFrom presumption pride"
    "capital pride"
    "presumption \<noteq> pride"
  shows "\<exists> f. capital f \<and> arisesFrom presumption f \<and> presumption \<noteq> f"
  using assms by blast

lemma locating_every_sin_in_the_will_yields_a_volitional_attribution_of_culpable_dissent:
  fixes sinful attributableToWill :: "'a \<Rightarrow> bool"
    and dissent :: "'a"
  assumes "sinful dissent"
    "\<forall> a. sinful a \<longrightarrow> attributableToWill a"
  shows "attributableToWill dissent"
  using assms by blast

lemma the_contempt_that_motivates_a_refusal_is_an_act_of_will:
  fixes contempt volitional :: "'a \<Rightarrow> bool"
    and motivates :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and motive dissent :: "'a"
  assumes "contempt motive"
    "\<forall> a. contempt a \<longrightarrow> volitional a"
    "motivates motive dissent"
  shows "\<exists> a. volitional a \<and> motivates a dissent"
  using assms by blast

lemma a_mistake_about_a_speakers_identity_can_coexist_with_the_intention_to_follow_truth:
  fixes mistakenIdentity intendsGood culpableForThatMistake :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "mistakenIdentity hearer"
    "intendsGood hearer"
    "\<forall> p. intendsGood p \<longrightarrow> \<not> culpableForThatMistake p"
  shows "\<exists> p. mistakenIdentity p \<and> \<not> culpableForThatMistake p"
  using assms by blast

lemma contraries_in_one_subject_place_intellectual_dissent_in_the_power_of_faith:
  fixes contrary :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and subjectOf :: "'a \<Rightarrow> 'p"
    and faith dissent :: "'a"
    and intellect :: "'p"
  assumes "contrary dissent faith"
    "subjectOf faith = intellect"
    "\<forall> a b. contrary a b \<longrightarrow> subjectOf a = subjectOf b"
  shows "subjectOf dissent = intellect"
  using assms by metis

lemma the_attribution_of_a_fault_to_the_moving_will_leaves_its_proximate_subject_open:
  fixes elicitsDissent movesDissent :: "'p \<Rightarrow> bool"
    and intellect will :: "'p"
  assumes "elicitsDissent intellect"
    "movesDissent will"
    "\<not> elicitsDissent will"
  shows "intellect \<noteq> will \<and> movesDissent will"
  using assms by (rule dissent_has_distinguishable_proximate_and_moving_principles)

lemma volitional_contempt_can_cause_an_intellectual_dissent_in_a_different_power:
  fixes causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and faculty :: "'a \<Rightarrow> 'p"
    and contempt dissent :: "'a"
    and will intellect :: "'p"
  assumes "causes contempt dissent"
    "faculty contempt = will"
    "faculty dissent = intellect"
    "will \<noteq> intellect"
  shows "\<exists> a b. causes a b \<and> faculty a \<noteq> faculty b"
  using assms by metis

lemma a_false_identification_is_distinct_from_adhering_to_a_further_false_teaching:
  fixes falseIdentification assentsToFalseTeaching :: "'a \<Rightarrow> bool"
    and encounter :: "'a"
  assumes "falseIdentification encounter"
    "\<not> assentsToFalseTeaching encounter"
  shows "\<not> (\<forall> a. falseIdentification a \<longrightarrow> assentsToFalseTeaching a)"
  using assms by blast

lemma augustines_suspension_of_judgment_challenges_a_ranking_based_on_a_religious_description_alone:
  fixes professesCatholicFaith seriousConductFault :: "'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "professesCatholicFaith first \<and> seriousConductFault first"
    "\<not> professesCatholicFaith second \<and> \<not> seriousConductFault second"
  shows "\<exists> p q. professesCatholicFaith p \<and> seriousConductFault p \<and> \<not> professesCatholicFaith q \<and> \<not> seriousConductFault q"
  using assms by blast

lemma a_factor_mitigating_pauls_conduct_cannot_also_aggravate_it_under_a_uniform_comparison:
  fixes mitigates aggravatesInSameRespect :: "'a \<Rightarrow> bool"
    and ignorance :: "'a"
  assumes "mitigates ignorance"
    "\<forall> a. mitigates a \<longrightarrow> \<not> aggravatesInSameRespect a"
  shows "\<not> aggravatesInSameRespect ignorance"
  using assms by blast

lemma different_accountability_for_the_same_wrong_can_follow_from_difference_in_knowledge:
  fixes incursGreaterAccountability moreGraveInThisCase :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and informed other :: "'p"
  assumes "incursGreaterAccountability informed other"
    "\<forall> p q. incursGreaterAccountability p q \<longrightarrow> moreGraveInThisCase p q"
  shows "moreGraveInThisCase informed other"
  using assms by blast

lemma augustines_reading_of_the_general_name_of_sin_assigns_a_special_gravity_to_deliberate_refusal:
  fixes obstructsRemission especiallyGrave :: "'f \<Rightarrow> bool"
    and refusal :: "'f"
  assumes "obstructsRemission refusal"
    "\<forall> f. obstructsRemission f \<longrightarrow> especiallyGrave f"
  shows "especiallyGrave refusal"
  using assms by blast

lemma the_rank_of_kinds_does_not_by_itself_rank_individual_acts_under_all_circumstances:
  fixes kind :: "'a \<Rightarrow> 'k"
    and higherKind :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and graverActual :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "higherKind (kind first) (kind second)"
    "\<not> graverActual first second"
  shows "\<not> (\<forall> a b. higherKind (kind a) (kind b) \<longrightarrow> graverActual a b)"
  using assms by blast

lemma ignorance_and_resistance_can_contribute_oppositely_to_an_assessment_in_different_respects:
  fixes mitigatesByIgnorance aggravatesByResistance :: "'f \<Rightarrow> bool"
    and ignorance resistance :: "'f"
  assumes "mitigatesByIgnorance ignorance"
    "aggravatesByResistance resistance"
    "ignorance \<noteq> resistance"
  shows "\<exists> x y. x \<noteq> y \<and> mitigatesByIgnorance x \<and> aggravatesByResistance y"
  using assms by blast

lemma a_comparison_within_one_kind_can_depend_on_knowledge_and_prior_commitment:
  fixes kind :: "'a \<Rightarrow> 'k"
    and greaterLiability :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "kind first = kind second"
    "greaterLiability first second"
    "\<forall> a b. greaterLiability a b \<longrightarrow> \<not> greaterLiability b a"
  shows "kind first = kind second \<and> \<not> greaterLiability second first"
  using assms by blast

lemma a_universal_reading_of_the_gloss_on_romans_would_classify_every_deed_of_a_person_without_faith_as_sin:
  fixes partOfLife sinful :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "partOfLife deed"
    "\<forall> a. partOfLife a \<longrightarrow> sinful a"
  shows "sinful deed"
  using assms by blast

lemma requiring_faith_for_every_right_intention_would_exclude_every_naturally_good_action_without_it:
  fixes goodAct rightIntention directedByFaith :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "\<not> directedByFaith deed"
    "\<forall> a. goodAct a \<longrightarrow> rightIntention a"
    "\<forall> a. rightIntention a \<longrightarrow> directedByFaith a"
  shows "\<not> goodAct deed"
  using assms by blast

lemma universal_dependence_of_every_good_work_on_an_act_of_faith_would_make_absence_of_faith_universally_disabling:
  fixes faith :: "'p \<Rightarrow> bool"
    and performsGood :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> faith person"
    "\<forall> p a. performsGood p a \<longrightarrow> faith p"
  shows "\<forall> a. \<not> performsGood person a"
  using assms by blast

lemma the_alms_of_cornelius_are_presented_as_a_witness_against_the_universal_claim:
  fixes lacksFaith :: "'p \<Rightarrow> bool"
    and does :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and accepted sinful :: "'a \<Rightarrow> bool"
    and cornelius :: "'p"
    and alms :: "'a"
  assumes "lacksFaith cornelius"
    "does cornelius alms"
    "accepted alms"
    "\<forall> a. accepted a \<longrightarrow> \<not> sinful a"
  shows "\<not> (\<forall> p a. lacksFaith p \<longrightarrow> does p a \<longrightarrow> sinful a)"
  using assms by blast

lemma a_life_containing_a_fault_need_not_consist_wholly_of_faults:
  "\<exists>sinful :: bool \<Rightarrow> bool. (\<exists>a. sinful a) \<and> (\<exists>b. \<not> sinful b)"
  apply (rule exI[where x=id], rule conjI)
   apply (rule exI[where x=True], simp)
  apply (rule exI[where x=False], simp)
  done

lemma natural_reason_can_direct_an_intention_toward_a_proportionate_good:
  fixes directedTo :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and naturallyGood ultimateSupernatural :: "'e \<Rightarrow> bool"
    and deed :: "'a"
    and endPursued :: "'e"
  assumes "directedTo deed endPursued"
    "naturallyGood endPursued"
    "\<not> ultimateSupernatural endPursued"
  shows "\<exists> e. directedTo deed e \<and> naturallyGood e \<and> \<not> ultimateSupernatural e"
  using assms by blast

lemma a_person_can_have_implicit_faith_before_receiving_explicit_instruction_from_peter:
  fixes implicitFaith heardFullGospel :: "'p \<Rightarrow> bool"
    and cornelius :: "'p"
  assumes "implicitFaith cornelius"
    "\<not> heardFullGospel cornelius"
  shows "\<not> (\<forall> p. implicitFaith p \<longrightarrow> heardFullGospel p)"
  using assms by blast

end
