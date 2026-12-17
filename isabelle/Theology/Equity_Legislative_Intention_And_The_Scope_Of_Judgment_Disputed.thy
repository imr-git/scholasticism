theory Equity_Legislative_Intention_And_The_Scope_Of_Judgment_Disputed
  imports Kinds_And_Instances_In_The_Comparison_Of_Prodigality_Disputed Equity_And_The_Letter Moral_Force_Of_Law
begin

lemma the_charge_that_equity_displaces_a_virtue_presupposes_that_departure_from_the_letter_is_departure_from_justice:
  fixes departsLetter defeatsJustice virtuous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "departsLetter act"
    "\<forall> a. departsLetter a \<longrightarrow> defeatsJustice a"
    "\<forall> a. virtuous a \<longrightarrow> \<not> defeatsJustice a"
  shows "\<not> virtuous act"
  using assms by blast

lemma augustines_distinction_between_applying_an_established_law_and_revising_it_survives_in_the_objection:
  fixes chargedWithApplication mayRevise :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and judge :: "'p"
    and law :: "'r"
  assumes "chargedWithApplication judge law"
    "\<not> mayRevise judge law"
  shows "\<not> (\<forall> p r. chargedWithApplication p r \<longrightarrow> mayRevise p r)"
  by (rule augustine_distinguishes_the_decision_to_institute_a_temporal_law_from_a_judges_commission_to_apply_it[where official=judge and settledLaw=law]) (use assms in auto)+

lemma the_objection_from_reserved_interpretation_requires_every_equitable_application_to_count_as_authoritative_interpretation:
  fixes equitable reservedInterpretation authorized :: "'a \<Rightarrow> bool"
    and decisionAct :: "'a"
  assumes "equitable decisionAct"
    "\<forall> a. equitable a \<longrightarrow> reservedInterpretation a"
    "\<forall> a. reservedInterpretation a \<longrightarrow> authorized a"
  shows "authorized decisionAct"
  using assms by blast

lemma aristotles_classification_in_ethics_five_treats_equity_as_a_virtue:
  fixes presentedAsVirtue countedAmongVirtues :: "'v \<Rightarrow> bool"
    and equity :: "'v"
  assumes "presentedAsVirtue equity"
    "\<forall> v. presentedAsVirtue v \<longrightarrow> countedAmongVirtues v"
  shows "countedAmongVirtues equity"
  using assms by blast

lemma a_literal_application_harming_the_common_end_can_fall_under_the_earlier_urgent_exception:
  fixes literalHarms urgent cannotConsult exemptLiteral :: "'a \<Rightarrow> bool"
    and caseAct :: "'a"
  assumes "literalHarms caseAct"
    "urgent caseAct"
    "\<forall> a. urgent a \<longrightarrow> cannotConsult a"
    "\<forall> a. literalHarms a \<longrightarrow> cannotConsult a \<longrightarrow> exemptLiteral a"
  shows "exemptLiteral caseAct"
  by (rule urgent_exception_follows_the_purpose_of_the_common_rule[where literalHarms=literalHarms and urgent=urgent and cannotConsult=cannotConsult]) (use assms in auto)+

lemma a_counterexample_to_an_unrestricted_literal_ruling_is_consistent_with_the_general_justification_of_the_statute:
  fixes conformsToCommonEnd literalCompliance :: "'c \<Rightarrow> bool"
    and lawWellEnacted :: "bool"
    and exceptional :: "'c"
  assumes "lawWellEnacted"
    "literalCompliance exceptional"
    "\<not> conformsToCommonEnd exceptional"
  shows "lawWellEnacted \<and> \<not> (\<forall> c. literalCompliance c \<longrightarrow> conformsToCommonEnd c)"
  using assms by blast

lemma manifest_application_and_authoritative_interpretation_in_doubt_have_different_conditions:
  fixes manifest doubtful requiresInterpretation :: "'c \<Rightarrow> bool"
    and caseAct :: "'c"
  assumes "manifest caseAct"
    "\<forall> c. manifest c \<longrightarrow> \<not> doubtful c"
    "\<forall> c. requiresInterpretation c \<longrightarrow> doubtful c"
  shows "\<not> requiresInterpretation caseAct"
  using assms by blast

lemma elimination_of_particular_and_legal_justice_depends_on_a_narrow_sense_of_legality:
  fixes justice particular literalLegal :: "'a \<Rightarrow> bool"
    and equity :: "'a"
  assumes "\<forall> a. justice a \<longrightarrow> particular a \<or> literalLegal a"
    "\<not> particular equity"
    "\<not> literalLegal equity"
  shows "\<not> justice equity"
  using assms by blast

lemma the_rank_objection_assumes_every_part_of_a_virtue_to_be_a_secondary_associate:
  fixes partOf rankedLower :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and equity justice :: "'v"
  assumes "\<forall> v w. partOf v w \<longrightarrow> rankedLower v w"
    "\<not> rankedLower equity justice"
  shows "\<not> partOf equity justice"
  using assms by blast

lemma a_shared_translation_in_philippians_implies_identity_of_virtues_only_under_a_one_to_one_semantics:
  fixes namedBy :: "'v \<Rightarrow> 'w \<Rightarrow> bool"
    and equity modesty :: "'v"
    and word :: "'w"
  assumes "namedBy equity word"
    "namedBy modesty word"
    "\<forall> v w n. namedBy v n \<longrightarrow> namedBy w n \<longrightarrow> v = w"
  shows "equity = modesty"
  using assms by blast

lemma aristotles_classification_as_a_kind_of_justice_allows_equity_to_direct_an_application_of_the_letter:
  fixes equitable servesDueRight isJustice directsLetter :: "'a \<Rightarrow> bool"
    and decisionAct :: "'a"
  assumes "equitable decisionAct"
    "\<forall> a. equitable a \<longrightarrow> servesDueRight a"
    "\<forall> a. servesDueRight a \<longrightarrow> isJustice a"
    "\<forall> a. equitable a \<longrightarrow> directsLetter a"
  shows "isJustice decisionAct \<and> directsLetter decisionAct"
  by (rule equity_can_be_justice_and_govern_a_particular_application_of_the_letter[where equity=equitable and servesDueRight=servesDueRight]) (use assms in auto)+

lemma obedience_to_the_laws_intended_end_yields_a_broader_class_than_obedience_to_its_words_alone:
  fixes followsWords followsEnd legalBroad :: "'c \<Rightarrow> bool"
    and caseAct :: "'c"
  assumes "\<forall> c. legalBroad c \<longleftrightarrow> followsWords c \<or> followsEnd c"
    "followsEnd caseAct"
    "\<not> followsWords caseAct"
  shows "legalBroad caseAct \<and> \<not> followsWords caseAct"
  using assms by blast

lemma being_better_than_one_kind_of_justice_does_not_make_equity_better_than_every_kind_of_justice:
  fixes justice :: "'v \<Rightarrow> bool"
    and better :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and equity :: "'v"
  assumes "justice equity"
    "\<forall> v. \<not> better v v"
  shows "\<not> (\<forall> v. justice v \<longrightarrow> better equity v)"
  using assms by blast

lemma moderation_of_legal_observance_and_moderation_of_outward_comportment_can_have_distinct_objects:
  fixes objectOf :: "'v \<Rightarrow> 'o"
    and equity modesty :: "'v"
    and legalWords outwardConduct :: "'o"
  assumes "objectOf equity = legalWords"
    "objectOf modesty = outwardConduct"
    "legalWords \<noteq> outwardConduct"
  shows "equity \<noteq> modesty"
  using assms by metis

end
