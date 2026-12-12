theory Aquinas_SupplementMarriage
  imports Aquinas_SupplementOffices
begin

lemma a_rational_natural_inclination_need_not_be_a_natural_necessity:
  fixes marriage :: "'e"
    and supportsEducation naturallyRecommended forced :: "'e \<Rightarrow> bool"
  assumes "supportsEducation marriage"
      "(\<forall> x. supportsEducation x \<longrightarrow> naturallyRecommended x)"
      "\<not> forced marriage"
  shows "naturallyRecommended marriage \<and> \<not> forced marriage"
  using assms by blast

lemma a_communitys_requirement_does_not_distribute_to_every_member:
  fixes married contemplative :: "'e"
    and suppliesDomesticGood :: "'e \<Rightarrow> bool"
  assumes "suppliesDomesticGood married"
      "\<not> suppliesDomesticGood contemplative"
  shows "((\<exists> x. suppliesDomesticGood x)) \<and> \<not> ((\<forall> x. suppliesDomesticGood x))"
  using assms by blast

lemma goodness_of_created_nature_excludes_universal_wrongness_of_its_due_operation:
  fixes naturalAct :: "'e"
    and dueExercise universallyWrong :: "'e \<Rightarrow> bool"
    and lawfulInstance :: "'e \<Rightarrow> bool"
  assumes "dueExercise naturalAct"
      "(\<forall> a. dueExercise a \<longrightarrow> lawfulInstance a)"
      "(\<forall> a. universallyWrong a \<longrightarrow> \<not> lawfulInstance a)"
  shows "\<not> universallyWrong naturalAct"
  using assms by blast

lemma a_virtuously_ordered_conjugal_act_can_be_meritorious:
  fixes act :: "'e"
    and directedByJustice proceedsInCharity meritorious :: "'e \<Rightarrow> bool"
  assumes "directedByJustice act"
      "proceedsInCharity act"
      "(\<forall> a. directedByJustice a \<longrightarrow> proceedsInCharity a \<longrightarrow> meritorious a)"
  shows "meritorious act"
  using assms by blast

lemma a_visible_remedial_sign_meets_the_sacramental_criterion:
  fixes marriage :: "'e"
    and visibleSign conveysHolyRemedy sacrament :: "'e \<Rightarrow> bool"
  assumes "visibleSign marriage"
      "conveysHolyRemedy marriage"
      "(\<forall> r. visibleSign r \<longrightarrow> conveysHolyRemedy r \<longrightarrow> sacrament r)"
  shows "sacrament marriage"
  using assms by blast

lemma distinct_institutions_can_answer_to_different_ends_of_marriage:
  fixes original newLaw :: "'e"
    and procreation christChurch :: "'f"
    and intendedEnd :: "'e \<Rightarrow> 'f"
  assumes "intendedEnd original = procreation"
      "intendedEnd newLaw = christChurch"
      "procreation \<noteq> christChurch"
  shows "original \<noteq> newLaw"
  using assms by metis

lemma the_gift_of_an_office_can_include_grace_for_its_worthy_exercise:
  fixes spouse :: "'e"
    and receivesMaritalTask gracedForTask :: "'e \<Rightarrow> bool"
    and suppliedForWorthyUse :: "'e \<Rightarrow> bool"
  assumes "receivesMaritalTask spouse"
      "(\<forall> x. receivesMaritalTask x \<longrightarrow> suppliedForWorthyUse x)"
      "(\<forall> x. suppliedForWorthyUse x \<longrightarrow> gracedForTask x)"
  shows "gracedForTask spouse"
  using assms by blast

lemma a_bonds_first_perfection_can_precede_its_exercise:
  fixes union :: "'e"
    and constituted exercised firstPerfection secondPerfection :: "'e \<Rightarrow> bool"
  assumes "constituted union"
      "\<not> exercised union"
      "(\<forall> x. constituted x \<longrightarrow> firstPerfection x)"
      "(\<forall> x. secondPerfection x \<longrightarrow> exercised x)"
  shows "firstPerfection union \<and> \<not> secondPerfection union"
  using assms by blast

lemma words_of_future_consent_create_a_promise_under_the_historical_account:
  fixes statementOfAssent :: "'e"
    and futureWords promise presentBond :: "'e \<Rightarrow> bool"
  assumes "futureWords statementOfAssent"
      "(\<forall> x. futureWords x \<longrightarrow> promise x)"
      "(\<forall> x. futureWords x \<longrightarrow> \<not> presentBond x)"
  shows "promise statementOfAssent \<and> \<not> presentBond statementOfAssent"
  using assms by blast

lemma capacity_for_a_revocable_undertaking_can_precede_a_permanent_one:
  fixes stage :: "'e"
    and canUnderstandPromise firmForPerpetuity mayPromise mayBindPermanently :: "'e \<Rightarrow> bool"
  assumes "canUnderstandPromise stage"
      "\<not> firmForPerpetuity stage"
      "(\<forall> x. canUnderstandPromise x \<longrightarrow> mayPromise x)"
      "(\<forall> x. mayBindPermanently x \<longrightarrow> firmForPerpetuity x)"
  shows "mayPromise stage \<and> \<not> mayBindPermanently stage"
  using assms by blast

lemma a_later_present_bond_can_terminate_a_prior_betrothal_by_the_stated_rule:
  fixes caseMatter :: "'e"
    and newPresentBond automaticTermination needsJudicialTermination :: "'e \<Rightarrow> bool"
  assumes "newPresentBond caseMatter"
      "(\<forall> c. newPresentBond c \<longrightarrow> automaticTermination c)"
      "(\<forall> c. automaticTermination c \<longrightarrow> \<not> needsJudicialTermination c)"
  shows "\<not> needsJudicialTermination caseMatter"
  using assms by blast

lemma a_shared_end_constitutes_a_relation_of_partnership:
  fixes first second :: "'e"
    and household :: "'f"
    and orderedTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and partnersIn :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "orderedTo first household"
      "orderedTo second household"
      "(\<forall> x y g. orderedTo x g \<longrightarrow> orderedTo y g \<longrightarrow> partnersIn x y g)"
  shows "partnersIn first second household"
  using assms by blast

lemma different_names_can_mark_essence_cause_and_effect:
  fixes union wedding parenthood :: "'e"
    and conjunction consent offspring :: "'f"
    and namesBy :: "'e \<Rightarrow> 'f"
  assumes "namesBy union = conjunction"
      "namesBy wedding = consent"
      "namesBy parenthood = offspring"
      "conjunction \<noteq> offspring"
  shows "namesBy union \<noteq> namesBy parenthood \<and> namesBy wedding = consent"
  using assms by metis

lemma definitions_can_describe_a_bond_and_the_common_life_following_it:
  fixes bond :: "'e"
    and household :: "'f"
    and indissoluble :: "'e \<Rightarrow> bool"
    and ordersTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sharedLife :: "'f \<Rightarrow> bool"
  assumes "indissoluble bond"
      "ordersTo bond household"
      "(\<forall> b h. ordersTo b h \<longrightarrow> sharedLife h)"
  shows "indissoluble bond \<and> sharedLife household"
  using assms by blast

lemma the_contractual_sign_requires_mutual_consent:
  fixes union :: "'e"
    and sacramentalUnion contractualUnion mutuallyConsented :: "'e \<Rightarrow> bool"
  assumes "sacramentalUnion union"
      "(\<forall> x. sacramentalUnion x \<longrightarrow> contractualUnion x)"
      "(\<forall> x. contractualUnion x \<longrightarrow> mutuallyConsented x)"
  shows "mutuallyConsented union"
  using assms by blast

lemma mutual_obligation_requires_mutual_expression:
  fixes first second :: "'e"
    and undertakes manifests :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "undertakes first second \<and> undertakes second first"
      "(\<forall> x y. undertakes x y \<longrightarrow> manifests x y)"
  shows "manifests first second \<and> manifests second first"
  using assms by blast

lemma the_sacramental_sign_cannot_of_itself_effect_a_present_bond_when_its_sense_is_future:
  fixes promise :: "'e"
    and signifiesFuture signifiesPresent effectsPresent :: "'e \<Rightarrow> bool"
  assumes "signifiesFuture promise"
      "(\<forall> p. signifiesFuture p \<longrightarrow> \<not> signifiesPresent p)"
      "(\<forall> p. effectsPresent p \<longrightarrow> signifiesPresent p)"
  shows "\<not> effectsPresent promise"
  using assms by blast

lemma externally_uttered_words_without_assent_do_not_constitute_the_bond:
  fixes utterance :: "'e"
    and spoken inwardAssent constitutesMarriage :: "'e \<Rightarrow> bool"
  assumes "spoken utterance"
      "\<not> inwardAssent utterance"
      "(\<forall> u. constitutesMarriage u \<longrightarrow> inwardAssent u)"
  shows "spoken utterance \<and> \<not> constitutesMarriage utterance"
  using assms by blast

lemma omission_of_a_historical_solemnity_does_not_alone_erase_present_consent:
  fixes caseMatter :: "'e"
    and eligiblePartners presentMutualAssent publicSolemnity validUnderRule :: "'e \<Rightarrow> bool"
  assumes "eligiblePartners caseMatter"
      "presentMutualAssent caseMatter"
      "\<not> publicSolemnity caseMatter"
      "(\<forall> c. eligiblePartners c \<longrightarrow> presentMutualAssent c \<longrightarrow> validUnderRule c)"
  shows "validUnderRule caseMatter \<and> \<not> publicSolemnity caseMatter"
  using assms by blast

lemma an_oath_confirming_a_future_promise_does_not_change_its_tense:
  fixes promise sworn :: "'e"
    and meaning :: "'e \<Rightarrow> 'f"
    and future present :: "'f"
  assumes "meaning promise = future"
      "meaning sworn = meaning promise"
      "future \<noteq> present"
  shows "meaning sworn \<noteq> present"
  using assms by metis

lemma an_external_presumption_can_differ_from_the_inward_forum:
  fixes caseMatter :: "'e"
    and signsSupportBond inwardAssent presumedBond realBond :: "'e \<Rightarrow> bool"
  assumes "signsSupportBond caseMatter"
      "\<not> inwardAssent caseMatter"
      "(\<forall> c. signsSupportBond c \<longrightarrow> presumedBond c)"
      "(\<forall> c. realBond c \<longrightarrow> inwardAssent c)"
  shows "presumedBond caseMatter \<and> \<not> realBond caseMatter"
  using assms by blast

end
