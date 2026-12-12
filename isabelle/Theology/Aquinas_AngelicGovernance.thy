theory Aquinas_AngelicGovernance
  imports Aquinas_WorldGovernance
begin

lemma illumination_adapts_a_universal_truth_to_a_lesser_recipient:
  fixes higher lower :: "'e"
    and teaching :: "'f"
    and distinguishes :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and adaptedTo receives :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and canUnderstand :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "distinguishes higher teaching"
      "(\<forall> f. distinguishes higher f \<longrightarrow> adaptedTo f lower)"
      "receives teaching lower"
      "(\<forall> f x. adaptedTo f x \<longrightarrow> receives f x \<longrightarrow> canUnderstand x f)"
  shows "canUnderstand lower teaching"
  using assms by blast

lemma presenting_a_good_does_not_give_an_angel_interior_mastery_of_will:
  fixes angel god :: "'e"
    and presentsGood movesWithin givesWill :: "'e \<Rightarrow> bool"
  assumes "presentsGood angel"
      "(\<forall> x. movesWithin x \<longrightarrow> givesWill x)"
      "(\<forall> x. givesWill x \<longrightarrow> x = god)"
      "angel \<noteq> god"
  shows "presentsGood angel \<and> \<not> movesWithin angel"
  using assms by blast

lemma angelic_illumination_obeys_the_order_of_intellectual_rank:
  fixes higher lower :: "'e"
    and superior illuminates :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "superior higher lower"
      "(\<forall> x y. superior x y \<longrightarrow> \<not> superior y x)"
      "(\<forall> x y. illuminates x y \<longrightarrow> superior x y)"
  shows "\<not> illuminates lower higher"
  using assms by blast

lemma shared_truth_and_unequal_intellectual_perfection_are_compatible:
  fixes master pupil :: "'e"
    and truth :: "'f"
    and receivesFromGod communicates :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and learns :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and clearer :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "receivesFromGod master truth"
      "(\<forall> x f. receivesFromGod x f \<longrightarrow> communicates x f)"
      "(\<forall> f. communicates master f \<longrightarrow> learns pupil f)"
      "clearer master pupil"
  shows "learns pupil truth \<and> clearer master pupil"
  using assms by blast

lemma willing_to_manifest_an_inner_word_constitutes_angelic_speech:
  fixes speaker hearer :: "'e"
    and word :: "'f"
    and addresses manifests speaks :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "addresses speaker hearer word"
      "(\<forall> x y w. addresses x y w \<longrightarrow> manifests x y w)"
      "(\<forall> x y w. manifests x y w \<longrightarrow> speaks x y w)"
  shows "speaks speaker hearer word"
  using assms by blast

lemma a_lower_angel_can_disclose_its_will_to_a_superior:
  fixes lower higher :: "'e"
    and intention :: "'f"
    and freelyDiscloses speaks illuminates :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
    and below :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "below lower higher"
      "freelyDiscloses lower higher intention"
      "(\<forall> x y f. freelyDiscloses x y f \<longrightarrow> speaks x y f)"
      "(\<forall> x y f. below x y \<longrightarrow> \<not> illuminates x y f)"
  shows "speaks lower higher intention \<and> \<not> illuminates lower higher intention"
  using assms by blast

lemma address_to_god_can_seek_instruction_without_informing_him:
  fixes angel god :: "'e"
    and task :: "'f"
    and consults informs addresses :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
    and alreadyKnows :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "consults angel god task"
      "(\<forall> x y f. consults x y f \<longrightarrow> addresses x y f)"
      "alreadyKnows god task"
      "(\<forall> x y f. informs x y f \<longrightarrow> \<not> alreadyKnows y f)"
  shows "addresses angel god task \<and> \<not> informs angel god task"
  using assms by blast

lemma intellectual_speech_has_no_spatial_medium_to_be_blocked:
  fixes speech :: "'e"
    and requiresMedium limitedByDistance purelyIntellectual :: "'e \<Rightarrow> bool"
  assumes "purelyIntellectual speech"
      "(\<forall> x. purelyIntellectual x \<longrightarrow> \<not> requiresMedium x)"
      "(\<forall> x. limitedByDistance x \<longrightarrow> requiresMedium x)"
  shows "\<not> limitedByDistance speech"
  using assms by blast

lemma voluntary_address_can_be_selective_among_angelic_hearers:
  fixes intended bystander :: "'e"
    and addressed hears :: "'e \<Rightarrow> bool"
  assumes "addressed intended"
      "\<not> addressed bystander"
      "(\<forall> x. hears x \<longleftrightarrow> addressed x)"
  shows "hears intended \<and> \<not> hears bystander"
  using assms by blast

lemma one_prince_can_govern_by_more_than_one_mode:
  fixes humans angels :: "'e"
    and prince mode :: "'e \<Rightarrow> 'f"
    and god :: "'f"
  assumes "prince humans = god"
      "prince angels = god"
      "mode humans \<noteq> mode angels"
  shows "prince humans = prince angels \<and> humans \<noteq> angels"
  using assms by metis

lemma the_orders_of_a_hierarchy_are_distinguished_by_office:
  fixes director executor :: "'e"
    and office :: "'e \<Rightarrow> 'f"
    and orderOf :: "'e \<Rightarrow> 'e"
    and officeKind :: "'e \<Rightarrow> 'f"
  assumes "office director \<noteq> office executor"
      "(\<forall> x. office x = officeKind (orderOf x))"
  shows "orderOf director \<noteq> orderOf executor"
  using assms by metis

lemma an_order_can_contain_distinct_angels_with_individual_offices:
  fixes first second :: "'e"
    and generalOrder individualOffice :: "'e \<Rightarrow> 'f"
    and common :: "'f"
  assumes "generalOrder first = common"
      "generalOrder second = common"
      "individualOffice first \<noteq> individualOffice second"
  shows "generalOrder first = generalOrder second \<and> first \<noteq> second"
  using assms by metis

lemma natural_capacity_and_grace_enter_angelic_order_differently:
  fixes angel :: "'e"
    and disposedByNature receivesGrace obtainsVision :: "'e \<Rightarrow> bool"
  assumes "disposedByNature angel"
      "receivesGrace angel"
      "(\<forall> x. disposedByNature x \<longrightarrow> receivesGrace x \<longrightarrow> obtainsVision x)"
  shows "obtainsVision angel \<and> receivesGrace angel"
  using assms by blast

lemma a_shared_perfection_need_not_supply_each_orders_proper_name:
  fixes higher lower :: "'e"
    and illumination :: "'f"
    and possesses characteristicallyNamedFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and possessedByExcess :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "possesses higher illumination \<and> possesses lower illumination"
      "possessedByExcess higher illumination"
      "(\<forall> x p. possessedByExcess x p \<longrightarrow> \<not> characteristicallyNamedFor x p)"
  shows "possesses higher illumination \<and> \<not> characteristicallyNamedFor higher illumination"
  using assms by blast

lemma the_two_authorities_order_middle_ranks_differently:
  fixes dominions virtues powers principalities :: "'e"
    and dionysian gregorian :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "dionysian dominions virtues \<and> dionysian virtues powers"
      "gregorian dominions principalities \<and> gregorian principalities powers"
      "(\<forall> x y z. dionysian x y \<longrightarrow> dionysian y z \<longrightarrow> dionysian x z)"
      "(\<forall> x y z. gregorian x y \<longrightarrow> gregorian y z \<longrightarrow> gregorian x z)"
  shows "dionysian dominions powers \<and> gregorian dominions powers"
  using assms by blast

lemma attainment_of_the_end_completes_some_offices_without_removing_rank:
  fixes angel :: "'e"
    and goalAttained leadsToUnattainedEnd gloryRank persists :: "'e \<Rightarrow> bool"
  assumes "goalAttained angel"
      "(\<forall> x. goalAttained x \<longrightarrow> \<not> leadsToUnattainedEnd x)"
      "gloryRank angel"
      "(\<forall> x. gloryRank x \<longrightarrow> persists x)"
  shows "persists angel \<and> \<not> leadsToUnattainedEnd angel"
  using assms by blast

lemma a_human_being_can_share_an_angelic_rank_by_grace:
  fixes saint angel :: "'e"
    and glory :: "'e \<Rightarrow> 'f"
    and orderAtGlory :: "'f \<Rightarrow> 'e"
  assumes "glory saint = glory angel"
  shows "orderAtGlory (glory saint) = orderAtGlory (glory angel)"
  using assms by metis

lemma natural_angelic_rank_survives_loss_of_grace:
  fixes fallen :: "'e"
    and angelicNature naturalRank perfectedInGlory attainedFinalEnd :: "'e \<Rightarrow> bool"
  assumes "angelicNature fallen"
      "(\<forall> x. angelicNature x \<longrightarrow> naturalRank x)"
      "\<not> attainedFinalEnd fallen"
      "(\<forall> x. perfectedInGlory x \<longrightarrow> attainedFinalEnd x)"
  shows "naturalRank fallen \<and> \<not> perfectedInGlory fallen"
  using assms by blast

lemma natural_ranking_orders_the_acts_of_fallen_spirits:
  fixes higher lower :: "'e"
    and naturallyPrecedes actionUnder governs :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "naturallyPrecedes higher lower"
      "(\<forall> x y. naturallyPrecedes x y \<longrightarrow> actionUnder y x)"
      "(\<forall> x y. actionUnder y x \<longrightarrow> governs x y)"
  shows "governs higher lower"
  using assms by blast

lemma demons_can_communicate_without_illuminating_one_another:
  fixes fallen :: "'e"
    and manifestsConcept speaks intendsDivineOrder illuminates :: "'e \<Rightarrow> bool"
  assumes "manifestsConcept fallen"
      "(\<forall> x. manifestsConcept x \<longrightarrow> speaks x)"
      "\<not> intendsDivineOrder fallen"
      "(\<forall> x. illuminates x \<longrightarrow> intendsDivineOrder x)"
  shows "speaks fallen \<and> \<not> illuminates fallen"
  using assms by blast

lemma angelic_governance_follows_participation_in_the_divine_end:
  fixes holy fallen :: "'e"
    and enjoysGod :: "'e \<Rightarrow> bool"
    and exceedsInPerfection governs :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "enjoysGod holy"
      "\<not> enjoysGod fallen"
      "(\<forall> x y. enjoysGod x \<longrightarrow> \<not> enjoysGod y \<longrightarrow> exceedsInPerfection x y)"
      "(\<forall> x y. exceedsInPerfection x y \<longrightarrow> governs x y)"
  shows "governs holy fallen"
  using assms by blast

end
