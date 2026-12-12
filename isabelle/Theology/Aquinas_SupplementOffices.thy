theory Aquinas_SupplementOffices
  imports Aquinas_SupplementOrder
begin

lemma the_medieval_exclusion_depends_on_its_premise_about_signification:
  fixes candidate :: "'e"
    and canSignifyRank receivesOrder :: "'e \<Rightarrow> bool"
  assumes "\<not> canSignifyRank candidate"
      "(\<forall> x. receivesOrder x \<longrightarrow> canSignifyRank x)"
  shows "\<not> receivesOrder candidate"
  using assms by blast

lemma capacity_for_an_infused_power_differs_from_exercising_it_now:
  fixes candidate :: "'e"
    and receivesInfusedPower canActNow hasPower :: "'e \<Rightarrow> bool"
  assumes "receivesInfusedPower candidate"
      "\<not> canActNow candidate"
      "(\<forall> x. receivesInfusedPower x \<longrightarrow> hasPower x)"
  shows "hasPower candidate \<and> \<not> canActNow candidate"
  using assms by blast

lemma lack_of_freedom_for_service_can_affect_exercise_without_destroying_capacity:
  fixes candidate :: "'e"
    and boundToOther freeToServe licitPromotion receivesOrder :: "'e \<Rightarrow> bool"
  assumes "boundToOther candidate"
      "(\<forall> x. boundToOther x \<longrightarrow> \<not> freeToServe x)"
      "(\<forall> x. licitPromotion x \<longrightarrow> freeToServe x)"
      "receivesOrder candidate"
  shows "receivesOrder candidate \<and> \<not> licitPromotion candidate"
  using assms by blast

lemma opposition_to_a_sign_of_peace_can_ground_a_disciplinary_restriction:
  fixes candidate :: "'e"
    and contraryToPeace eligibleByPrecept validlyOrdained :: "'e \<Rightarrow> bool"
  assumes "contraryToPeace candidate"
      "(\<forall> x. eligibleByPrecept x \<longrightarrow> \<not> contraryToPeace x)"
      "validlyOrdained candidate"
  shows "validlyOrdained candidate \<and> \<not> eligibleByPrecept candidate"
  using assms by blast

lemma a_dispensable_disciplinary_impediment_can_cease_on_dispensation:
  fixes candidate :: "'e"
    and historicalImpediment dispensed barredOnThatGround :: "'e \<Rightarrow> bool"
  assumes "historicalImpediment candidate"
      "dispensed candidate"
      "(\<forall> x. barredOnThatGround x \<longrightarrow> \<not> dispensed x)"
  shows "historicalImpediment candidate \<and> \<not> barredOnThatGround candidate"
  using assms by blast

lemma a_bodily_difference_without_the_named_impediments_is_not_a_bar_on_that_account:
  fixes candidate :: "'e"
    and dangerousInExercise deemedPublicBlemish barredUnderRule :: "'e \<Rightarrow> bool"
  assumes "\<not> dangerousInExercise candidate"
      "\<not> deemedPublicBlemish candidate"
      "(\<forall> x. barredUnderRule x \<longrightarrow> dangerousInExercise x \<or> deemedPublicBlemish x)"
  shows "\<not> barredUnderRule candidate"
  using assms by blast

lemma the_circular_crown_combines_two_symbolic_associations:
  fixes tonsure :: "'e"
    and resemblesCrown circular signifiesKingship signifiesPerfection :: "'e \<Rightarrow> bool"
  assumes "resemblesCrown tonsure \<and> circular tonsure"
      "(\<forall> x. resemblesCrown x \<longrightarrow> signifiesKingship x)"
      "(\<forall> x. circular x \<longrightarrow> signifiesPerfection x)"
  shows "signifiesKingship tonsure \<and> signifiesPerfection tonsure"
  using assms by blast

lemma appointment_to_common_worship_need_not_confer_a_distinct_order:
  fixes tonsure :: "'e"
    and designatesForPraises confersSpecificPower order :: "'e \<Rightarrow> bool"
  assumes "designatesForPraises tonsure"
      "\<not> confersSpecificPower tonsure"
      "(\<forall> r. order r \<longrightarrow> confersSpecificPower r)"
  shows "designatesForPraises tonsure \<and> \<not> order tonsure"
  using assms by blast

lemma possessing_a_patrimony_does_not_entail_excessive_preoccupation:
  fixes cleric :: "'e"
    and ownsProperty undulyAttached hinderedWorship :: "'e \<Rightarrow> bool"
  assumes "ownsProperty cleric"
      "\<not> undulyAttached cleric"
      "(\<forall> x. hinderedWorship x \<longrightarrow> undulyAttached x)"
  shows "ownsProperty cleric \<and> \<not> hinderedWorship cleric"
  using assms by blast

lemma shared_eucharistic_power_and_different_pastoral_authority_can_coexist:
  fixes bishop priest :: "'e"
    and consecratingPower governingPower :: "'e \<Rightarrow> 'f"
    and commonPower :: "'f"
  assumes "consecratingPower bishop = commonPower"
      "consecratingPower priest = commonPower"
      "governingPower bishop \<noteq> governingPower priest"
  shows "consecratingPower bishop = consecratingPower priest \<and> governingPower bishop \<noteq> governingPower priest"
  using assms by metis

lemma different_definitions_produce_different_classifications_of_episcopacy:
  fixes episcopacy :: "'e"
    and addsEucharisticPower addsHierarchicalOffice sacramentalOrder hierarchicalOrder :: "'e \<Rightarrow> bool"
  assumes "\<not> addsEucharisticPower episcopacy"
      "addsHierarchicalOffice episcopacy"
      "(\<forall> x. sacramentalOrder x \<longrightarrow> addsEucharisticPower x)"
      "(\<forall> x. addsHierarchicalOffice x \<longrightarrow> hierarchicalOrder x)"
  shows "\<not> sacramentalOrder episcopacy \<and> hierarchicalOrder episcopacy"
  using assms by blast

lemma particular_governments_under_a_common_end_require_coordination_in_the_proposed_model:
  fixes churches :: "'e"
    and endGood :: "'f"
    and shareEnd :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and multiple :: "'e \<Rightarrow> bool"
    and needsCommonRule :: "'e \<Rightarrow> bool"
  assumes "multiple churches"
      "shareEnd churches endGood"
      "(\<forall> x e. multiple x \<longrightarrow> shareEnd x e \<longrightarrow> needsCommonRule x)"
  shows "needsCommonRule churches"
  using assms by blast

lemma the_staff_can_signify_gathering_supporting_and_correcting:
  fixes crook shaft point :: "'e"
    and gathering support correction :: "'f"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and representsDuty :: "'f \<Rightarrow> bool"
  assumes "signifies crook gathering \<and> signifies shaft support \<and> signifies point correction"
      "(\<forall> x f. signifies x f \<longrightarrow> representsDuty f)"
  shows "representsDuty gathering \<and> representsDuty support \<and> representsDuty correction"
  using assms by blast

end
