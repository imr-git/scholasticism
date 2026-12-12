theory Aquinas_SupplementKinship
  imports Aquinas_SupplementConsent
begin

lemma a_common_ancestor_witnesses_a_symmetric_relation:
  fixes left right :: "'e"
    and ancestor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<exists> x. ancestor x left \<and> ancestor x right)"
  shows "(\<exists> x. ancestor x right \<and> ancestor x left)"
  using assms by blast

lemma the_civil_and_canonical_measures_differ_for_siblings:
  fixes distance :: "nat"
    and civil canonical :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  assumes "distance = 1"
      "(\<forall> i j. civil i j = i + j)"
      "(\<forall> i. canonical i i = i)"
  shows "civil distance distance = 2 \<and> canonical distance distance = 1"
  using assms by simp

lemma one_kinship_prohibition_can_have_a_distinct_legislative_ground:
  fixes direct remoter :: "'e"
    and intrinsicConflict statute barsUnion :: "'e \<Rightarrow> bool"
  assumes "intrinsicConflict direct"
      "statute remoter"
      "(\<forall> x. intrinsicConflict x \<longrightarrow> barsUnion x)"
      "(\<forall> x. statute x \<longrightarrow> barsUnion x)"
  shows "barsUnion direct \<and> barsUnion remoter"
  using assms by blast

lemma a_change_of_degree_limit_can_change_the_status_of_the_same_pair:
  fixes oldLimit newLimit degree :: "nat"
  assumes "degree \<le> oldLimit"
      "newLimit < degree"
  shows "degree \<le> oldLimit \<and> \<not> degree \<le> newLimit"
  using assms by auto

lemma union_with_a_blood_relative_supplies_a_witness_for_affinity:
  fixes spouse kinsman relative :: "'e"
    and bodilyUnion kin :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "bodilyUnion spouse kinsman"
      "kin kinsman relative"
  shows "(\<exists> middle. bodilyUnion spouse middle \<and> kin middle relative)"
  using assms by blast

lemma the_death_of_the_intermediary_does_not_undo_a_past_ground:
  fixes spouse middle relative :: "'e"
    and formerlyUnited kin affinity :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and alive :: "'e \<Rightarrow> bool"
  assumes "formerlyUnited spouse middle"
      "kin middle relative"
      "\<not> alive middle"
      "(\<forall> x y z. formerlyUnited x y \<longrightarrow> kin y z \<longrightarrow> affinity x z)"
  shows "affinity spouse relative \<and> \<not> alive middle"
  using assms by blast

lemma the_sources_physical_ground_can_be_present_outside_lawful_marriage:
  fixes act :: "'e"
    and bodilyUnion lawful bearsAffinity :: "'e \<Rightarrow> bool"
  assumes "bodilyUnion act"
      "\<not> lawful act"
      "(\<forall> x. bodilyUnion x \<longrightarrow> bearsAffinity x)"
  shows "bearsAffinity act \<and> \<not> lawful act"
  using assms by blast

lemma betrothal_can_ground_a_rule_of_public_honesty_before_actual_affinity:
  fixes pair :: "'e"
    and betrothed actualUnion publicHonesty actualAffinity :: "'e \<Rightarrow> bool"
  assumes "betrothed pair"
      "\<not> actualUnion pair"
      "(\<forall> x. betrothed x \<longrightarrow> publicHonesty x)"
      "(\<forall> x. actualAffinity x \<longrightarrow> actualUnion x)"
  shows "publicHonesty pair \<and> \<not> actualAffinity pair"
  using assms by blast

lemma an_iterated_marriage_link_is_not_the_first_kind_of_affinity:
  fixes secondLink :: "'e"
    and iterated firstKind barredByFirstKind :: "'e \<Rightarrow> bool"
  assumes "iterated secondLink"
      "(\<forall> x. iterated x \<longrightarrow> \<not> firstKind x)"
      "(\<forall> x. barredByFirstKind x \<longrightarrow> firstKind x)"
  shows "\<not> barredByFirstKind secondLink"
  using assms by blast

lemma the_time_of_affinity_changes_its_effect_on_a_bond:
  fixes first later :: "'e"
    and preexistingAffinity laterAffinity preventsBond dissolvesBond :: "'e \<Rightarrow> bool"
  assumes "preexistingAffinity first"
      "laterAffinity later"
      "(\<forall> x. preexistingAffinity x \<longrightarrow> preventsBond x)"
      "(\<forall> x. laterAffinity x \<longrightarrow> \<not> dissolvesBond x)"
  shows "preventsBond first \<and> \<not> dissolvesBond later"
  using assms by blast

lemma affinity_inherits_the_degree_of_the_intervening_descent:
  fixes ego spouse relative :: "'e"
    and bloodDegree affineDegree :: "'e \<Rightarrow> 'e \<Rightarrow> nat"
    and marriedTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and degree :: "nat"
  assumes "marriedTo relative spouse"
      "bloodDegree ego relative = degree"
      "(\<forall> x y z. marriedTo y z \<longrightarrow> affineDegree x z = bloodDegree x y)"
  shows "affineDegree ego spouse = degree"
  using assms by metis

lemma degrees_realized_by_affinity_and_blood_have_the_same_range_under_transport:
  fixes kin affine :: "'e \<Rightarrow> nat"
    and mate :: "'e \<Rightarrow> 'e"
  assumes "(\<forall> x. affine (mate x) = kin x)"
      "(\<forall> y. (\<exists> x. kin x = affine y))"
  shows "(\<forall> d. ((\<exists> x. kin x = d)) \<longleftrightarrow> ((\<exists> y. affine y = d)))"
  using assms by metis

lemma the_proposed_official_duty_follows_from_a_bar_to_valid_contraction:
  fixes couple :: "'e"
    and prohibitedKinship validUnion continuingActToPrevent :: "'e \<Rightarrow> bool"
  assumes "prohibitedKinship couple"
      "(\<forall> x. prohibitedKinship x \<longrightarrow> \<not> validUnion x)"
      "(\<forall> x. \<not> validUnion x \<longrightarrow> continuingActToPrevent x)"
  shows "continuingActToPrevent couple"
  using assms by blast

lemma an_unknown_impediment_can_explain_incorrect_public_assessment:
  fixes marriageCase :: "'e"
    and reputedValid hiddenImpediment actuallyValid :: "'e \<Rightarrow> bool"
  assumes "reputedValid marriageCase"
      "hiddenImpediment marriageCase"
      "(\<forall> x. hiddenImpediment x \<longrightarrow> \<not> actuallyValid x)"
  shows "reputedValid marriageCase \<and> \<not> actuallyValid marriageCase"
  using assms by blast

lemma admitting_reported_testimony_does_not_remove_the_requirement_of_evidence:
  fixes testimony :: "'e"
    and receivedByReport admissible suppliesEvidence :: "'e \<Rightarrow> bool"
  assumes "receivedByReport testimony"
      "(\<forall> x. receivedByReport x \<longrightarrow> admissible x)"
      "(\<forall> x. admissible x \<longrightarrow> suppliesEvidence x)"
  shows "(\<exists> x. receivedByReport x \<and> suppliesEvidence x)"
  using assms by blast

lemma a_subsequent_emergency_baptism_preserves_an_existing_bond:
  fixes household :: "'e"
    and alreadyMarried emergencyBaptism laterKinship dissolves :: "'e \<Rightarrow> bool"
  assumes "alreadyMarried household"
      "emergencyBaptism household"
      "(\<forall> x. emergencyBaptism x \<longrightarrow> laterKinship x)"
      "(\<forall> x. alreadyMarried x \<longrightarrow> laterKinship x \<longrightarrow> \<not> dissolves x)"
  shows "laterKinship household \<and> \<not> dissolves household"
  using assms by blast

lemma the_common_opinion_limits_sacramental_kinship_to_two_rites:
  fixes baptism confirmation catechesis :: "'e"
    and generatesKinship :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. generatesKinship x \<longrightarrow> x = baptism \<or> x = confirmation)"
      "catechesis \<noteq> baptism"
      "catechesis \<noteq> confirmation"
  shows "\<not> generatesKinship catechesis"
  using assms by blast

lemma the_minister_and_sponsor_have_distinct_roles_in_spiritual_generation:
  fixes minister sponsor child :: "'e"
    and administers sponsors spiritualKin :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "administers minister child"
      "sponsors sponsor child"
      "(\<forall> x y. administers x y \<longrightarrow> spiritualKin x y)"
      "(\<forall> x y. sponsors x y \<longrightarrow> spiritualKin x y)"
  shows "spiritualKin minister child \<and> spiritualKin sponsor child"
  using assms by blast

lemma personal_sponsorship_and_the_spousal_relation_enter_a_derived_claim:
  fixes sponsor spouse child :: "'e"
    and sponsors oneFlesh derivedKin :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sponsors sponsor child"
      "oneFlesh spouse sponsor"
      "(\<forall> x y z. oneFlesh x y \<longrightarrow> sponsors y z \<longrightarrow> derivedKin x z)"
  shows "derivedKin spouse child"
  using assms by blast

lemma a_shared_child_connects_a_spiritual_parent_and_natural_parent:
  fixes sponsor parent child :: "'e"
    and spiritualParent naturalParent :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "spiritualParent sponsor child"
      "naturalParent parent child"
  shows "(\<exists> x. spiritualParent sponsor x \<and> naturalParent parent x)"
  using assms by blast

lemma adoption_establishes_a_legal_relation_to_a_former_outsider:
  fixes adopter child :: "'e"
    and outsider legallyReceived filialStanding :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "outsider child adopter"
      "legallyReceived adopter child"
      "(\<forall> x y. legallyReceived x y \<longrightarrow> filialStanding y x)"
  shows "outsider child adopter \<and> filialStanding child adopter"
  using assms by blast

lemma common_household_and_legal_recognition_ground_the_historical_prohibition:
  fixes adoptivePair :: "'e"
    and sharesHousehold civilBar churchRecognizes :: "'e \<Rightarrow> bool"
  assumes "sharesHousehold adoptivePair"
      "(\<forall> x. sharesHousehold x \<longrightarrow> civilBar x)"
      "(\<forall> x. civilBar x \<longrightarrow> churchRecognizes x)"
  shows "churchRecognizes adoptivePair"
  using assms by blast

lemma emancipation_can_end_a_collateral_adoptive_impediment:
  fixes pair :: "'e"
    and collateral emancipated remainsUnderPower continuingBar :: "'e \<Rightarrow> bool"
  assumes "collateral pair"
      "emancipated pair"
      "(\<forall> x. emancipated x \<longrightarrow> \<not> remainsUnderPower x)"
      "(\<forall> x. collateral x \<longrightarrow> continuingBar x \<longrightarrow> remainsUnderPower x)"
  shows "\<not> continuingBar pair"
  using assms by blast

end
