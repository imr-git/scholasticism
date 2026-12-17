theory Aquinas_ThreeGradesOfMiracleAndTheMeasureOfCreatedPower
  imports Aquinas_TheEclipseTheObserverAndTheProperMeaningOfMiracle
begin

lemma augustines_common_explanation_of_the_birth_and_the_entry_through_closed_doors_settles_their_source_without_comparing_their_difficulty_for_nature:
  fixes birth entry :: "'event"
    and source :: "'event \<Rightarrow> 'agent"
    and exceeds :: "'event \<Rightarrow> nat"
  assumes "source birth = source entry"
    "exceeds birth \<noteq> exceeds entry"
  shows "source birth = source entry \<and> \<not> (\<exists> f. \<forall> e. exceeds e = f (source e))"
  using assms by metis

lemma being_within_a_single_unrestricted_power_does_not_make_strictly_different_finite_capacities_equal:
  fixes fitsWithinPower :: "nat \<Rightarrow> bool"
    and small great :: "nat"
  assumes "\<forall> n. fitsWithinPower n"
    "small < great"
  shows "(fitsWithinPower small \<and> fitsWithinPower great) \<and> small \<noteq> great \<and> \<not> (\<forall> m n. fitsWithinPower m \<longrightarrow> fitsWithinPower n \<longrightarrow> m = n)"
  using assms by auto

lemma greater_works_done_through_a_believer_leave_christ_the_source_of_both_works_in_augustines_reading_of_john:
  fixes christ believer :: "'agent"
    and first greater :: "'work"
    and does :: "'agent \<Rightarrow> 'work \<Rightarrow> bool"
    and worksThrough :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'work \<Rightarrow> bool"
    and rank :: "'work \<Rightarrow> nat"
  assumes "does christ first"
    "worksThrough christ believer greater"
    "\<forall> a b w. worksThrough a b w \<longrightarrow> does a w \<and> does b w"
    "rank first < rank greater"
  shows "(does christ first \<and> does christ greater \<and> does believer greater) \<and> rank first < rank greater \<and> \<not> (\<forall> x y. does christ x \<longrightarrow> does christ y \<longrightarrow> rank x = rank y)"
  using assms by (metis less_irrefl)

lemma an_effect_beyond_nature_in_kind_in_subject_or_only_in_manner_has_three_different_patterns_of_natural_reach:
  fixes glory rising rain :: "'event"
    and kind subject mode :: "'event \<Rightarrow> bool"
  assumes "(\<forall> e. mode e \<longrightarrow> subject e) \<and> (\<forall> e. subject e \<longrightarrow> kind e)"
    "\<not> kind glory"
    "kind rising \<and> \<not> subject rising"
    "subject rain \<and> \<not> mode rain"
  shows "(\<not> subject glory \<and> \<not> mode glory) \<and> (kind rising \<and> \<not> mode rising) \<and> (kind rain \<and> \<not> mode rain) \<and> glory \<noteq> rising \<and> rising \<noteq> rain \<and> glory \<noteq> rain"
  using assms by metis

lemma the_cure_from_fever_can_exceed_ordinary_nature_in_manner_without_becoming_an_effect_unavailable_in_kind:
  fixes cure :: "'work"
    and naturalKind usualMode exceedsManner exceedsKind :: "'work \<Rightarrow> bool"
  assumes "naturalKind cure"
    "\<not> usualMode cure"
    "\<forall> x. naturalKind x \<longrightarrow> \<not> usualMode x \<longrightarrow> exceedsManner x"
    "\<forall> x. exceedsKind x \<longrightarrow> \<not> naturalKind x"
  shows "(exceedsManner cure \<and> \<not> exceedsKind cure) \<and> naturalKind cure"
  using unusual_mode_of_restoration_differs_from_an_impossible_natural_effect[where cure=cure and naturalEffect=naturalKind and ordinaryMode=usualMode and exceedsInMode=exceedsManner and exceedsInSubstance=exceedsKind, OF assms] assms(1) by blast

lemma different_degrees_within_one_class_of_miracles_are_compatible_with_its_place_beneath_a_higher_class:
  fixes first second higher :: "'work"
    and kindRank extent :: "'work \<Rightarrow> nat"
  assumes "kindRank first = kindRank second"
    "extent first < extent second"
    "extent second < extent higher"
  shows "extent first < extent higher \<and> \<not> (\<forall> x y. kindRank x = kindRank y \<longrightarrow> extent x = extent y)"
  using assms by (metis less_irrefl less_trans)

lemma the_joint_reply_blocks_the_transfer_from_the_identity_of_divine_power_to_the_equality_of_natural_excess:
  fixes one two :: "'event"
    and source :: "'event \<Rightarrow> 'agent"
    and extent :: "'event \<Rightarrow> nat"
  assumes "source one = source two"
    "extent one < extent two"
  shows "source one = source two \<and> \<not> (\<exists> f. \<forall> e. extent e = f (source e))"
  using augustines_common_explanation_of_the_birth_and_the_entry_through_closed_doors_settles_their_source_without_comparing_their_difficulty_for_nature[where birth=one and entry=two and source=source and exceeds=extent] assms by auto

end
