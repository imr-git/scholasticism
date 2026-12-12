theory Aquinas_EternalTruthAndTheTimesOfAJudgment
  imports Complex_Main Aquinas_TheFirstTruthAndManyReflectedTruths
begin

lemma the_two_arithmetical_examples_in_aquinas_and_augustine_hold_independently_of_when_they_are_recognized:
  fixes unitLength :: "nat"
  shows "(2 * unitLength + 3 * unitLength = 5 * unitLength) \<and> (7 * unitLength + 3 * unitLength = 10 * unitLength)"
  by simp

lemma a_chord_offset_from_the_center_is_strictly_shorter_than_the_diameter:
  fixes radius halfChord offset :: "real"
  assumes "0 \<le> radius"
    "0 < offset"
    "halfChord * halfChord + offset * offset = radius * radius"
  shows "2 * halfChord < 2 * radius"
  proof (rule ccontr)
  assume "\<not> 2 * halfChord < 2 * radius"
  then have h: "radius \<le> halfChord" by simp
  have bound: "radius * radius \<le> halfChord * halfChord" using h assms(1) by (intro mult_mono) auto
  have pos: "0 < offset * offset" using assms(2) by simp
  show False using assms(3) bound pos by linarith
qed

lemma universality_yields_eternity_if_lack_of_a_temporal_restriction_means_real_presence_at_every_time:
  fixes conceptItem :: "'kind"
    and unrestricted eternalConcept :: "'kind \<Rightarrow> bool"
    and instantiated :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "unrestricted conceptItem"
    "\<forall> x. unrestricted x \<longrightarrow> (\<forall> t. instantiated x t)"
    "\<forall> x. (\<forall> t. instantiated x t) \<longrightarrow> eternalConcept x"
  shows "eternalConcept conceptItem"
  using assms by auto

lemma the_eternity_of_a_future_tensed_truth_requires_a_created_bearer_at_each_earlier_time:
  fixes now :: "'person"
    and before :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and futureTrue :: "'person \<Rightarrow> bool"
    and bears :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and created :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. before t now \<longrightarrow> futureTrue t"
    "\<forall> t. futureTrue t \<longrightarrow> (\<exists> c. created c \<and> bears c t)"
  shows "\<forall> t. before t now \<longrightarrow> (\<exists> c. created c \<and> bears c t)"
  using assms by auto

lemma denying_any_truth_at_a_time_is_self_defeating_on_a_simultaneous_truth_bearer_reading:
  fixes before after :: "'kind"
    and anyTruth correctDenialAt :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. \<not> anyTruth t \<longrightarrow> correctDenialAt t"
    "\<forall> t. correctDenialAt t \<longrightarrow> anyTruth t"
  shows "\<not> (\<not> anyTruth before) \<and> \<not> (\<not> anyTruth after)"
  using assms by auto

lemma the_earlier_uniqueness_of_proper_eternity_excludes_a_created_knower_from_proper_eternity:
  fixes god knower :: "'kind"
    and eternal fixed fixedInARespect participates :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. eternal x \<longrightarrow> fixed x"
    "\<forall> x. fixed x \<longrightarrow> x = god"
    "\<forall> x. fixedInARespect x \<longrightarrow> participates x"
    "knower \<noteq> god"
  shows "\<not> eternal knower \<and> (fixedInARespect knower \<longrightarrow> participates knower)"
  using proper_eternity_and_participation[where god=god and properlyEternal=eternal and entirelyImmutable=fixed and fixedInSomeRespect=fixedInARespect and participates=participates, OF assms(1-3)] assms(4) by blast

lemma an_eternal_truth_has_an_eternal_intellectual_subject_and_a_spoken_token_is_a_sign_of_its_subjects_judgment:
  fixes god speaker :: "'person"
    and content :: "'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
    and eternalContent :: "'kind \<Rightarrow> bool"
    and eternalMind :: "'person \<Rightarrow> bool"
  assumes "\<forall> c. eternalContent c \<longrightarrow> eternalMind (bearer c)"
    "\<forall> p. eternalMind p \<longrightarrow> p = god"
    "eternalContent content"
    "speaker \<noteq> god"
  shows "bearer content = god \<and> speaker \<noteq> bearer content"
  using eternal_truth_belongs_to_the_eternal_intellect[where god=god and truthOf=bearer and eternalTruth=eternalContent and eternalMind=eternalMind, OF assms(1,2)] assms(3,4) by auto

lemma a_temporal_discovery_of_arithmetic_is_compatible_with_eternal_divine_knowledge_of_its_content:
  fixes early late :: "'kind"
    and humanKnows divineKnows :: "'kind \<Rightarrow> bool"
  assumes "\<not> humanKnows early \<and> humanKnows late"
    "\<forall> t. divineKnows t"
  shows "(divineKnows early \<and> \<not> humanKnows early) \<and> divineKnows late \<and> humanKnows late"
  using assms by auto

lemma omitting_a_date_from_a_universal_description_does_not_supply_instances_at_every_date:
  fixes first second :: "'person"
    and accountAt :: "'person \<Rightarrow> 'kind"
    and instanceAt :: "'person \<Rightarrow> bool"
  assumes "accountAt first = accountAt second"
    "instanceAt first \<and> \<not> instanceAt second"
  shows "accountAt first = accountAt second \<and> \<not> (\<forall> t. instanceAt t)"
  using assms by auto

lemma eternal_futurity_is_traced_to_the_first_cause_under_the_premise_that_every_futurity_has_a_causal_ground:
  fixes first :: "'kind"
    and alwaysGrounds eternalCause :: "'kind \<Rightarrow> bool"
    and futureAt presentGround :: "'kind \<Rightarrow> bool"
  assumes "\<forall> c. alwaysGrounds c \<longrightarrow> eternalCause c"
    "\<forall> c. eternalCause c \<longrightarrow> c = first"
    "\<forall> s. futureAt s \<longrightarrow> presentGround s"
  shows "(\<forall> c. alwaysGrounds c \<longrightarrow> c = first) \<and> (\<forall> s. \<not> presentGround s \<longrightarrow> \<not> futureAt s)"
  using assms by auto

lemma a_present_true_report_about_an_absent_past_judgment_requires_no_created_judgment_at_the_past_date:
  fixes earlier now :: "'kind"
    and humanJudgmentAt :: "'kind \<Rightarrow> bool"
    and deniesJudgmentAt :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> humanJudgmentAt earlier"
    "humanJudgmentAt now \<and> deniesJudgmentAt now earlier"
  shows "earlier \<noteq> now \<and> \<not> (\<forall> t s. deniesJudgmentAt t s \<longrightarrow> humanJudgmentAt s)"
  using assms by auto

end
