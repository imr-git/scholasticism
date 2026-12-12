theory Nature_Of_Prophecy
  imports Precepts_Of_Temperance
begin

lemma a_confirming_sign_supports_an_announcement_of_something_known:
  fixes confirms :: "'s \<Rightarrow> 'u \<Rightarrow> bool"
    and announces :: "'u \<Rightarrow> 'p \<Rightarrow> bool"
    and disclosed :: "'p \<Rightarrow> bool"
    and sign :: "'s"
    and speech :: "'u"
    and truth :: "'p"
  assumes "confirms sign speech"
    "announces speech truth"
    "\<forall> p. announces speech p \<longrightarrow> disclosed p"
  shows "\<exists> u. confirms sign u \<and> announces u truth \<and> disclosed truth"
  using assms by blast

lemma intermittent_illumination_fails_the_condition_for_a_standing_habit:
  fixes illumined :: "'t \<Rightarrow> bool"
    and permanent :: "bool"
    and first later :: "'t"
  assumes "illumined first"
    "\<not> illumined later"
    "permanent \<longrightarrow> (\<forall> t. illumined t)"
  shows "(\<exists> t. illumined t) \<and> \<not> permanent"
  using assms by blast

lemma a_hidden_present_truth_can_fall_under_prophetic_disclosure:
  fixes present accessibleToDivineLight canBeRevealed future :: "'p \<Rightarrow> bool"
    and hidden :: "'p"
  assumes "present hidden"
    "\<forall> p. present p \<longrightarrow> \<not> future p"
    "accessibleToDivineLight hidden"
    "\<forall> p. accessibleToDivineLight p \<longrightarrow> canBeRevealed p"
  shows "\<not> (\<forall> p. canBeRevealed p \<longrightarrow> future p)"
  using assms by blast

lemma receiving_one_disclosure_does_not_give_all_the_contents_of_its_source:
  fixes knownToTeacher disclosed knownFromRevelation :: "'p \<Rightarrow> bool"
    and one another :: "'p"
  assumes "disclosed one"
    "\<not> disclosed another"
    "knownToTeacher another"
    "\<forall> p. knownFromRevelation p \<longleftrightarrow> disclosed p"
  shows "knownFromRevelation one \<and> \<not> (\<forall> p. knownToTeacher p \<longrightarrow> knownFromRevelation p)"
  using assms by blast

lemma certainty_about_explicit_revelation_need_not_extend_to_every_impulse:
  fixes explicit knowsOrigin impulse :: "'e \<Rightarrow> bool"
    and message movement :: "'e"
  assumes "explicit message"
    "\<forall> e. explicit e \<longrightarrow> knowsOrigin e"
    "impulse movement"
    "\<not> knowsOrigin movement"
  shows "knowsOrigin message \<and> \<not> (\<forall> e. impulse e \<longrightarrow> knowsOrigin e)"
  using assms by blast

lemma a_false_enunciation_cannot_derive_from_the_first_truth_as_prophetic_teaching:
  fixes prophetic taught trueOf :: "'p \<Rightarrow> bool"
    and ground :: "'p \<Rightarrow> 'g"
    and firstTruth :: "'g"
  assumes "\<forall> p. prophetic p \<longrightarrow> taught p"
    "\<forall> p. taught p \<longrightarrow> ground p = firstTruth"
    "\<forall> p. ground p = firstTruth \<longrightarrow> trueOf p"
  shows "\<forall> p. \<not> trueOf p \<longrightarrow> \<not> prophetic p"
proof (rule faith_excludes_false[where ground=ground and first_truth=firstTruth])
  show "\<And>p. prophetic p \<Longrightarrow> ground p = firstTruth" using assms(1,2) by blast
  show "\<And>p. ground p = firstTruth \<Longrightarrow> trueOf p" using assms(3) by blast
qed

end
