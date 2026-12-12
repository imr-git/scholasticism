theory Moral_Anger
  imports Moral_Daring
begin

lemma anger_requires_grief_and_prospective_redress:
  fixes injured sorrowful angry expectsRedress :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "injured p"
    "\<forall> x. injured x \<longrightarrow> sorrowful x"
    "\<forall> x. angry x \<longrightarrow> expectsRedress x"
    "\<not> expectsRedress p"
  shows "sorrowful p \<and> \<not> angry p"
  using assms by blast

lemma anger_has_two_aspects_of_object:
  fixes soughtAsGood resentedAsHarmful :: "'g \<Rightarrow> bool"
    and redress wrongdoer :: "'g"
    and willedPurelyAsHarm :: "'g \<Rightarrow> bool"
  assumes "soughtAsGood redress"
    "resentedAsHarmful wrongdoer"
    "\<forall> g. soughtAsGood g \<longrightarrow> \<not> willedPurelyAsHarm g"
  shows "\<not> willedPurelyAsHarm redress \<and> resentedAsHarmful wrongdoer"
  using assms by blast

lemma anger_belongs_to_irascible:
  "passion_object Anger = ArduousEvil \<and> faculty_of Anger = Irascible" by simp

lemma anger_presupposes_a_comparison:
  fixes angry seeksRedress compares usesReason :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "angry p"
    "\<forall> x. angry x \<longrightarrow> seeksRedress x"
    "\<forall> x. seeksRedress x \<longrightarrow> compares x"
    "\<forall> x. compares x \<longrightarrow> usesReason x"
  shows "usesReason p"
  using assms by blast

lemma naturality_depends_on_the_comparison:
  fixes moreNatural :: "'aspect \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and animal rational :: "'aspect"
    and desire anger :: "'p"
  assumes "moreNatural animal desire anger"
    "moreNatural rational anger desire"
    "\<forall> a x y. moreNatural a x y \<longrightarrow> \<not> moreNatural a y x"
  shows "animal \<noteq> rational"
  using assms by metis

lemma hatred_and_anger_differ_in_formal_reason:
  fixes asEvil asJust withoutQualification :: "'a \<Rightarrow> bool"
    and hatred anger :: "'a"
  assumes "asEvil hatred"
    "asJust anger"
    "\<forall> x. asEvil x \<longrightarrow> withoutQualification x"
    "\<forall> x. asJust x \<longrightarrow> \<not> withoutQualification x"
  shows "hatred \<noteq> anger"
  using assms by metis

lemma anger_ranges_over_those_regarded_as_answerable:
  fixes angryAt eligibleForJustice attributedInjury :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "angryAt p"
    "\<forall> x. angryAt x \<longrightarrow> attributedInjury x"
    "\<forall> x. attributedInjury x \<longrightarrow> eligibleForJustice x"
  shows "eligibleForJustice p"
  using assms by blast

lemma lasting_anger_can_outlive_initial_arousal:
  fixes bitter remembers persists quick :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "bitter p"
    "\<forall> x. bitter x \<longrightarrow> remembers x"
    "\<forall> x. remembers x \<longrightarrow> persists x"
    "\<not> quick p"
  shows "persists p \<and> \<not> quick p"
  using assms by blast

end
