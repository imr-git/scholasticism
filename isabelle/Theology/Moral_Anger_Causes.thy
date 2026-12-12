theory Moral_Anger_Causes
  imports Moral_Anger
begin

lemma anger_takes_the_injury_personally:
  fixes angryOver seeksRedress concerns :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and p :: "'p"
    and e :: "'e"
  assumes "\<forall> x y. angryOver x y \<longrightarrow> seeksRedress x y"
    "\<forall> x y. seeksRedress x y \<longrightarrow> concerns x y"
    "\<not> concerns p e"
  shows "\<not> angryOver p e"
  using assms by blast

lemma anger_tracks_apparent_injustice:
  fixes angryOver seesJustRedress thinksUnjust :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and p :: "'p"
    and e :: "'e"
  assumes "\<forall> x y. angryOver x y \<longrightarrow> seesJustRedress x y"
    "\<forall> x y. seesJustRedress x y \<longrightarrow> thinksUnjust x y"
    "\<not> thinksUnjust p e"
  shows "\<not> angryOver p e"
  using assms by blast

lemma excellence_and_vulnerability_can_both_favor_anger:
  fixes slightAtExcellence vulnerable perceivesInjustice grieves disposedToAnger :: "'p \<Rightarrow> bool"
    and x y :: "'p"
  assumes "slightAtExcellence x"
    "vulnerable y"
    "\<forall> p. slightAtExcellence p \<longrightarrow> perceivesInjustice p"
    "\<forall> p. vulnerable p \<longrightarrow> grieves p"
    "\<forall> p. perceivesInjustice p \<longrightarrow> disposedToAnger p"
    "\<forall> p. grieves p \<longrightarrow> disposedToAnger p"
  shows "disposedToAnger x \<and> disposedToAnger y"
  using assms by blast

lemma acknowledgment_can_mitigate_anger:
  fixes acknowledges signalsRespect lessContempt mitigated :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "acknowledges p"
    "\<forall> x. acknowledges x \<longrightarrow> signalsRespect x"
    "\<forall> x. signalsRespect x \<longrightarrow> lessContempt x"
    "\<forall> x. lessContempt x \<longrightarrow> mitigated x"
  shows "mitigated p"
  using assms by blast

end
