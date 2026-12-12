theory Moral_Hatred
  imports Moral_Love_Effects
begin

lemma harm_as_object_of_hatred:
  fixes hates repugnant appearsEvil :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
  assumes "\<forall> x y. hates x y \<longrightarrow> repugnant x y"
    "\<forall> x y. repugnant x y \<longrightarrow> appearsEvil x y"
    "hates p g"
  shows "appearsEvil p g"
  using assms by blast

lemma hatred_presupposes_a_loved_good:
  fixes hates loves fitting :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and obstructs :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and bad :: "'g"
  assumes "\<forall> x y. hates x y \<longrightarrow> (\<exists> z. obstructs y z \<and> fitting x z)"
    "\<forall> x z. fitting x z \<longrightarrow> loves x z"
    "hates p bad"
  shows "\<exists> g. loves p g \<and> obstructs bad g"
  using assms by blast

lemma hatred_cannot_exceed_its_own_causal_love:
  fixes hatred love :: "'a \<Rightarrow> bool"
    and causes stronger :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and h :: "'a"
  assumes "\<forall> a. hatred a \<longrightarrow> (\<exists> l. love l \<and> causes l a)"
    "\<forall> a e. causes a e \<longrightarrow> \<not> stronger e a"
    "hatred h"
  shows "\<exists> l. love l \<and> \<not> stronger h l"
  using assms by blast

lemma apparent_good_and_accidental_self_harm:
  fixes seeks seemsGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and harmful incidentallyHarmsSelf :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
  assumes "seeks p g"
    "\<forall> x y. seeks x y \<longrightarrow> seemsGood x y"
    "harmful p g"
    "\<forall> x y. seeks x y \<longrightarrow> harmful x y \<longrightarrow> incidentallyHarmsSelf x y"
  shows "seemsGood p g \<and> incidentallyHarmsSelf p g"
  using assms by blast

lemma particular_truth_can_be_repugnant:
  fixes trueClaim :: "'t \<Rightarrow> bool"
    and obstructsLovedGood repels :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and p :: "'p"
    and t :: "'t"
  assumes "trueClaim t"
    "obstructsLovedGood p t"
    "\<forall> x y. obstructsLovedGood x y \<longrightarrow> repels x y"
  shows "\<exists> x. trueClaim x \<and> repels p x"
  using assms by blast

lemma aversion_to_a_kind_without_concept_of_universality:
  fixes wolf :: "'animal \<Rightarrow> bool"
    and perceivesThreat avoids :: "'animal \<Rightarrow> 'animal \<Rightarrow> bool"
    and sheep :: "'animal"
  assumes "\<forall> w. wolf w \<longrightarrow> perceivesThreat sheep w"
    "\<forall> x y. perceivesThreat x y \<longrightarrow> avoids x y"
  shows "\<forall> w. wolf w \<longrightarrow> avoids sheep w"
  using assms by blast

end
