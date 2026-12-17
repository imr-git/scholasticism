theory Aquinas_Infinity
  imports Aquinas_Perfection
begin

lemma subsisting_act_is_unbounded:
  fixes god :: "'e"
    and receives :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and limited :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. limited x \<longrightarrow> (\<exists> r. receives r x))"
      "(\<forall> r. \<not> receives r god)"
  shows "\<not> limited god"
  using assms by blast

lemma free_of_matter_still_finite_in_being:
  fixes created freeOfMatter contracted restricted :: "'e \<Rightarrow> bool"
    and receives :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. created x \<longrightarrow> (\<exists> n. receives n x))"
      "(\<forall> n x. receives n x \<longrightarrow> contracted x)"
      "(\<forall> x. restricted x \<longrightarrow> \<not> freeOfMatter x)"
  shows "(\<forall> x. created x \<longrightarrow> freeOfMatter x \<longrightarrow> contracted x \<and> \<not> restricted x)"
  using assms by blast

lemma determination_of_actual_magnitude:
  fixes physical mathematical definiteNature figured bounded :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. physical x \<longrightarrow> definiteNature x)"
      "(\<forall> x. definiteNature x \<longrightarrow> bounded x)"
      "(\<forall> x. mathematical x \<longrightarrow> figured x)"
      "(\<forall> x. figured x \<longrightarrow> bounded x)"
  shows "(\<forall> x. physical x \<or> mathematical x \<longrightarrow> bounded x)"
  using assms by blast

lemma finite_measure_and_open_successor:
  fixes realized :: "'e \<Rightarrow> bool"
    and speciesNumber :: "'e \<Rightarrow> nat"
    and countedBy :: "'e \<Rightarrow> nat \<Rightarrow> bool"
    and divisionStage :: "nat \<Rightarrow> bool"
  assumes "(\<forall> x. realized x \<longrightarrow> countedBy x (speciesNumber x))"
      "(\<forall> n. divisionStage n \<longrightarrow> divisionStage (n + 1))"
  shows "((\<forall> x. realized x \<longrightarrow> (\<exists> n. countedBy x n))) \<and> ((\<forall> n. divisionStage n \<longrightarrow> (\<exists> m. n < m \<and> divisionStage m)))"
  proof
  show "\<forall>x. realized x \<longrightarrow> (\<exists>n. countedBy x n)" using assms(1) by blast
  show "\<forall>n. divisionStage n \<longrightarrow> (\<exists>m. n < m \<and> divisionStage m)" using assms(2) by (auto intro!: exI[where x="_ + 1"])
qed

lemma immediate_conservation_entails_presence:
  fixes god :: "'e"
    and being :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and sustains presentTo :: "'e \<Rightarrow> 'e \<Rightarrow> 't \<Rightarrow> bool"
  assumes "(\<forall> x t. being x t \<longrightarrow> sustains god x t)"
      "(\<forall> a x t. sustains a x t \<longrightarrow> presentTo a x t)"
  shows "(\<forall> x t. being x t \<longrightarrow> sustains god x t \<and> presentTo god x t)"
  using assms by blast

lemma gives_being_to_all_in_a_place:
  fixes place :: "'g \<Rightarrow> bool"
    and occupies :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and sustains :: "'e \<Rightarrow> bool"
    and givesPlaceBeing :: "'g \<Rightarrow> bool"
  assumes "(\<forall> p. place p \<longrightarrow> givesPlaceBeing p)"
      "(\<forall> p. place p \<longrightarrow> (\<exists> x. occupies x p))"
      "(\<forall> x p. occupies x p \<longrightarrow> sustains x)"
  shows "(\<forall> p. place p \<longrightarrow> givesPlaceBeing p \<and> ((\<exists> x. occupies x p \<and> sustains x)) \<and> ((\<forall> y. occupies y p \<longrightarrow> sustains y)))"
  using assms by blast

lemma three_relations_of_universal_presence:
  fixes creature subjectToPower known sustained :: "'e \<Rightarrow> bool"
    and sight efficacy :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> subjectToPower x)"
      "(\<forall> x. subjectToPower x \<longrightarrow> sight x)"
      "(\<forall> x. sight x \<longrightarrow> known x)"
      "(\<forall> x. creature x \<longrightarrow> efficacy x)"
      "(\<forall> x. efficacy x \<longrightarrow> sustained x)"
  shows "(\<forall> x. creature x \<longrightarrow> subjectToPower x \<and> known x \<and> sustained x)"
  using assms by blast

lemma every_possible_place_and_no_parts:
  fixes god :: "'e"
    and possiblePlace :: "'g \<Rightarrow> bool"
    and hasPartIn wholeIn :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and divided :: "'e \<Rightarrow> bool"
    and givesExistence :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "(\<forall> p. possiblePlace p \<longrightarrow> givesExistence god p)"
      "(\<forall> a p. givesExistence a p \<longrightarrow> hasPartIn a p \<or> wholeIn a p)"
      "(\<forall> a p. hasPartIn a p \<longrightarrow> divided a)"
      "\<not> divided god"
  shows "(\<forall> p. possiblePlace p \<longrightarrow> wholeIn god p)"
  using assms by blast

end
