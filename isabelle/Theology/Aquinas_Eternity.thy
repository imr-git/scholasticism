theory Aquinas_Eternity
  imports Aquinas_Infinity
begin

lemma pure_act_excludes_every_change:
  fixes changes unrealized :: "'f \<Rightarrow> bool"
  assumes "(\<forall> f. changes f \<longrightarrow> unrealized f)"
      "(\<forall> f. \<not> unrealized f)"
  shows "\<not> (\<exists> f. changes f)"
  using assms by blast

lemma creature_mutable_by_anothers_power:
  fixes god :: "'e"
    and created depends canBeWithdrawn :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. x \<noteq> god \<longrightarrow> created x)"
      "(\<forall> x. created x \<longrightarrow> depends x)"
      "(\<forall> x. depends x \<longrightarrow> canBeWithdrawn x)"
      "\<not> canBeWithdrawn god"
  shows "(\<forall> x. (\<not> canBeWithdrawn x) \<longleftrightarrow> x = god)"
  using assms by blast

lemma eternity_without_boundary_or_succession:
  fixes enduring immutable begins ends successive :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. begins x \<longrightarrow> \<not> immutable x)"
      "(\<forall> x. ends x \<longrightarrow> \<not> immutable x)"
      "(\<forall> x. enduring x \<longrightarrow> successive x \<longrightarrow> \<not> immutable x)"
  shows "(\<forall> x. enduring x \<longrightarrow> immutable x \<longrightarrow> (\<not> begins x \<and> \<not> ends x) \<and> \<not> successive x)"
  using assms by blast

lemma divine_duration_is_its_own_eternity:
  fixes god :: "'e"
    and being duration :: "'e \<Rightarrow> 'e"
    and fixed eternal :: "'e \<Rightarrow> bool"
  assumes "fixed god"
      "(\<forall> x. fixed x \<longrightarrow> eternal x)"
      "god = being god"
      "(\<forall> x. fixed x \<longrightarrow> being x = duration x)"
  shows "eternal god \<and> god = duration god"
  using assms by metis

lemma proper_eternity_and_participation:
  fixes god :: "'e"
    and properlyEternal entirelyImmutable fixedInSomeRespect participates :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. properlyEternal x \<longrightarrow> entirelyImmutable x)"
      "(\<forall> x. entirelyImmutable x \<longrightarrow> x = god)"
      "(\<forall> x. fixedInSomeRespect x \<longrightarrow> participates x)"
  shows "((\<forall> x. properlyEternal x \<longrightarrow> x = god)) \<and> ((\<forall> x. fixedInSomeRespect x \<longrightarrow> participates x))"
  using assms by blast

lemma succession_distinguishes_time_from_eternity:
  fixes time eternity :: "'e"
    and successive :: "'e \<Rightarrow> bool"
  assumes "successive time"
      "\<not> successive eternity"
  shows "time \<noteq> eternity"
  using assms by blast

lemma aevum_between_time_and_eternity:
  fixes time aevum eternity :: "'e"
    and internal attendant :: "'e \<Rightarrow> bool"
  assumes "internal time"
      "\<not> internal aevum"
      "attendant aevum"
      "\<not> attendant eternity"
  shows "time \<noteq> aevum \<and> aevum \<noteq> eternity"
  using assms by blast

lemma one_measure_of_aeviternal_beings:
  fixes aeviternal first :: "'e \<Rightarrow> bool"
    and measuredBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<exists> f. first f)"
      "(\<forall> a b. first a \<longrightarrow> first b \<longrightarrow> a = b)"
      "(\<forall> f x. first f \<longrightarrow> aeviternal x \<longrightarrow> measuredBy x f)"
  shows "(\<exists> f. ((\<forall> x. aeviternal x \<longrightarrow> measuredBy x f)) \<and> ((\<forall> g. first g \<longrightarrow> g = f)))"
  using assms by blast

lemma each_being_is_undivided:
  fixes being simple composite united divided :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. being x \<longrightarrow> simple x \<or> composite x)"
      "(\<forall> x. simple x \<longrightarrow> \<not> divided x)"
      "(\<forall> x. being x \<longrightarrow> composite x \<longrightarrow> united x)"
      "(\<forall> x. united x \<longrightarrow> \<not> divided x)"
  shows "(\<forall> x. being x \<longrightarrow> being x \<and> \<not> divided x)"
  using assms by blast

lemma unity_opposed_to_division:
  fixes one many :: "'e"
    and divided :: "'e \<Rightarrow> bool"
    and measures :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and countedWith :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> divided one"
      "divided many"
      "countedWith many one"
      "(\<forall> x u. countedWith x u \<longrightarrow> measures u x)"
  shows "one \<noteq> many \<and> measures one many"
  using assms by blast

lemma uniqueness_by_fullness_of_perfection:
  fixes divine :: "'e \<Rightarrow> bool"
    and possesses :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x f. divine x \<longrightarrow> possesses x f)"
      "(\<forall> x y. divine x \<longrightarrow> divine y \<longrightarrow> x \<noteq> y \<longrightarrow> (\<exists> f. (possesses x f \<and> \<not> possesses y f) \<or> (possesses y f \<and> \<not> possesses x f)))"
  shows "(\<forall> x y. divine x \<longrightarrow> divine y \<longrightarrow> x = y)"
  using assms by blast

lemma simplicity_and_unrestricted_act_ground_supreme_unity:
  fixes god :: "'e"
    and subsistent contracted actuallyDivided potentiallyDivisible :: "'e \<Rightarrow> bool"
  assumes "subsistent god"
      "(\<forall> x. contracted x \<longrightarrow> \<not> subsistent x)"
      "\<not> potentiallyDivisible god"
      "(\<forall> x. actuallyDivided x \<longrightarrow> potentiallyDivisible x)"
  shows "\<not> contracted god \<and> \<not> actuallyDivided god \<and> \<not> potentiallyDivisible god"
  using assms by blast

end
