theory Preventing_A_Harm_And_Ending_It
  imports Moral_Fear_Objects The_Due_Circumstance_And_The_Intended_End
begin

lemma a_harm_that_cannot_be_cured_can_leave_open_the_hope_needed_for_fear:
  fixes canAvert canCure stillHopes fearful imminentEvil :: "'e \<Rightarrow> bool"
  assumes preventable: "canAvert threat \<and> \<not> canCure threat" and closed: "\<not> canAvert certain"
    and prospect: "\<forall>e. stillHopes e \<longleftrightarrow> canAvert e" and need: "\<forall>e. fearful e \<longrightarrow> stillHopes e"
    and danger: "imminentEvil threat" and inView: "\<forall>e. imminentEvil e \<longrightarrow> stillHopes e \<longrightarrow> \<not> canCure e \<longrightarrow> fearful e"
  shows "(stillHopes threat \<and> fearful threat \<and> \<not> canCure threat) \<and> (\<not> stillHopes certain \<and> \<not> fearful certain) \<and> \<not> (\<forall>e. \<not> canCure e \<longrightarrow> \<not> fearful e)"
  using assms by blast

lemma the_anticipated_duration_of_a_hard_to_remedy_harm_can_increase_fear_even_if_relief_later_comes:
  fixes hardToCure appearsLasting judgedGraver fearedMore actuallyLasts :: "'e \<Rightarrow> bool"
  assumes hard: "hardToCure e" and expectation: "\<forall>x. hardToCure x \<longrightarrow> appearsLasting x"
    and burden: "\<forall>x. appearsLasting x \<longrightarrow> judgedGraver x" and response: "\<forall>x. judgedGraver x \<longrightarrow> fearedMore x"
    and relief: "\<not> actuallyLasts e"
  shows "(appearsLasting e \<and> fearedMore e \<and> \<not> actuallyLasts e) \<and> \<not> (\<forall>x. fearedMore x \<longrightarrow> actuallyLasts x)"
  using irremediability_increases_fear_by_duration[where irremediable=hardToCure and lasting=appearsLasting and graver=judgedGraver and moreFeared=fearedMore, OF hard expectation burden response] hard expectation relief by blast

lemma doubling_the_time_doubles_a_constant_burden_and_its_finite_totals_have_no_upper_bound:
  fixes rate periods :: nat
  assumes positive: "0 < rate"
  shows "(periods + periods) * rate = periods * rate + periods * rate \<and> (\<forall>bound. \<exists>length. bound < length * rate)"
proof -
  have unbounded: "\<forall>bound. \<exists>length. bound < length * rate"
  proof
    fix bound :: nat
    have "bound * rate + rate > bound" using positive by (cases rate; simp)
    then show "\<exists>length. bound < length * rate" by (intro exI[of _ "Suc bound"]; simp add: add.commute)
  qed
  show ?thesis using unbounded by (simp add: add_mult_distrib)
qed

lemma natural_irreversibility_does_not_supply_the_missing_proximity_in_the_example_of_death:
  fixes knowsDeath seesNear fears recognizesNoReturn :: "'p \<Rightarrow> bool"
  assumes knows: "knowsDeath p" and distant: "\<not> seesNear p" and needsNear: "\<forall>x. fears x \<longrightarrow> seesNear x" and natural: "recognizesNoReturn p"
  shows "(knowsDeath p \<and> recognizesNoReturn p \<and> \<not> fears p) \<and> \<not> (\<forall>x. recognizesNoReturn x \<longrightarrow> fears x)"
  using natural_death_when_it_seems_remote[where knowsDeath=knowsDeath and imaginesNear=seesNear and fearsDeath=fears, OF knows distant needsNear] natural by blast

lemma equal_intrinsic_degree_can_be_preserved_when_the_duration_and_total_exposure_increase:
  fixes degree brief prolonged :: nat
  assumes positive: "0 < degree" and later: "brief < prolonged"
  shows "\<exists>(quality :: nat \<Rightarrow> nat) (exposure :: nat \<Rightarrow> nat).
    quality brief = quality prolonged \<and> exposure brief < exposure prolonged \<and> \<not> (\<forall>s t. quality s = quality t \<longrightarrow> exposure s = exposure t)"
proof -
  have increases: "brief * degree < prolonged * degree" using positive later by simp
  have nonconstant: "\<not> (\<forall>s t :: nat. s * degree = t * degree)" using increases by (metis less_irrefl)
  have combined: "degree = degree \<and> brief * degree < prolonged * degree \<and>
    \<not> (\<forall>s t :: nat. degree = degree \<longrightarrow> s * degree = t * degree)" using increases nonconstant by blast
  show ?thesis
    apply (rule exI[where x="\<lambda>t::nat. degree"])
    apply (rule exI[where x="\<lambda>t::nat. t * degree"])
    by (rule combined)
qed

lemma the_same_difficulty_of_recovery_leaves_prevention_undetermined:
  shows "\<exists>canPrevent hardToCure :: bool \<Rightarrow> bool. (\<forall>b. hardToCure b) \<and> canPrevent True \<and> \<not> canPrevent False \<and> \<not> (\<forall>b. hardToCure b \<longrightarrow> \<not> canPrevent b)"
  by (rule exI[of _ "\<lambda>b. b"], rule exI[of _ "\<lambda>b. True"], auto)

lemma a_temporal_circumstance_can_make_one_instance_of_the_same_kind_of_harm_graver:
  fixes kind :: "'e \<Rightarrow> 'k" and prolonged :: "'e \<Rightarrow> bool" and burden :: "'e \<Rightarrow> nat"
  assumes species: "kind long = kind short" and lasts: "prolonged long" and brief: "\<not> prolonged short" and difference: "burden short < burden long"
  shows "(kind long = kind short \<and> long \<noteq> short \<and> burden short < burden long) \<and> \<not> (\<forall>a b. kind a = kind b \<longrightarrow> (prolonged a \<longleftrightarrow> prolonged b))"
  using an_accident_can_belong_to_the_deed_without_entering_its_essential_description[where kind=kind and atDueTime=prolonged, OF species lasts brief] species difference by blast

end
