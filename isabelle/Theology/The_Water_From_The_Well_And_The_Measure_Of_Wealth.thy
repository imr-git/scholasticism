theory The_Water_From_The_Well_And_The_Measure_Of_Wealth
  imports Moral_Desire Moral_Candidates
begin

lemma recurrence_of_a_finite_ration_and_increase_beyond_every_proposed_quantity_are_distinct:
  fixes ration :: nat and need seek :: "nat \<Rightarrow> nat"
  assumes finiteAtEach: "\<And>day. need day = ration" and increase: "\<And>limit. limit < seek limit"
  shows "(\<forall>day::nat. \<exists>later. day < later \<and> need later = ration) \<and>
    (\<exists>bound. \<forall>day. need day \<le> bound) \<and> \<not> (\<exists>bound::nat. \<forall>stage. seek stage \<le> bound)"
proof -
  have prior: "(\<forall>day. need day \<le> ration) \<and> \<not> (\<exists>bound. \<forall>n. seek n \<le> bound)"
    by (rule recurrence_and_unbounded_acquisition[where ration=ration and needed=need and sought=seek,
      OF finiteAtEach increase])
  have "\<forall>day. \<exists>later. day < later \<and> need later = ration"
    using finiteAtEach by (meson lessI)
  with prior show ?thesis by blast
qed

lemma enough_to_supply_life_and_increasing_a_hoard_rank_the_same_addition_differently:
  fixes need :: nat
  assumes support: "\<And>g. natural g \<Longrightarrow> subordinate g life"
    and exchange: "\<And>g. artificial g \<Longrightarrow> \<exists>n. natural n \<and> subordinate g n" and coin: "artificial money"
  shows "\<not> final_good subordinate money \<and>
    (\<forall>n. need \<le> n \<longrightarrow> min (n+1) need = min n need) \<and>
    (\<forall>n::nat. n < n+1) \<and> \<not> (\<exists>n::nat. \<forall>m. m \<le> n)"
proof (rule conjI)
  have wealth: "natural money \<or> artificial money" using coin by blast
  show "\<not> final_good subordinate money" by (rule wealth_instrumental[where g=money and life=life and subordinate=subordinate and natural=natural and artificial=artificial, OF wealth support exchange])
  have larger: "\<exists>m. \<not> m \<le> n" for n::nat by (rule exI[of _ "Suc n"], simp)
  show "(\<forall>n. need \<le> n \<longrightarrow> min (n+1) need = min n need) \<and>
    (\<forall>n::nat. n < n+1) \<and> \<not> (\<exists>n::nat. \<forall>m. m \<le> n)" using larger by (auto simp: min_def)
qed

lemma determinate_ends_at_every_stage_do_not_imply_a_last_target_of_the_entire_series:
  shows "\<exists>(target::nat \<Rightarrow> nat) (reached::nat \<Rightarrow> nat). (\<forall>n. reached n = target n) \<and>
    (\<forall>n. target n < target (n+1)) \<and> \<not> (\<exists>b. \<forall>n. target n \<le> b)"
proof -
  have beyond: "\<And>b. \<not> Suc b \<le> b" by simp
  show ?thesis
    by (rule exI[of _ Suc], rule exI[of _ Suc], intro conjI, simp, simp) (metis beyond)
qed

lemma a_single_universal_rule_can_cover_every_finite_term_without_a_last_term:
  assumes initial: "fallsUnder (0::nat)" and extends: "\<And>n. fallsUnder n \<Longrightarrow> fallsUnder (n+1)"
  shows "(\<forall>n. fallsUnder n) \<and> (\<forall>bound. \<exists>n. fallsUnder n \<and> bound < n) \<and>
    \<not> (\<exists>bound. \<forall>n. fallsUnder n \<longrightarrow> n \<le> bound)"
proof -
  have all: "\<And>n. fallsUnder n" using initial extends by (induct_tac n) auto
  have later: "\<exists>n. fallsUnder n \<and> b < n" for b by (rule exI[of _ "Suc b"], simp add: all)
  from all later show ?thesis by (meson not_less)

qed

lemma delight_at_an_attained_good_can_recur_while_some_desired_good_is_still_unattained:
  shows "\<exists>(wants::nat \<Rightarrow> bool) (has::nat \<Rightarrow> nat \<Rightarrow> bool) (delightsIn::nat \<Rightarrow> nat \<Rightarrow> bool).
    (\<forall>t g. delightsIn t g \<longleftrightarrow> wants g \<and> has t g) \<and>
    (\<forall>t. (\<exists>g. delightsIn t g) \<and> (\<exists>g. wants g \<and> \<not> has t g))"
proof -
  have attained: "\<exists>g. g \<le> t" for t::nat by (rule exI[of _ t], simp)
  have outside: "\<exists>g. \<not> g \<le> t" for t::nat by (rule exI[of _ "Suc t"], simp)
  show ?thesis
    by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>t g. g \<le> t"], rule exI[of _ "\<lambda>t g. g \<le> t"])
       (auto simp: attained outside)
qed

lemma the_negative_premise_about_proportion_is_essential_to_the_second_objection:
  shows "(\<forall>fitting proportioned. (fitting \<longrightarrow> proportioned) \<longrightarrow> \<not> proportioned \<longrightarrow> \<not> fitting) \<and>
    (\<exists>fitting proportioned. (fitting \<longrightarrow> proportioned) \<and> proportioned \<and> fitting)"
  by blast

end
