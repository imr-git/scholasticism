theory Wealth_And_Honor
  imports Moral_Candidates Attainment_Of_The_End
begin

lemma the_scope_of_a_market_leaves_open_the_judgment_of_the_wise:
  assumes market: "\<And>g. crowd g \<Longrightarrow> saleable g" and outside: "\<not> saleable higher" and beats: "better higher money"
    and sound: "\<And>p g. wise p \<Longrightarrow> \<not> better g (chosen p)" and judicious: "wise judge"
  shows "\<not> crowd higher \<and> chosen judge \<noteq> money"
proof -
  have "\<not> (\<exists>g. better g (chosen judge))"
    by (rule a_well_disposed_appetite_selects_the_best_under_the_calibration_premise[where well_disposed=wise and better=better and chosen=chosen and p=judge, OF sound judicious])
  with market outside beats show ?thesis by auto
qed

lemma universal_exchangeability_among_saleable_goods_leaves_wisdom_unpurchased:
  assumes market: "\<And>x. buys money x \<longleftrightarrow> saleable x" and spiritual: "\<not> saleable wisdom" and want: "needed wisdom"
  shows "(\<forall>x. saleable x \<longrightarrow> buys money x) \<and> \<not> adequate_good needed buys money"
proof -
  have "\<not> buys money wisdom" using market spiritual by blast
  from unmet_desire_excludes[where desired=needed and supplies=buys and g=money and x=wisdom, OF want this] market show ?thesis by blast
qed

lemma the_superiority_of_generous_distribution_distinguishes_wealth_from_happiness:
  fixes retain give :: "'g \<Rightarrow> nat"
  assumes "give happiness < retain happiness" "retain wealth < give wealth"
  shows "wealth \<noteq> happiness" using assms by auto

lemma money_and_what_it_buys_both_point_beyond_themselves:
  assumes is_money: "artificial money" and support: "\<And>x. natural x \<Longrightarrow> serves x life"
    and exchange: "\<And>x. artificial x \<Longrightarrow> \<exists>n. natural n \<and> serves x n"
    and order: "\<And>x y z. serves x y \<Longrightarrow> serves y z \<Longrightarrow> serves x z"
  shows "(\<exists>n. natural n \<and> serves money n \<and> serves n life) \<and> serves money life \<and> \<not> final_good serves money"
proof -
  have classified: "natural money \<or> artificial money" using is_money by blast
  have excluded: "\<not> final_good serves money" by (rule wealth_instrumental[where subordinate=serves and natural=natural and artificial=artificial and life=life and g=money, OF classified support exchange])
  obtain n where witness: "natural n" "serves money n" using exchange is_money by blast
  have sustain: "serves n life" by (rule support[OF witness(1)])
  with order[OF witness(2) sustain] witness excluded show ?thesis by blast
qed

lemma a_measure_of_natural_sufficiency_can_coexist_with_unbounded_acquisition:
  fixes enough :: nat
  shows "(\<exists>n. \<forall>m. n \<le> m \<longrightarrow> enough \<le> m) \<and> (\<forall>n::nat. \<exists>m. n < m) \<and> \<not> (\<forall>n. n < enough)"
proof -
  have a: "\<exists>n. \<forall>m. n \<le> m \<longrightarrow> enough \<le> m" by (rule exI[of _ enough], simp)
  have b: "\<forall>n::nat. \<exists>m. n < m" by (meson lessI)
  have c: "\<not> (\<forall>n. n < enough)" by (metis less_irrefl)
  from a b c show ?thesis by blast
qed

lemma persistent_desire_does_not_identify_its_object_or_its_motive:
  "\<exists>(lasting :: nat \<Rightarrow> nat) (successive :: nat \<Rightarrow> nat) (attachment :: nat \<Rightarrow> nat).
     (\<forall>n. lasting (Suc n) = lasting n \<and> attachment n < attachment (Suc n)) \<and> (\<forall>n. successive (Suc n) \<noteq> successive n)"
  by (rule exI[of _ "\<lambda>_. 0"], rule exI[of _ id], rule exI[of _ id], simp)

lemma receiving_an_honor_does_not_change_what_makes_the_act_virtuous:
  assumes "virtuous p" "receives p honor" "\<And>x. virtuous x \<Longrightarrow> aims x happiness"
    "\<And>x. aims x honor \<Longrightarrow> ambitious x" "\<And>x. virtuous x \<Longrightarrow> \<not> ambitious x"
  shows "receives p honor \<and> aims p happiness \<and> \<not> aims p honor \<and> honor \<noteq> happiness" using assms by metis

lemma honor_due_to_excellence_can_follow_without_constituting_its_ground:
  assumes due: "due_for honor excellence" and sign: "\<And>s e. due_for s e \<Longrightarrow> attests s e"
    and order: "\<And>s e. attests s e \<Longrightarrow> prior e s" and strict: "\<And>g. \<not> prior g g"
  shows "attests honor excellence \<and> prior excellence honor \<and> honor \<noteq> excellence"
proof -
  have witness: "attests honor excellence" by (rule sign[OF due])
  from honor_presupposes_excellence[where attests=attests and prior=prior and honor=honor and excellence=excellence, OF witness order strict] witness order[OF witness] show ?thesis by blast
qed

lemma the_bearer_of_reverence_can_differ_from_the_bearer_of_happiness:
  assumes "bearer honor = giver" "bearer happiness = recipient" "giver \<noteq> recipient"
  shows "honor \<noteq> happiness" using assms by auto

lemma costly_pursuit_of_a_sign_can_be_explained_by_desire_for_what_it_signifies:
  assumes "craves p excellence" "trusts p honor excellence" "\<And>x s g. craves x g \<Longrightarrow> trusts x s g \<Longrightarrow> pays_cost x s" "honor \<noteq> excellence"
  shows "\<exists>g. g \<noteq> honor \<and> craves p g \<and> trusts p honor g \<and> pays_cost p honor" using assms by metis

lemma learning_from_possession_distinguishes_hunger_for_wisdom_from_temporal_thirst:
  assumes "better_known wisdom" "insufficient water" "\<And>x. better_known x \<Longrightarrow> wants_next x"
    "\<And>x. insufficient x \<Longrightarrow> \<not> wants_next x" "\<exists>y. wants_next y \<and> y \<noteq> water"
  shows "wants_next wisdom \<and> \<not> wants_next water \<and> wisdom \<noteq> water \<and> (\<exists>y. wants_next y \<and> y \<noteq> water)"
  using assms by metis

end
