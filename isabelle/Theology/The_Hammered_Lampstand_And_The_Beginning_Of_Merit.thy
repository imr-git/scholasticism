theory The_Hammered_Lampstand_And_The_Beginning_Of_Merit
  imports Lombard_Two_Wills_And_Merit_Arguments Aquinas_TertiaConception
begin

lemma gregorys_distinction_between_three_kinds_of_growth_rules_out_a_delayed_first_merit_under_aquinass_counterfactual:
  fixes first later :: "'t"
    and bodily members degree :: "'t \<Rightarrow> nat"
    and fullness :: "nat"
    and merits :: "'t \<Rightarrow> bool"
  assumes "bodily first < bodily later"
    "members first < members later"
    "degree first = fullness"
    "\<forall> t. degree t \<le> fullness"
    "degree first \<le> degree later"
    "\<not> merits first \<longrightarrow> degree first < degree later"
  shows "(bodily first < bodily later \<and> members first < members later) \<and> merits first"
proof -
  have comparison: "(bodily first < bodily later \<and> members first < members later) \<and> degree first = degree later \<and> \<not>(\<forall>s t. members s < members t \<longrightarrow> degree s < degree t)" by (rule the_hammered_lampstand_allows_bodily_and_ecclesial_progress_while_the_virtue_of_christs_soul_is_already_full[where first=first and later=later and bodilyGlory=bodily and memberGrowth=members and soulVirtue=degree and fullness=fullness, OF assms(1-5)])
  from comparison assms(6) show ?thesis by auto
qed

end
