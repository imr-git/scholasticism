theory Abundant_Justice_And_The_Anger_That_It_Restrains
  imports The_Anger_Of_Matthew_And_The_Order_Of_Voluntary_Passion_Disputed
begin

lemma great_strength_under_a_threshold_reading_need_not_be_greatest_among_all_comparands:
  fixes threshold :: nat
  shows "\<exists> strength :: bool \<Rightarrow> nat. threshold < strength True \<and> \<not> (\<forall> x. strength x \<le> strength True)"
  proof -
    let ?s = "\<lambda> x :: bool. if x then threshold + 1 else threshold + 2"
    have a: "threshold < ?s True" by simp
    have b: "\<not> (\<forall> x. ?s x \<le> ?s True)" proof
      assume h: "\<forall> x. ?s x \<le> ?s True"
      from h have "?s False \<le> ?s True" by blast
      then show False by simp
    qed
    from a b show ?thesis by (intro exI[where x="?s"]) simp
  qed

lemma restraint_of_disordered_anger_leaves_room_for_zeal_governed_by_reason:
  fixes sensitive regulated broad narrow prevented :: "'a \<Rightarrow> bool"
  assumes "sensitive zeal" "regulated zeal" "\<forall> a. sensitive a \<longrightarrow> broad a" "\<forall> a. narrow a \<longrightarrow> \<not> regulated a"
    "narrow lapse" "\<forall> a. prevented a \<longleftrightarrow> narrow a"
  shows "prevented lapse \<and> (broad zeal \<and> \<not> prevented zeal) \<and> \<not> (\<forall> a. broad a \<longrightarrow> prevented a)"
  using jeromes_prohibition_can_cover_the_narrow_sense_while_a_regulated_movement_satisfies_the_broader_sense[where zeal=zeal and sensitive=sensitive and regulated=regulated and broad=broad and narrow=narrow] assms by blast

end
