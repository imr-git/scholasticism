theory Why_Hope_Comes_First_Among_The_Irascible_Passions
  imports Moral_Passion_Order
begin

definition within_pair :: "passion \<Rightarrow> nat" where
  "within_pair p = (if p \<in> {Hatred, Aversion, Despair, Daring, Sorrow} then 1 else 0)"

definition order_of_generation :: "passion \<Rightarrow> nat" where
  "order_of_generation p = 2 * stage p + within_pair p"

lemma hope_precedes_every_other_irascible_passion_and_anger_follows_the_others:
  assumes "faculty_of p = Irascible"
  shows "(p = Hope \<or> order_of_generation Hope < order_of_generation p) \<and>
    (p = Anger \<or> stage p < stage Anger)"
proof (rule conjI)
  from assms show "p = Hope \<or> order_of_generation Hope < order_of_generation p"
    by (cases p) (simp_all add: order_of_generation_def within_pair_def)
  show "p = Anger \<or> stage p < stage Anger" by (rule anger_last_among_irascibles[OF assms])
qed

lemma the_good_and_evil_pairs_refine_the_six_stages_in_the_order_of_generation:
  shows "order_of_generation Love < order_of_generation Hatred \<and>
    order_of_generation Desire < order_of_generation Aversion \<and>
    order_of_generation Hope < order_of_generation Despair \<and>
    order_of_generation Fear < order_of_generation Daring \<and>
    order_of_generation Joy < order_of_generation Sorrow"
  by (simp add: order_of_generation_def within_pair_def)

lemma greater_difficulty_and_salience_of_anger_can_coexist_with_priority_of_hope:
  shows "\<exists>(difficulty :: passion \<Rightarrow> nat) (salience :: passion \<Rightarrow> nat).
    difficulty Hope < difficulty Daring \<and> difficulty Daring < difficulty Anger \<and>
    salience Hope < salience Anger \<and> order_of_generation Hope < order_of_generation Anger"
  by (rule exI[where x="\<lambda>p. if p = Anger then 2 else if p = Daring then 1 else 0"],
      rule exI[where x="\<lambda>p. if p = Anger then 1 else 0"], simp add: order_of_generation_def within_pair_def)

lemma earlier_departure_on_a_path_is_compatible_with_first_intending_the_destination:
  shows "\<exists>(intention :: bool \<Rightarrow> nat) (travel :: bool \<Rightarrow> nat).
    travel False < travel True \<and> intention True < intention False"
  by (rule exI[where x="\<lambda>endpoint. if endpoint then 0 else 1"],
      rule exI[where x="\<lambda>endpoint. if endpoint then 1 else 0"], simp)

lemma anger_directed_at_retribution_can_presuppose_hope_without_assuring_victory:
  fixes retaliatesInDesire dares hopes prevails :: "'e \<Rightarrow> bool"
  assumes "retaliatesInDesire e" "\<forall>x. retaliatesInDesire x \<longrightarrow> dares x"
    "\<forall>x. dares x \<longrightarrow> hopes x" "\<not> prevails e"
  shows "(dares e \<and> hopes e) \<and> \<not> (\<forall>x. hopes x \<longrightarrow> prevails x)"
  using assms by blast

end
