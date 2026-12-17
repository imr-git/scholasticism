theory Natural_Power_And_Received_Glory
  imports Present_Participation_And_Permanence
begin

lemma being_able_to_turn_to_a_helper_can_supply_a_route_to_an_end_beyond_ones_own_power:
  fixes person helper :: "'p" and endGood :: "'g" and mayTurn :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and canGive :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool" and attainsAlone :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "mayTurn person helper" "canGive helper person endGood" "\<not> attainsAlone person endGood"
  shows "(\<exists>h. mayTurn person h \<and> canGive h person endGood) \<and>
    \<not> (\<forall>x g. (\<exists>h. mayTurn x h \<and> canGive h x g) \<longrightarrow> attainsAlone x g)" using assms by blast

lemma assisted_access_to_a_higher_good_can_exceed_the_best_independent_attainment:
  fixes a b :: "'p" and alone assisted :: "'p \<Rightarrow> nat \<Rightarrow> bool" and higher lower :: nat
  assumes "assisted a higher" "\<not> alone a higher" "alone b lower"
    "\<And>n. alone b n \<or> assisted b n \<Longrightarrow> n \<le> lower" "lower < higher"
  shows "(\<exists>n. assisted a n \<and> \<not> alone a n \<and> \<not> (alone b n \<or> assisted b n)) \<and> alone b lower"
  using assms by (meson not_less)

lemma the_rule_for_degrees_within_one_species_does_not_transfer_across_species:
  shows "\<exists>species :: bool \<Rightarrow> bool. \<exists>causes :: bool \<Rightarrow> bool.
    (\<forall>x y. species x = species y \<longrightarrow> causes x \<longrightarrow> causes y) \<and> causes False \<and> \<not> causes True \<and> species False \<noteq> species True"
  by (rule exI[of _ id], rule exI[of _ Not], simp)

lemma pauls_prepared_good_exceeds_the_two_natural_principles_of_deliberate_action:
  fixes p :: "'p" and g :: "'g" and intellectual volitional produces :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<And>x y. produces x y \<Longrightarrow> intellectual x y \<or> volitional x y"
    "\<not> intellectual p g" "\<not> volitional p g"
  shows "\<not> produces p g \<and> \<not> (\<forall>y. produces p y)" using assms by blast

lemma natural_exercise_of_virtue_can_yield_imperfect_happiness_while_vision_exceeds_it:
  fixes p :: "'p" and created exercises imperfect final sight withinMode :: "'p \<Rightarrow> bool"
  assumes c: "created p" and act: "exercises p" and virtue: "\<And>x. exercises x \<Longrightarrow> imperfect x"
    and measure: "\<forall>x. created x \<longrightarrow> sight x \<longrightarrow> withinMode x" and excess: "\<forall>x. created x \<longrightarrow> \<not> withinMode x"
    and vision: "\<forall>x. final x \<longrightarrow> sight x"
  shows "imperfect p \<and> \<not> final p \<and> \<not> (\<forall>x. imperfect x \<longrightarrow> final x)"
  using nature_cannot_attain_vision[OF c measure excess vision] virtue[OF act] by blast

lemma preparation_ordered_to_a_final_gift_does_not_make_the_preparer_its_immediate_giver:
  fixes angel first :: "'a" and endGood :: "'g" and prepares confers :: "'a \<Rightarrow> 'g \<Rightarrow> bool" and belongsTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "prepares angel endGood" "belongsTo angel first" "angel \<noteq> first" "\<And>a. confers a endGood \<Longrightarrow> a = first"
  shows "belongsTo angel first \<and> prepares angel endGood \<and> \<not> confers angel endGood \<and>
    \<not> (\<forall>a. prepares a endGood \<longrightarrow> confers a endGood)" using assms by blast

lemma having_a_form_by_participation_is_insufficient_for_communicating_it:
  fixes a :: "'a" and f :: "'f" and possesses merelyReceived productive communicates :: "'a \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "possesses a f" "merelyReceived a f" "\<And>x g. merelyReceived x g \<Longrightarrow> \<not> productive x g"
    "\<And>x g. communicates x g \<Longrightarrow> productive x g"
  shows "possesses a f \<and> \<not> communicates a f \<and> \<not> (\<forall>x g. possesses x g \<longrightarrow> communicates x g)" using assms by blast

lemma the_psalms_named_giver_is_unique_given_the_limit_of_created_power:
  fixes god :: "'a" and glory :: "'g" and creature :: "'a \<Rightarrow> bool" and natural :: "'g \<Rightarrow> bool" and gives :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
  assumes psalm: "gives god glory" and division: "\<And>a. a = god \<or> creature a"
    and bounds: "\<forall>a g. creature a \<longrightarrow> gives a g \<longrightarrow> natural g" and beyond: "\<not> natural glory"
  shows "gives god glory \<and> (\<forall>a. gives a glory \<longleftrightarrow> a = god)"
proof -
  have sole: "\<And>a. gives a glory \<Longrightarrow> a = god"
    using only_god_confers_perfect_happiness[OF division bounds beyond] by blast
  show ?thesis using sole psalm by blast
qed

lemma teaching_the_reason_for_a_divine_work_and_giving_vision_have_distinct_objects:
  fixes angel god pupil :: "'a" and work essence :: "'o" and lights :: "'a \<Rightarrow> 'a \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "lights angel pupil work" "lights god pupil essence" "\<And>a p. lights a p essence \<Longrightarrow> a = god" "angel \<noteq> god"
  shows "work \<noteq> essence \<and> lights angel pupil work \<and> lights god pupil essence \<and> \<not> lights angel pupil essence"
  using assms by blast

lemma a_finite_limit_on_transmission_excludes_universal_renewal_of_the_received_form:
  fixes chainPossible :: "nat \<Rightarrow> bool" and bound :: nat
  assumes initial: "chainPossible 0" and limit: "\<not> chainPossible (bound+1)"
  shows "\<not> (\<forall>n. chainPossible n \<longrightarrow> chainPossible (n+1))"
proof
  assume extend: "\<forall>n. chainPossible n \<longrightarrow> chainPossible (n+1)"
  have every: "chainPossible n" for n
    by (induction n) (use initial extend in auto)
  from limit every[of "bound+1"] show False by contradiction
qed

end
