theory Order_Of_Ends
  imports Action_For_An_End
begin

lemma one_intended_end_specifies_a_self_movers_action_and_passion:
  fixes intended principle terminus :: "'a \<Rightarrow> 'g" and species :: "'g \<Rightarrow> 's"
  assumes source: "principle a = intended a" and term_eq: "terminus a = intended a"
    and act_eq: "active a = species (principle a)" and pass_eq: "passive a = species (terminus a)"
  shows "active a = passive a \<and> passive a = species (intended a)"
proof -
  have "active a = species (intended a) \<and> passive a = species (intended a)"
    by (rule specification_by_end[where a=a and intended=intended and principle=principle and terminus=terminus and formal_species=species ], fact+)
  then show ?thesis by simp
qed

lemma specifying_an_act_in_intention_does_not_require_prior_execution:
  "\<exists>(intended :: bool \<Rightarrow> nat) (executed :: bool \<Rightarrow> nat). intended True < intended False \<and> \<not> executed True \<le> executed False"
proof -
  obtain i e :: "bool \<Rightarrow> nat" where hi: "i True < i False" and he: "e False < e True"
    using first_in_intention_can_be_last_in_execution by blast
  have "\<not> e True \<le> e False" using he by simp
  with hi show ?thesis by blast
qed

lemma natural_and_moral_species_can_each_cut_across_the_other:
  "\<exists>(natural :: bool \<times> bool \<Rightarrow> bool) (moral :: bool \<times> bool \<Rightarrow> bool).
    (\<exists>a b. natural a = natural b \<and> moral a \<noteq> moral b) \<and> (\<exists>a b. moral a = moral b \<and> natural a \<noteq> natural b)"
  by (rule exI[of _ fst], rule exI[of _ snd]) (auto simp: ex_bool_eq)

lemma a_single_proximate_end_can_be_ordered_to_several_remote_ends:
  assumes "for_sake (prox a) first \<and> for_sake first further" "\<And>x y z. for_sake x y \<Longrightarrow> for_sake y z \<Longrightarrow> for_sake x z"
    "first \<noteq> further"
  shows "\<exists>x y. x \<noteq> y \<and> for_sake (prox a) x \<and> for_sake (prox a) y" using assms by blast

lemma opposed_evaluations_from_the_intended_end_distinguish_the_work_in_that_respect:
  assumes "\<And>x. praise_from_end x \<longleftrightarrow> praiseworthy (goal x)" "\<And>x. blame_from_end x \<longleftrightarrow> blameworthy (goal x)"
    "\<And>g. blameworthy g \<Longrightarrow> \<not> praiseworthy g" "praiseworthy (goal a)" "blameworthy (goal b)"
  shows "praise_from_end a \<and> blame_from_end b \<and> a \<noteq> b" using assms by auto

lemma indefinitely_many_possible_communications_can_have_a_first_good:
  "(\<forall>n :: nat. \<exists>m. n < m) \<and> \<not> (\<exists>n :: nat. n < 0)"
  by auto

lemma a_measured_actual_distribution_can_leave_the_further_possible_open:
  fixes bound :: nat
  shows "\<exists>actual :: nat \<Rightarrow> bool. actual bound \<and> \<not> actual (Suc bound) \<and> (\<forall>n. actual n \<longrightarrow> n \<le> bound) \<and> (\<forall>n :: nat. \<exists>m. n < m)"
proof -
  have open_ended: "\<forall>n :: nat. \<exists>m. n < m" by (rule conjunct1[OF indefinitely_many_possible_communications_can_have_a_first_good])
  show ?thesis by (rule exI[of _ "\<lambda>n. n \<le> bound"], use open_ended in simp)
qed

lemma repeated_addition_is_open_while_each_numeral_has_a_finite_derivation:
  fixes P :: "nat \<Rightarrow> bool"
  assumes base: "P 0" and step: "\<And>n. P n \<Longrightarrow> P (Suc n)"
  shows "\<forall>n. P n \<and> (\<exists>m. n < m \<and> P m)"
proof -
  have generated: "\<And>n. P n" using base step by (induct_tac n) auto
  show ?thesis
  proof
    fix n
    have "\<exists>m. n < m \<and> P m" by (rule exI[of _ "Suc n"], simp add: generated)
    with generated show "P n \<and> (\<exists>m. n < m \<and> P m)" by blast
  qed
qed

lemma arbitrarily_repeated_willing_of_willing_can_retain_one_end:
  fixes object_of :: "nat \<Rightarrow> 'g"
  assumes same: "\<And>n. object_of (Suc n) = object_of n"
  shows "\<forall>n. object_of n = object_of 0 \<and> (\<exists>m. n < m \<and> object_of m = object_of n)"
proof -
  have stable: "\<And>n. object_of n = object_of 0" by (induct_tac n) (simp_all add: same)
  show ?thesis
  proof
    fix n
    have "\<exists>m. n < m \<and> object_of m = object_of n" by (rule exI[of _ "Suc n"], simp add: same)
    with stable show "object_of n = object_of 0 \<and> (\<exists>m. n < m \<and> object_of m = object_of n)" by blast
  qed
qed

lemma actual_appetite_and_execution_require_both_principles_even_with_open_incidental_additions:
  fixes ultimate first_means :: "'g \<Rightarrow> bool"
  assumes intention: "\<not> (\<exists>g. ultimate g) \<Longrightarrow> \<not> wills" and execution: "\<not> (\<exists>g. first_means g) \<Longrightarrow> \<not> begins"
    and w: wills and b: begins
  shows "(\<exists>g. ultimate g) \<and> (\<exists>g. first_means g) \<and> (\<forall>n :: nat. \<exists>m. n < m)"
proof -
  have roots: "(\<exists>g. ultimate g) \<and> (\<exists>g. first_means g)"
    by (rule first_in_both_orders[where ultimate=ultimate and first_means=first_means and desire=wills and begins=begins, OF intention execution w b])
  from roots indefinitely_many_possible_communications_can_have_a_first_good show ?thesis by blast
qed

lemma four_distinct_constituents_can_belong_to_a_single_proposed_complete_good:
  "\<exists>(whole :: nat) (part_of :: nat \<Rightarrow> nat \<Rightarrow> bool). (\<forall>n. n < 4 \<longrightarrow> part_of n whole \<and> n \<noteq> whole) \<and>
    (\<forall>x. (\<forall>n. n < 4 \<longrightarrow> part_of n x) \<longrightarrow> x = whole)"
proof (rule exI[of _ 4], rule exI[of _ "\<lambda>n x. n < 4 \<and> x = 4"], intro conjI)
  show "\<forall>n :: nat. n < 4 \<longrightarrow> (n < 4 \<and> (4::nat) = 4) \<and> n \<noteq> 4" by auto
  show "\<forall>x :: nat. (\<forall>n :: nat. n < 4 \<longrightarrow> n < 4 \<and> x = 4) \<longrightarrow> x = 4"
  proof (intro allI impI)
    fix x :: nat
    assume h: "\<forall>n :: nat. n < 4 \<longrightarrow> n < 4 \<and> x = 4"
    from h[rule_format, of 0] show "x = 4" by simp
  qed
qed

lemma compatibility_of_two_goods_does_not_make_each_an_independent_complete_end:
  fixes ultimate desired :: "'g \<Rightarrow> bool" and within compatible :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes pursued: "\<And>g. ultimate g \<Longrightarrow> desired g" and complete: "\<And>g a. ultimate g \<Longrightarrow> desired a \<Longrightarrow> within a g"
    and hx: "ultimate x" and independent: "\<not> within y x" and compatible: "compatible x y"
  shows "compatible x y \<and> \<not> ultimate y"
proof -
  have "\<not> ultimate y" by (rule no_independent_last_ends[where ultimate=ultimate and desired=desired and within_good=within and x=x and y=y, OF pursued complete hx independent])
  with compatible show ?thesis by blast
qed

lemma a_unique_natural_principle_fixes_the_formal_aspect_of_each_last_end:
  assumes "\<And>g. ultimate g \<Longrightarrow> natural (aspect g)" "\<And>a b. natural a \<Longrightarrow> natural b \<Longrightarrow> a = b"
  shows "\<forall>x y. ultimate x \<longrightarrow> ultimate y \<longrightarrow> aspect x = aspect y" using assms by blast

lemma a_single_first_principle_of_the_appetible_genus_excludes_two_firsts_for_one_will:
  assumes "\<And>x. ultimate x \<Longrightarrow> first_in x kind" "\<And>k x y. first_in x k \<Longrightarrow> first_in y k \<Longrightarrow> x = y"
  shows "\<forall>x y. ultimate x \<longrightarrow> ultimate y \<longrightarrow> x = y" using assms by blast

lemma different_choices_at_different_times_do_not_require_simultaneous_ultimate_ends:
  "\<exists>ultimate_at :: bool \<Rightarrow> bool \<Rightarrow> bool. ultimate_at False False \<and> ultimate_at True True \<and> \<not> (\<exists>t. ultimate_at t False \<and> ultimate_at t True)"
  by (rule exI[of _ "(=)"]) simp

lemma independent_masters_exclude_two_simultaneously_governing_ends:
  assumes "\<And>g. ultimate g \<Longrightarrow> serves g" "\<And>a b. independent a b \<Longrightarrow> \<not> (serves a \<and> serves b)" "independent x y"
  shows "\<not> (ultimate x \<and> ultimate y)" using assms by blast

lemma the_elimination_of_every_moving_good_conflicts_with_an_actual_desire:
  assumes "\<exists>g. sought g" "\<And>g. sought g \<Longrightarrow> attractive g" "regress \<Longrightarrow> \<forall>g. \<not> attractive g"
  shows "\<not> regress" using assms by blast

lemma secondary_diffusion_inherits_its_measure_from_the_first_good:
  assumes "\<And>a e. produces a e \<Longrightarrow> a = first \<or> receives a first"
    "\<And>a e. produces a e \<Longrightarrow> a = first \<or> receives a first \<Longrightarrow> decreed e"
  shows "\<forall>a e. produces a e \<longrightarrow> decreed e \<and> (a = first \<or> receives a first)" using assms by blast

end
