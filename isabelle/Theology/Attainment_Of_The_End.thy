theory Attainment_Of_The_End
  imports Order_Of_Ends
begin

lemma play_can_serve_the_players_completion_without_an_external_product:
  assumes "\<exists>g. gives play g \<and> (enjoyment g \<or> rest g)" "\<And>g. enjoyment g \<or> rest g \<Longrightarrow> within_good g ultimate" "\<not> makes_product play"
  shows "(\<exists>g. gives play g \<and> within_good g ultimate) \<and> \<not> makes_product play" using assms by blast

lemma a_science_can_be_sought_for_itself_and_belong_to_a_more_complete_good:
  assumes "for_itself science" "within_good science ultimate" "desired further" "\<And>x. desired x \<Longrightarrow> within_good x ultimate"
    "\<not> within_good further science"
  shows "for_itself science \<and> within_good science ultimate \<and> science \<noteq> ultimate" using assms by auto

lemma the_force_of_a_first_intention_can_continue_without_renewed_attention:
  fixes directed attends :: "nat \<Rightarrow> 'g \<Rightarrow> bool"
  assumes initial: "directed 0 ultimate" and step: "\<And>n. directed n ultimate \<Longrightarrow> directed (Suc n) ultimate"
    and distraction: "\<exists>n. \<not> attends n ultimate"
  shows "(\<forall>n. directed n ultimate) \<and> (\<exists>n. directed n ultimate \<and> \<not> attends n ultimate)"
proof -
  have "\<And>n. directed n ultimate" by (induct_tac n) (auto intro: initial step)
  with distraction show ?thesis by blast
qed

lemma augustines_distinction_includes_the_end_itself_in_the_scope_of_desire:
  assumes "\<And>x. desired x \<Longrightarrow> x \<noteq> ultimate \<Longrightarrow> for_sake x ultimate" "for_sake ultimate ultimate"
  shows "\<forall>x. desired x \<longrightarrow> for_sake x ultimate" using assms by metis

lemma the_perfection_and_mover_arguments_both_reach_the_end:
  fixes desired incipient moves :: "'g \<Rightarrow> bool" and for_sake depends :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes goods: "\<And>x. desired x \<Longrightarrow> x = ultimate \<or> incipient x" and culmination: "\<And>x. incipient x \<Longrightarrow> for_sake x ultimate"
    and itself: "for_sake ultimate ultimate" and secondary: "\<And>x. moves x \<Longrightarrow> x \<noteq> ultimate \<Longrightarrow> depends x ultimate"
    and direction: "\<And>x. depends x ultimate \<Longrightarrow> for_sake x ultimate"
  shows "(\<forall>x. desired x \<longrightarrow> for_sake x ultimate) \<and> (\<forall>x. moves x \<longrightarrow> for_sake x ultimate)"
proof
  show "\<forall>x. desired x \<longrightarrow> for_sake x ultimate"
    by (intro allI impI, rule every_desire_for_last_end[where desired=desired and incipient=incipient and last_good=ultimate and for_sake=for_sake, OF goods culmination itself], assumption)
  show "\<forall>x. moves x \<longrightarrow> for_sake x ultimate" using secondary direction itself by metis
qed

lemma an_erroneous_choice_can_preserve_the_aim_at_fulfilment:
  assumes "takes_as_complete p (chosen p)" "fulfils real_good" "\<not> fulfils (chosen p)"
  shows "(\<exists>x. takes_as_complete p x) \<and> chosen p \<noteq> real_good \<and> \<not> fulfils (chosen p)" using assms by auto

lemma agreement_in_aim_can_accompany_distinct_ways_of_life:
  fixes chosen :: "'p \<Rightarrow> 'g" and aspect :: "'p \<Rightarrow> 'g \<Rightarrow> 'a" and life :: "'p \<Rightarrow> 'l"
  assumes shared: "\<And>x. aspect x (chosen x) = complete" and rich: "chosen p = wealth" and enjoys: "chosen q = pleasure"
    and different: "wealth \<noteq> pleasure" and policy: "\<And>x y. life x = life y \<Longrightarrow> chosen x = chosen y"
  shows "aspect p (chosen p) = aspect q (chosen q) \<and> life p \<noteq> life q"
proof -
  have "aspect p (chosen p) = aspect q (chosen q) \<and> chosen p \<noteq> chosen q"
    by (rule common_aspect_different_objects[where as_chosen=aspect and chosen=chosen and fullness=complete and rich=p and pleasure_seeker=q and wealth=wealth and pleasure=pleasure, OF shared rich enjoys different])
  with policy show ?thesis by blast
qed

lemma distinct_agents_can_perform_singular_acts_from_one_natural_principle:
  assumes "agent a \<noteq> agent b" "nature (agent a) = human" "nature (agent b) = human"
  shows "a \<noteq> b \<and> nature (agent a) = nature (agent b)" using assms by auto

lemma universal_desire_for_happiness_is_consistent_with_incompatible_identifications:
  "\<exists>(identified :: bool \<Rightarrow> bool) (as_happiness :: bool \<Rightarrow> bool \<Rightarrow> bool). (\<forall>p. as_happiness p (identified p)) \<and> identified False \<noteq> identified True"
  by (rule exI[of _ id], rule exI[of _ "(=)"]) simp

lemma fixed_preferences_allow_opposite_rankings_until_a_standard_of_disposition_is_given:
  "\<exists>(chosen :: bool \<Rightarrow> bool) (preferred_one :: bool \<Rightarrow> bool) (preferred_two :: bool \<Rightarrow> bool).
    chosen False \<noteq> chosen True \<and> preferred_one (chosen False) \<and> \<not> preferred_two (chosen False) \<and>
    preferred_two (chosen True) \<and> \<not> preferred_one (chosen True)"
  by (rule exI[of _ id], rule exI[of _ Not], rule exI[of _ id]) simp

lemma a_well_disposed_appetite_selects_the_best_under_the_calibration_premise:
  assumes "\<And>x g. well_disposed x \<Longrightarrow> \<not> better g (chosen x)" "well_disposed p"
  shows "\<not> (\<exists>g. better g (chosen p))" using assms by blast

lemma a_common_first_principle_gives_a_common_end_under_the_correspondence_premise:
  assumes "\<And>b. source b = g" "\<And>b. goal b = source b"
  shows "\<forall>a b. goal a = goal b" using assms by simp

lemma universal_return_and_exclusive_fruition_can_have_one_object:
  assumes "\<And>x. goal x = g" "\<And>x y. enjoys_for_itself x y \<Longrightarrow> y = g"
  shows "\<forall>x y. enjoys_for_itself x y \<longrightarrow> y = goal x" using assms by auto

lemma sharing_the_object_of_finality_does_not_confer_rational_fruition:
  fixes last_object :: "'b \<Rightarrow> 'g" and rational knows_and_loves :: "'b \<Rightarrow> bool"
  assumes creation: "\<And>b. last_object b = g" and mode: "\<And>b. knows_and_loves b \<Longrightarrow> rational b"
    and reaches: "knows_and_loves human" and irrational: "\<not> rational other"
  shows "knows_and_loves human \<and> (\<exists>b. last_object b = last_object human \<and> \<not> knows_and_loves b)"
proof -
  have "last_object human = last_object other \<and> knows_and_loves human \<and> \<not> knows_and_loves other"
    by (rule common_object_distinct_attainment[where last_object=last_object and god=g and knows_and_loves=knows_and_loves and rational=rational and human=human and other=other, OF creation mode reaches irrational])
  then show ?thesis by metis
qed

lemma the_thing_sought_can_be_constant_while_its_attainment_varies:
  "\<exists>(object_of :: bool \<Rightarrow> unit) (attains :: bool \<Rightarrow> unit \<Rightarrow> bool). object_of False = object_of True \<and> \<not> attains False (object_of False) \<and> attains True (object_of True)"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ "\<lambda>t _. t"]) simp

lemma a_nonrational_creature_can_participate_by_likeness_without_intellectual_fruition:
  assumes "created x" "\<And>b. created b \<Longrightarrow> likeness (completion b) g" "\<And>b. fruition b \<Longrightarrow> rational b" "\<not> rational x"
  shows "(\<exists>f. likeness f g) \<and> \<not> fruition x" using assms by blast

end
