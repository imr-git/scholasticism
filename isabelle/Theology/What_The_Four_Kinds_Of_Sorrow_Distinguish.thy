theory What_The_Four_Kinds_Of_Sorrow_Distinguish
  imports Moral_Sorrow Comparison_Emulation_And_Envy_Disputed
begin

lemma an_added_feature_can_distinguish_animals_while_leaving_the_species_the_same:
  assumes animals: "animal first \<and> animal second" and same: "kind first = kind second" and color: "white first \<and> \<not> white second"
  shows "(\<exists>a b. animal a \<and> animal b \<and> kind a = kind b \<and> white a \<and> \<not> white b) \<and>
    \<not> (\<exists>criterion. \<forall>a. animal a \<longrightarrow> (white a \<longleftrightarrow> criterion (kind a)))"
  using assms by metis

lemma anothers_loss_and_anothers_gain_can_enter_sorrow_through_different_appraisals:
  fixes regardsAsLoss :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
  assumes sympathy: "regardsAsLoss pity injury \<and> othersEvil injury"
    and rivalry: "regardsAsLoss envy benefit \<and> othersGood benefit" and opposition: "\<forall>g. othersGood g \<longrightarrow> \<not> othersEvil g"
  shows "(regardsAsLoss pity injury \<and> othersEvil injury) \<and>
    (regardsAsLoss envy benefit \<and> \<not> othersEvil benefit) \<and> injury \<noteq> benefit"
  using pity_and_envy_apply_sorrow_to_another[where regardsAsLoss=regardsAsLoss and othersEvil=othersEvil and othersGood=othersGood and pity=pity and envy=envy and injury=injury and benefit=benefit, OF sympathy rivalry opposition] sympathy rivalry opposition by blast

lemma failure_to_see_a_refuge_and_the_further_loss_of_outward_action_are_distinct_effects:
  assumes "noRefuge troubled \<and> noRefuge overwhelmed" "\<And>p. noRefuge p \<Longrightarrow> \<not> escapes p"
    "immobilized overwhelmed" "\<And>p. immobilized p \<Longrightarrow> \<not> speaks p" "speaks troubled"
  shows "(\<not> escapes troubled \<and> speaks troubled) \<and> (\<not> escapes overwhelmed \<and> \<not> speaks overwhelmed) \<and>
    \<not> (\<forall>p. noRefuge p \<longrightarrow> immobilized p)"
  using assms by blast

lemma overlap_in_one_person_does_not_identify_the_objects_of_pity_and_envy:
  fixes regardsAsLoss :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes sympathy: "regardsAsLoss person injury \<and> othersEvil injury"
    and rivalry: "regardsAsLoss person benefit \<and> othersGood benefit"
    and opposition: "\<forall>g. othersGood g \<longrightarrow> \<not> othersEvil g" and weight: "burdened person"
    and unable: "immobilized person" and voice: "\<And>p. immobilized p \<Longrightarrow> silent p"
  shows "(\<exists>p. regardsAsLoss p injury \<and> regardsAsLoss p benefit \<and> burdened p \<and> silent p) \<and> injury \<noteq> benefit"
  using anothers_loss_and_anothers_gain_can_enter_sorrow_through_different_appraisals[where regardsAsLoss=regardsAsLoss and pity=person and envy=person and injury=injury and benefit=benefit and othersEvil=othersEvil and othersGood=othersGood, OF sympathy rivalry opposition] weight unable voice by blast

lemma one_standard_of_fittingness_can_have_several_distinct_modes_of_failure:
  "\<exists>(fit::(bool \<times> bool) \<Rightarrow> bool) complete lossOfFirst lossOfSecond.
    (\<forall>x. fit x \<longleftrightarrow> x = complete) \<and> \<not> fit lossOfFirst \<and> \<not> fit lossOfSecond \<and>
    lossOfFirst \<noteq> lossOfSecond \<and> fst lossOfFirst \<noteq> fst complete \<and> snd lossOfSecond \<noteq> snd complete"
  by (rule exI[of _ "\<lambda>x. x = (True,True)"], rule exI[of _ "(True,True)"], rule exI[of _ "(False,True)"], rule exI[of _ "(True,False)"]) simp

lemma grief_over_ones_own_sin_need_not_add_a_fifth_extrinsic_object_of_sorrow:
  fixes sin :: "'g"
  assumes "own sin \<and> evil sin" "\<And>x. own x \<Longrightarrow> evil x \<Longrightarrow> apparentLoss x" "\<And>x. own x \<Longrightarrow> \<not> another x"
  shows "(apparentLoss sin \<and> own sin \<and> evil sin) \<and> \<not> (another sin \<and> evil sin) \<and> \<not> (\<forall>x. apparentLoss x \<longrightarrow> another x)"
  using assms by blast

lemma emulation_and_indignation_can_fall_under_a_broad_heading_without_being_envy_proper:
  assumes aim: "wantsProgress emulation" and goodWill: "\<not> resentsSuccess emulation"
    and formalObject: "\<forall>a. strictEnvy a \<longrightarrow> resentsSuccess a" and occasion: "atAnotherGood emulation"
    and distribution: "atUndeserved indignation" and another: "\<And>a. atUndeserved a \<Longrightarrow> atAnotherGood a"
    and underThisAspect: "\<not> resentsSuccess indignation"
  shows "(atAnotherGood emulation \<and> \<not> strictEnvy emulation) \<and> (atAnotherGood indignation \<and> \<not> strictEnvy indignation) \<and>
    \<not> (\<forall>a. atAnotherGood a \<longrightarrow> strictEnvy a)"
  using emulation_of_a_successful_fellow_student_can_aim_at_growth_without_regretting_the_students_success[where emulation=emulation and wantsProgress=wantsProgress and resentsSuccess=resentsSuccess and strictEnvy=strictEnvy, OF aim goodWill formalObject] occasion distribution another underThisAspect formalObject by blast

datatype sadness_extension = Pity_Profile | Envy_Profile | Anxiety_Profile | Acedia_Profile

fun classify_sorrow :: "bool \<times> bool \<Rightarrow> sadness_extension" where
  "classify_sorrow (True, False) = Pity_Profile"
| "classify_sorrow (True, True) = Envy_Profile"
| "classify_sorrow (False, False) = Anxiety_Profile"
| "classify_sorrow (False, True) = Acedia_Profile"

fun sorrow_profile :: "sadness_extension \<Rightarrow> bool \<times> bool" where
  "sorrow_profile Pity_Profile = (True, False)"
| "sorrow_profile Envy_Profile = (True, True)"
| "sorrow_profile Anxiety_Profile = (False, False)"
| "sorrow_profile Acedia_Profile = (False, True)"

lemma the_four_names_exhaust_the_object_and_effect_profiles_without_duplicating_one:
  "(\<forall>p. sorrow_profile (classify_sorrow p) = p) \<and> (\<forall>e. classify_sorrow (sorrow_profile e) = e) \<and>
    (\<forall>p q. classify_sorrow p = classify_sorrow q \<longrightarrow> p = q)"
proof -
  have r: "\<And>p. sorrow_profile (classify_sorrow p) = p" proof -
    fix p :: "bool \<times> bool"
    obtain a b where pair: "p = (a, b)" by (cases p) auto
    show "sorrow_profile (classify_sorrow p) = p" by (cases a; cases b; simp add: pair)
  qed
  have s: "\<And>e. classify_sorrow (sorrow_profile e) = e" proof -
    fix e
    show "classify_sorrow (sorrow_profile e) = e" by (cases e) simp_all
  qed
  from r s show ?thesis by metis
qed


end
