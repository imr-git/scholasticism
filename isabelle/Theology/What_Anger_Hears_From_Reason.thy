theory What_Anger_Hears_From_Reason
  imports Moral_Anger The_Dog_That_Sees_A_Hare
begin

lemma a_comparison_of_redress_can_be_present_when_its_measure_is_excessive:
  fixes chosen due :: "'a \<Rightarrow> nat"
  assumes passion: "angry p" and redress: "\<forall>x. angry x \<longrightarrow> seeks x"
    and comparison: "\<forall>x. seeks x \<longrightarrow> compares x" and intellect: "\<forall>x. compares x \<longrightarrow> reasons x"
    and excess: "due p < chosen p"
  shows "(compares p \<and> reasons p) \<and> \<not> chosen p \<le> due p \<and> \<not> (\<forall>x. angry x \<longrightarrow> chosen x \<le> due x)"
proof -
  have act: "reasons p" using anger_presupposes_a_comparison[OF passion redress comparison intellect] .
  have pair: "compares p" using comparison[rule_format, OF redress[rule_format, OF passion]] .
  show ?thesis using act pair excess passion by fastforce
qed

lemma hearing_of_an_injury_does_not_imply_a_command_to_give_way_to_anger:
  shows "\<exists>reports commands wills sensitive obeys :: bool \<Rightarrow> bool.
    (\<forall>p. reports p \<and> sensitive p) \<and> (\<forall>p. obeys p \<longleftrightarrow> commands p \<and> wills p \<and> sensitive p) \<and>
    (commands True \<and> wills True \<and> obeys True) \<and>
    (reports False \<and> sensitive False \<and> \<not> commands False \<and> \<not> wills False \<and> \<not> obeys False)"
  apply (rule exI[of _ "\<lambda>p::bool. True"])
  apply (rule exI[of _ "\<lambda>p::bool. p"])
  apply (rule exI[of _ "\<lambda>p::bool. p"])
  apply (rule exI[of _ "\<lambda>p::bool. True"])
  apply (rule exI[of _ "\<lambda>p::bool. p"])
  by simp

lemma a_divinely_directed_animal_can_resemble_rational_motion_inwardly_and_outwardly:
  fixes beast instinct guided principal orders rational seeks foresees inward outward reasons :: "'a \<Rightarrow> bool"
    and instills :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes creature: "beast animal" and gift: "\<And>x. beast x \<Longrightarrow> instills director x" and knows: "foresees director"
    and rule: "\<And>x. instills director x \<Longrightarrow> instinct x" and move: "\<And>x. instinct x \<Longrightarrow> guided x"
    and plan: "\<And>x. principal x \<Longrightarrow> orders x" and intellect: "\<And>x. orders x \<Longrightarrow> rational x"
    and brute: "\<And>x. beast x \<Longrightarrow> \<not> rational x" and anticipation: "\<And>x. foresees x \<Longrightarrow> rational x" and seeking: "seeks animal"
    and likeness: "\<And>x. guided x \<Longrightarrow> inward x \<and> outward x" and appraisal_rule: "\<And>x. reasons x \<Longrightarrow> rational x"
  shows "(instills director animal \<and> animal \<noteq> director) \<and> (inward animal \<and> outward animal) \<and>
    \<not> reasons animal \<and> \<not> (\<forall>x. inward x \<and> outward x \<longrightarrow> reasons x)"
proof -
  have source: "(foresees director \<and> instills director animal) \<and> (guided animal \<and> \<not> principal animal) \<and>
    \<not> foresees animal \<and> animal \<noteq> director"
    using the_foreseeing_director_and_the_animal_which_seeks_food_can_be_distinguished[where animal=animal and director=director and beast=beast and instills=instills and foresees=foresees and instinct=instinct and directed=guided and principal=principal and orders=orders and rational=rational and seeks=seeks, OF creature gift knows rule move plan intellect brute anticipation seeking] .
  have both: "inward animal \<and> outward animal" using source likeness by blast
  have without: "\<not> reasons animal" using appraisal_rule[of animal] brute[OF creature] by blast
  show ?thesis using source both without by blast
qed

datatype judgment_state = IntactAppraisal | ImpededAppraisal | SuspendedAppraisal

fun can_appraise :: "judgment_state \<Rightarrow> bool" where
  "can_appraise IntactAppraisal = True" |
  "can_appraise ImpededAppraisal = True" |
  "can_appraise SuspendedAppraisal = False"

fun can_apply_measure :: "judgment_state \<Rightarrow> bool" where
  "can_apply_measure IntactAppraisal = True" |
  "can_apply_measure ImpededAppraisal = False" |
  "can_apply_measure SuspendedAppraisal = False"

lemma an_impediment_that_preserves_appraisal_and_its_total_loss_have_different_effects:
  assumes needs: "\<And>s. anger s \<Longrightarrow> can_appraise s" and partial: "anger ImpededAppraisal"
  shows "(can_appraise IntactAppraisal \<and> can_apply_measure IntactAppraisal) \<and>
    (anger ImpededAppraisal \<and> can_appraise ImpededAppraisal \<and> \<not> can_apply_measure ImpededAppraisal) \<and>
    \<not> anger SuspendedAppraisal \<and> \<not> (\<forall>s. \<not> can_apply_measure s \<longrightarrow> anger s)"
proof -
  have gone: "\<not> anger SuspendedAppraisal" using needs[of SuspendedAppraisal] by auto
  have counter: "\<not> (\<forall>s. \<not> can_apply_measure s \<longrightarrow> anger s)"
  proof
    assume h: "\<forall>s. \<not> can_apply_measure s \<longrightarrow> anger s"
    have suspended: "\<not> can_apply_measure SuspendedAppraisal" by simp
    have "anger SuspendedAppraisal" using h[rule_format, OF suspended] .
    then show False using gone by contradiction
  qed
  show ?thesis using partial gone counter by simp
qed

lemma responding_to_the_first_sound_can_precede_the_information_needed_to_distinguish_a_friend:
  shows "\<exists>knocks friend :: bool \<Rightarrow> bool. (knocks True = knocks False \<and> friend True \<noteq> friend False) \<and>
    \<not> (\<exists>identify :: bool \<Rightarrow> bool. \<forall>visitor. identify (knocks visitor) = friend visitor)"
  apply (rule exI[of _ "\<lambda>p::bool. True"])
  apply (rule exI[of _ "\<lambda>p::bool. p"])
  by (simp add: all_bool_eq)

lemma two_responses_against_the_same_person_can_propose_different_measures:
  fixes amount :: "'a \<Rightarrow> nat" and against :: "'a \<Rightarrow> 'p"
  assumes same: "against first = against second" and different: "amount first \<noteq> amount second"
  shows "first \<noteq> second \<and> \<not> (\<exists>measure. \<forall>a. amount a = measure (against a))"
proof
  show "first \<noteq> second" using different by auto
  show "\<not> (\<exists>measure. \<forall>a. amount a = measure (against a))"
  proof
    assume "\<exists>measure. \<forall>a. amount a = measure (against a)"
    then obtain measure where eq: "\<And>a. amount a = measure (against a)" by blast
    have "amount first = amount second" using eq[of first] eq[of second] same by metis
    then show False using different by contradiction
  qed
qed


end
