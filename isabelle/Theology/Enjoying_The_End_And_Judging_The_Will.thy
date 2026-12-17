theory Enjoying_The_End_And_Judging_The_Will
  imports Moral_Delight_Value Moral_Attainment Moral_Conditions Perceiving_The_Good_Already_Possessed
begin

lemma joy_in_learning_and_joy_in_contemplating_a_known_truth_need_not_be_the_same_kind_of_change:
  fixes contemplates known pleasant learns :: "'a \<Rightarrow> bool"
  assumes lesson: "learns pupil \<and> pleasant pupil" and vision: "contemplates thinker" and possession: "known thinker"
    and joy: "\<forall>a. contemplates a \<longrightarrow> pleasant a" and novelty: "\<forall>a. learns a \<longrightarrow> \<not> known a"
  shows "(\<exists>a. learns a \<and> pleasant a) \<and> (\<exists>a. pleasant a \<and> \<not> learns a) \<and> \<not> (\<forall>a. pleasant a \<longrightarrow> learns a)"
proof -
  have counter: "\<not> (\<forall>a. pleasant a \<longrightarrow> learns a)"
    by (rule delight_in_attained_knowledge_is_no_generation[where a=thinker and contemplating=contemplates and alreadyKnown=known and delight=pleasant and learning=learns, OF vision possession joy novelty])
  from counter lesson show ?thesis by blast
qed

lemma the_psalms_joy_in_beholding_god_can_belong_to_created_fulfillment:
  fixes created inheres :: "'g \<Rightarrow> bool" and happy possesses rests delights :: "'p \<Rightarrow> bool"
  assumes target: "object = god" and uncreated: "\<not> created god" and acquired: "inheres attainment"
    and creaturely: "\<forall>g. inheres g \<longrightarrow> created g" and blessed: "happy person"
    and vision: "\<forall>p. happy p \<longrightarrow> possesses p" and repose: "\<forall>p. possesses p \<longrightarrow> rests p"
    and joy: "\<forall>p. rests p \<longrightarrow> delights p"
  shows "(\<not> created object \<and> created attainment \<and> object \<noteq> attainment) \<and> (happy person \<and> delights person)"
proof -
  have ends: "\<not> created object \<and> created attainment \<and> object \<noteq> attainment"
    by (rule uncreated_object_created_attainment[where created=created and inheres=inheres and god=god and object=object and attainment=attainment, OF target uncreated acquired creaturely])
  have pleased: "delights person" by (rule delight_accompanies_happiness[OF vision repose joy blessed])
  from ends blessed pleased show ?thesis by blast
qed

lemma a_delight_that_accompanies_the_exercise_of_virtue_need_not_be_an_external_addition:
  "\<exists>(enjoyed::bool \<Rightarrow> bool) virtuous independent. (\<exists>a. enjoyed a \<and> virtuous a \<and> \<not> independent a) \<and>
    (\<exists>a. enjoyed a \<and> \<not> virtuous a) \<and> \<not> (\<forall>a. enjoyed a \<longrightarrow> independent a)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ Not]) (simp add: all_bool_eq ex_bool_eq)

lemma perfect_rest_in_the_best_can_distinguish_one_delight_within_a_genus_containing_bad_pleasures:
  assumes "delight final \<and> restInBest final" "delight lesser \<and> \<not> good lesser"
    "\<And>a. restInBest a \<Longrightarrow> highest a" "\<And>a. highest a \<Longrightarrow> good a"
  shows "(\<exists>a. delight a \<and> highest a) \<and> \<not> (\<forall>a. delight a \<longrightarrow> highest a) \<and> \<not> (\<forall>a. delight a \<longrightarrow> good a)"
  using assms by blast

lemma two_people_at_the_same_meal_can_be_distinguished_by_the_end_in_which_the_will_rests:
  fixes likesFood right seeksFitting :: "'p \<Rightarrow> bool"
  assumes taste: "likesFood first \<and> likesFood second" and choice: "seeksFitting first \<and> \<not> seeksFitting second"
    and criterion: "\<And>p. right p = seeksFitting p"
  shows "(right first \<and> \<not> right second) \<and> \<not> (\<forall>p. likesFood p \<longrightarrow> right p)"
proof -
  have moral: "right first \<and> \<not> right second" using choice criterion by blast
  have common: "likesFood first \<and> right first \<and> \<not> (\<forall>p. likesFood p \<longrightarrow> right p)"
    by (rule sensible_pleasure_does_not_discriminate_virtue[where good=first and bad=second, OF taste moral])
  from moral common show ?thesis by blast
qed

lemma earlier_in_pursuit_and_prior_as_an_end_can_order_desire_and_delight_in_reverse:
  "\<exists>(earlier::bool \<Rightarrow> bool \<Rightarrow> bool) governs. earlier False True \<and> governs True False \<and>
    \<not> earlier True False \<and> \<not> governs False True"
  by (rule exI[of _ "\<lambda>x y. \<not> x \<and> y"], rule exI[of _ "\<lambda>x y. x \<and> \<not> y"]) simp

lemma one_uniform_rule_of_rest_can_classify_two_wills_differently:
  assumes "\<And>p. goodWill p = trueGood (endOf p)" "trueGood (endOf first)" "\<not> trueGood (endOf second)"
  shows "(goodWill first \<and> \<not> goodWill second) \<and> endOf first \<noteq> endOf second"
  using assms by auto

lemma an_act_can_produce_its_delight_while_its_full_goodness_requires_a_fitting_delight:
  assumes operation: "produces act joy" and repose: "completes joy act" and asym: "\<And>a b. produces a b \<Longrightarrow> \<not> produces b a"
    and finality: "\<And>p a. completes p a \<Longrightarrow> fullyGood a \<Longrightarrow> fitting p"
  shows "(act \<noteq> joy \<and> \<not> produces joy act) \<and> (\<not> fitting joy \<longrightarrow> \<not> fullyGood act)"
proof -
  have relations: "act \<noteq> joy \<and> completes joy act \<and> \<not> produces joy act"
    by (rule an_operation_can_cause_delight_and_be_perfected_by_it_without_identity_or_reversed_causation[where activity=act and pleasure=joy and causes=produces and completes=completes, OF operation repose asym])
  from relations finality show ?thesis by blast
qed

lemma consideration_of_pleasure_by_the_political_philosopher_leaves_open_its_status_as_the_ultimate_end:
  "\<exists>(standard::bool \<Rightarrow> bool) ultimate. standard False \<and> \<not> ultimate False \<and> ultimate True \<and> \<not> (\<forall>x. standard x \<longrightarrow> ultimate x)"
  by (rule exI[of _ Not], rule exI[of _ id]) (simp add: all_bool_eq ex_bool_eq)

lemma a_maximum_among_human_goods_and_the_absolute_maximum_impose_different_bounds:
  assumes relative: "\<And>g. human g \<Longrightarrow> \<not> better g attainment" and higher: "better divine attainment"
    and absolute: "\<And>g. \<not> better g divine"
  shows "\<not> human divine \<and> \<not> (\<forall>g. \<not> better g attainment) \<and> (\<forall>candidate. \<not> better candidate divine)"
  using assms by blast

lemma no_human_fulfillment_can_surpass_perfect_fruition_under_a_rank_order_inherited_from_its_object:
  assumes attained: "human fruition \<and> perfect fruition \<and> objectOf fruition = god"
    and delight: "\<And>a. perfect a \<Longrightarrow> objectOf a = god \<Longrightarrow> pleasure a"
    and transfer: "\<And>a b. human a \<Longrightarrow> perfect b \<Longrightarrow> surpasses a b \<Longrightarrow> betterGood (objectOf a) (objectOf b)"
    and supremacy: "\<And>g. \<not> betterGood g god"
  shows "\<exists>a. human a \<and> pleasure a \<and> (\<forall>b. human b \<longrightarrow> \<not> surpasses b a)"
proof (intro exI[of _ fruition] conjI)
  show "human fruition" using attained by blast
  show "pleasure fruition" using attained delight by blast
  show "\<forall>b. human b \<longrightarrow> \<not> surpasses b fruition" using attained transfer supremacy by metis
qed

end
