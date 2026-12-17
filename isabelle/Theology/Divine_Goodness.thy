theory Divine_Goodness
  imports Forms_And_Ends
begin

lemma a_cause_can_give_the_marks_of_created_goodness_without_receiving_a_measure:
  fixes good perfect formed measured ordered :: "'e \<Rightarrow> bool" and causes measured_by :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes hx: "good x" and perf: "\<And>y. good y \<Longrightarrow> perfect y" and form: "\<And>y. perfect y \<Longrightarrow> formed y"
    and measure: "\<And>y. formed y \<Longrightarrow> measured y" and order: "\<And>y. formed y \<Longrightarrow> ordered y"
    and cause: "causes g x" and unmeasured: "\<And>y. \<not> measured_by g y"
  shows "(\<exists>y. causes g y \<and> measured y \<and> formed y \<and> ordered y) \<and> \<not> (\<exists>y. measured_by g y)"
proof -
  have "measured x \<and> formed x \<and> ordered x"
    by (rule the_three_marks_of_perfected_being_apply_to_it_under_the_account_of_goodness[where good=good and perfect=perfect and form=formed and measure=measured and inclination=ordered and x=x], use hx perf form measure order in auto)
  with cause unmeasured show ?thesis by blast
qed

lemma the_beneficence_named_in_lamentations_supplies_a_witness_to_goodness:
  assumes "hopes soul lord \<or> seeks soul lord" "\<And>x. hopes x lord \<or> seeks x lord \<Longrightarrow> good_to lord x"
    "\<And>x y. good_to x y \<Longrightarrow> good x"
  shows "good_to lord soul \<and> good lord" using assms by blast

lemma natural_appetite_for_a_likeness_can_have_an_extrinsic_knower:
  fixes creature :: "'e \<Rightarrow> bool" and acts directs knows :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and completion :: "'e \<Rightarrow> 'f" and likeness :: "'f \<Rightarrow> 'e \<Rightarrow> bool" and knows_end desires :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes first: "\<forall>y. creature y \<longrightarrow> acts g y" and lik: "\<forall>a y. acts a y \<longrightarrow> likeness (completion y) a"
    and app: "\<forall>y. creature y \<longrightarrow> desires y (completion y)" and cx: "creature x"
    and guide: "directs director x \<and> knows_end director (completion x)" and ignorant: "\<not> knows x g"
  shows "(\<exists>f. desires x f \<and> likeness f g) \<and> (\<exists>a. directs a x \<and> knows_end a (completion x)) \<and> \<not> knows x g"
proof -
  have "\<forall>y. creature y \<longrightarrow> (\<exists>f. desires y f \<and> likeness f g)"
    by (rule first_cause_desired_in_its_likeness[where creature=creature and nurtures=acts and god=g and completion=completion and likeness=likeness and desired=desires, OF first lik app])
  with cx guide ignorant show ?thesis by blast
qed

lemma sensing_a_participation_can_fall_short_of_recognizing_its_source:
  assumes "perceives animal f" "likeness f g" "\<And>x. recognizes x g \<Longrightarrow> rational x" "\<not> rational animal"
  shows "(\<exists>v. perceives animal v \<and> likeness v g) \<and> \<not> recognizes animal g" using assms by blast

lemma a_relative_description_can_vary_with_the_knower_at_fixed_intrinsic_state:
  "\<exists>(state :: bool \<Rightarrow> unit) (known_by :: bool \<Rightarrow> unit \<Rightarrow> bool).
    state False = state True \<and> (\<not> (\<exists>k. known_by False k)) \<and> (\<exists>k. known_by True k)"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ "\<lambda>t k. t"]) simp

lemma every_appetite_can_aim_at_a_good_without_every_good_being_sought_by_all:
  "\<exists>(seeks :: bool \<Rightarrow> bool \<Rightarrow> bool) (good :: bool \<Rightarrow> bool).
    (\<forall>a x. seeks a x \<longrightarrow> good x) \<and> (\<forall>x. good x \<longrightarrow> (\<exists>a. seeks a x)) \<and>
    \<not> (\<forall>x. good x \<longrightarrow> (\<forall>a. seeks a x))"
  by (rule exI[of _ "(=)"], rule exI[of _ "\<lambda>_. True"]) auto

lemma comparison_by_causal_excess_requires_no_genus_containing_the_first_good:
  assumes source: "\<forall>y v. creature y \<longrightarrow> has y v \<longrightarrow> communicates g y v"
    and outside: "\<And>k. \<not> in_genus g k"
    and eminence: "\<forall>a y v. communicates a y v \<longrightarrow> \<not> (\<exists>k. in_genus a k \<and> in_genus y k) \<longrightarrow> exceeds a y v"
    and cx: "creature x" "has x f"
  shows "exceeds g x f \<and> \<not> (\<exists>k. in_genus g k \<and> in_genus x k)"
proof -
  have apart: "\<forall>y. creature y \<longrightarrow> \<not> (\<exists>k. in_genus g k \<and> in_genus y k)" using outside by blast
  have "\<forall>y v. creature y \<longrightarrow> has y v \<longrightarrow> exceeds g y v"
    by (rule supreme_good_exceeds_created_modes[where sharesGenus="\<lambda>a b. \<exists>k. in_genus a k \<and> in_genus b k", OF source apart eminence])
  with cx outside show ?thesis by blast
qed

lemma failure_of_discernment_is_compatible_with_augustines_supreme_good:
  assumes "\<And>y. y \<noteq> g \<Longrightarrow> surpasses_mind g y" "\<exists>y. pure y \<and> sees y g" "\<not> sees mind g"
  shows "(\<forall>y. y \<noteq> g \<longrightarrow> surpasses_mind g y) \<and> (\<exists>y. pure y \<and> sees y g \<and> y \<noteq> mind)" using assms by blast

lemma every_sought_created_perfection_is_precontained_in_the_first_cause_eminently:
  assumes first: "\<And>x. creature x \<Longrightarrow> causes g x"
    and comm: "\<And>a x f. causes a x \<Longrightarrow> has x f \<Longrightarrow> same_mode a f \<and> shares_order a x \<or> eminent a f"
    and outside: "\<And>x. creature x \<Longrightarrow> \<not> shares_order g x"
  shows "\<forall>f. sought f \<longrightarrow> (\<exists>x. creature x \<and> has x f) \<longrightarrow> eminent g f \<and> sought f"
proof -
  have "\<forall>x f. creature x \<longrightarrow> has x f \<longrightarrow> eminent g f"
    by (rule the_perfections_of_effects_preexist_eminently_in_a_nongeneric_first_cause[where creature=creature and causes=causes and g=g and has=has and same_mode=same_mode and shares_order=shares_order and eminent=eminent, OF first comm outside])
  then show ?thesis by blast
qed

lemma the_matthean_exclusive_leaves_room_for_a_creatures_received_good:
  assumes being: "subsistent g" and powers: "essential_powers g" and end_self: "own_end g"
    and received: "\<forall>a. a \<noteq> g \<longrightarrow> \<not> subsistent a" and distinct: "x \<noteq> g" and good: "good x"
  shows "good x \<and> \<not> (subsistent x \<and> essential_powers x \<and> own_end x)"
proof -
  have "\<forall>a. (subsistent a \<and> essential_powers a \<and> own_end a) \<longleftrightarrow> a = g"
    by (rule essential_goodness_is_unique[where god=g and subsistentBeing=subsistent and essentialPowers=essential_powers and ownEnd=own_end, OF being powers end_self received])
  with distinct good show ?thesis by blast
qed

lemma actual_indivision_can_coexist_with_potential_division_and_an_unreached_end:
  assumes "\<And>y. one y \<longleftrightarrow> \<not> divided y" "\<not> divided x" "divisible x" "due x f" "\<not> attained x f"
  shows "one x \<and> divisible x \<and> \<not> (\<forall>v. due x v \<longrightarrow> attained x v)" using assms by blast

lemma desiring_ones_own_received_act_cannot_establish_identity_with_essence:
  assumes "desires x act" "receives x act" "\<And>f. receives x f \<Longrightarrow> f \<noteq> essence"
  shows "(\<exists>f. desires x f \<and> receives x f) \<and> act \<noteq> essence" using assms by blast

lemma a_form_can_denominate_its_subject_without_needing_a_second_form:
  "\<exists>(by_form :: bool \<Rightarrow> bool \<Rightarrow> bool) f. (\<exists>x. by_form x f) \<and> \<not> (\<exists>h. by_form f h)"
  using formal_denomination_can_terminate_without_an_infinite_sequence_of_bearers by blast

lemma boethian_participation_gives_goodness_with_a_received_ground:
  assumes "\<And>x. x \<noteq> g \<Longrightarrow> \<exists>f. participates x f" "\<And>x f. participates x f \<Longrightarrow> good x"
    "\<And>x f. participates x f \<Longrightarrow> \<not> essential x"
  shows "\<forall>x. x \<noteq> g \<longrightarrow> good x \<and> \<not> essential x" using assms by blast

lemma a_fire_with_its_operative_qualities_can_still_be_on_the_way_to_its_rest:
  "\<exists>(formed :: bool \<Rightarrow> bool) (operative :: bool \<Rightarrow> bool) (at_rest :: bool \<Rightarrow> bool).
    (\<forall>t. formed t \<and> operative t) \<and> \<not> at_rest False \<and> at_rest True"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ id]) simp

lemma distinct_bearers_can_have_distinct_intrinsic_goods_from_one_exemplar_agent_and_end:
  fixes creature :: "'e \<Rightarrow> bool" and form :: "'e \<Rightarrow> 'f"
    and exemplifies from_agent toward inherent :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes source: "\<forall>x. creature x \<longrightarrow> exemplifies (form x) g \<and> from_agent (form x) g \<and> toward (form x) g"
    and intrinsic: "\<forall>x. creature x \<longrightarrow> inherent (form x) x"
    and unique: "\<And>f x y. inherent f x \<Longrightarrow> inherent f y \<Longrightarrow> x = y"
    and creatures: "creature a" "creature b" and distinct: "a \<noteq> b"
  shows "\<exists>f h. f \<noteq> h \<and> inherent f a \<and> inherent h b \<and>
    (exemplifies f g \<and> from_agent f g \<and> toward f g) \<and> (exemplifies h g \<and> from_agent h g \<and> toward h g)"
proof -
  have all: "\<forall>x. creature x \<longrightarrow> (\<exists>f. inherent f x \<and> exemplifies f g \<and> from_agent f g \<and> toward f g)"
    by (rule one_source_many_intrinsic_goods[where creature=creature and form=form and god=g and exemplifies=exemplifies and fromAgent=from_agent and toward=toward and inherent=inherent, OF source intrinsic])
  obtain f where f: "inherent f a" "exemplifies f g \<and> from_agent f g \<and> toward f g" using all creatures by blast
  obtain h where h: "inherent h b" "exemplifies h g \<and> from_agent h g \<and> toward h g" using all creatures by blast
  have "f \<noteq> h" using unique[of f a b] distinct f h by blast
  with f h show ?thesis by blast
qed

lemma a_creatures_proper_act_and_formal_good_can_depend_on_another:
  assumes "inheres esse x \<and> inheres bonum x" "from_source esse g \<and> from_source bonum g" "g \<noteq> x"
  shows "(\<exists>f. inheres f x \<and> from_source f g) \<and> \<not> (\<forall>f a. inheres f x \<longrightarrow> from_source f a \<longrightarrow> a = x)"
  using assms by blast

lemma a_relative_denomination_can_have_an_external_measure_and_an_absolute_one_an_inherent_form:
  "\<exists>(located_by :: bool \<Rightarrow> bool \<Rightarrow> bool) (formed_by :: bool \<Rightarrow> bool \<Rightarrow> bool) x.
    (\<exists>p. located_by x p \<and> p \<noteq> x) \<and> (\<exists>f. formed_by x f) \<and> (\<forall>f. formed_by x f \<longrightarrow> \<not> located_by x f)"
  by (rule exI[of _ "(\<noteq>)"], rule exI[of _ "(=)"], rule exI[of _ True]) (simp add: ex_bool_eq)

lemma a_universal_exemplar_of_goodness_does_not_entail_a_separate_human_or_equine_species:
  "\<exists>(imitates :: bool \<Rightarrow> unit \<Rightarrow> bool) (separate_species :: bool \<Rightarrow> unit \<Rightarrow> bool).
    (\<exists>g. \<forall>k. imitates k g) \<and> (\<forall>k. \<not> (\<exists>f. separate_species k f))"
  by (rule exI[of _ "\<lambda>_ _. True"], rule exI[of _ "\<lambda>_ _. False"]) simp

lemma attending_to_goodness_alone_can_preserve_one_exemplar_for_distinct_forms:
  "\<exists>(considers :: bool \<Rightarrow> unit) a b. a \<noteq> b \<and> considers a = considers b"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ True], rule exI[of _ False]) simp

lemma a_received_likeness_directed_to_the_first_good_retains_its_own_formal_role:
  fixes inheres depends_on toward :: "'e \<Rightarrow> 'e \<Rightarrow> bool" and good :: "'e \<Rightarrow> bool"
  assumes "inheres f x" "depends_on f g" "toward x g" "\<And>a. \<not> depends_on a a" "\<And>a y. inheres a y \<Longrightarrow> good y"
  shows "good x \<and> toward x g \<and> (\<exists>h. h \<noteq> g \<and> inheres h x \<and> depends_on h g)"
proof -
  have "f \<noteq> g" using assms(2,4) by auto
  with assms(1,2,3,5) show ?thesis by blast
qed

end
