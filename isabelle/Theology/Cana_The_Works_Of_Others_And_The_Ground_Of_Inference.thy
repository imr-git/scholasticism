theory Cana_The_Works_Of_Others_And_The_Ground_Of_Inference
  imports Moral_Justification Miracles_As_Signs_And_The_Scope_Of_Created_Power
begin

lemma an_authentic_earlier_childhood_sign_would_contradict_a_strict_first_sign_at_cana:
  fixes childhood cana :: "'e"
    and earlier :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and sign firstSign :: "'e \<Rightarrow> bool"
  assumes "sign childhood"
    "earlier childhood cana"
    "\<forall> x y. firstSign y \<longrightarrow> earlier x y \<longrightarrow> \<not> sign x"
  shows "\<not> firstSign cana"
  using assms by blast

lemma johns_statement_of_the_baptists_manifesting_office_counts_against_a_public_series_of_prior_infant_signs_on_chrysostoms_assumption:
  fixes christ :: "'p"
    and priorPublicSigns needsIdentification :: "'p \<Rightarrow> bool"
  assumes "needsIdentification christ"
    "\<forall> p. priorPublicSigns p \<longrightarrow> \<not> needsIdentification p"
  shows "\<not> priorPublicSigns christ"
  using assms by blast

lemma divine_power_present_from_conception_implies_signs_in_infancy_only_if_possession_and_exercise_are_simultaneous:
  fixes first :: "'t"
    and hasPower exercisesInSigns :: "'t \<Rightarrow> bool"
  assumes "hasPower first"
    "\<forall> t. hasPower t \<longrightarrow> exercisesInSigns t"
  shows "exercisesInSigns first"
  using assms by blast

lemma a_period_of_ordinary_human_growth_can_support_faith_in_the_incarnation_while_the_power_for_signs_is_already_present:
  fixes early mature :: "'t"
    and grows displaysHumanity teaches hasPower publicSigns :: "'t \<Rightarrow> bool"
  assumes "grows early \<and> \<not> teaches early"
    "\<forall> t. grows t \<longrightarrow> displaysHumanity t"
    "teaches mature"
    "hasPower early"
    "\<forall> t. publicSigns t \<longrightarrow> teaches t"
  shows "(displaysHumanity early \<and> teaches mature) \<and> (hasPower early \<and> \<not> publicSigns early)"
proof -
  have growth: "(displaysHumanity early \<and> teaches mature) \<and> \<not> (\<forall> t. displaysHumanity t \<longrightarrow> teaches t)" by (rule an_ordinary_interval_of_bodily_growth_can_itself_serve_the_evidence_for_true_humanity[where early=early and mature=mature and grows=grows and displaysHumanity=displaysHumanity and publiclyTeaches=teaches, OF assms(1-3)])
  from growth assms(1,4,5) show ?thesis by blast
qed

lemma a_miracle_in_peters_call_proves_no_universal_requirement_of_prior_signs_without_a_rule_covering_every_call:
  fixes peter earlierDisciple :: "'p"
    and follows seesSign :: "'p \<Rightarrow> bool"
  assumes "follows peter \<and> seesSign peter"
    "follows earlierDisciple"
    "\<forall> p. follows p \<longrightarrow> seesSign p"
  shows "seesSign peter \<and> seesSign earlierDisciple"
  using assms by blast

lemma belief_after_cana_can_deepen_existing_faith_without_marking_its_first_instant:
  fixes prior later :: "nat"
  assumes "0 < prior"
    "prior < later"
  shows "0 < later \<and> prior \<noteq> 0"
  using assms by arith

lemma johns_description_of_cana_as_the_beginning_of_signs_excludes_an_earlier_sign_in_the_same_series:
  fixes cana :: "'e"
    and signOfSeries :: "'e \<Rightarrow> bool"
    and earlier :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "signOfSeries cana"
    "\<forall> e. earlier e cana \<longrightarrow> \<not> signOfSeries e"
  shows "signOfSeries cana \<and> \<not> (\<exists> e. earlier e cana \<and> signOfSeries e)"
  using assms by blast

lemma a_work_of_the_same_visible_kind_in_a_prophet_defeats_uniqueness_of_its_outward_kind:
  fixes christ prophet :: "'p"
    and kind :: "'k"
    and works :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "works christ kind \<and> works prophet kind"
    "prophet \<noteq> christ"
  shows "(works christ kind \<and> works prophet kind) \<and> \<not> (\<forall> p. works p kind \<longrightarrow> p = christ)"
  using assms by blast

lemma outward_resemblance_to_a_prophetic_sign_leaves_room_for_a_difference_in_the_authority_by_which_it_is_performed:
  fixes christ prophet :: "'p"
    and kind :: "'k"
    and works ownsPower :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "works christ kind \<and> works prophet kind"
    "ownsPower christ kind \<and> \<not> ownsPower prophet kind"
  shows "(works prophet kind \<and> \<not> ownsPower prophet kind) \<and> \<not> (\<forall> p q k. works p k \<longrightarrow> works q k \<longrightarrow> (ownsPower p k \<longleftrightarrow> ownsPower q k))"
  using assms by blast

lemma greater_effects_in_believers_would_outrank_christs_power_only_if_greater_effects_were_independent_of_his_agency:
  fixes believer christ :: "'p"
    and greaterEffect independentPower :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "greaterEffect believer christ"
    "\<forall> p q. greaterEffect p q \<longrightarrow> independentPower p q"
  shows "independentPower believer christ"
  using assms by blast

lemma justifying_a_sinner_can_show_greater_mercy_without_demanding_a_greater_degree_of_divine_power:
  fixes restoration creation :: "'g"
    and exceedsDesert greaterMercy :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and rankPower :: "'g \<Rightarrow> nat"
  assumes "exceedsDesert restoration creation"
    "\<forall> x y. exceedsDesert x y \<longrightarrow> greaterMercy x y"
    "rankPower restoration = rankPower creation"
  shows "(greaterMercy restoration creation \<and> rankPower restoration = rankPower creation) \<and> \<not> (\<forall> x y. greaterMercy x y \<longrightarrow> rankPower y < rankPower x)"
proof -
  have giftOrder: "greaterMercy restoration creation" by (rule the_measure_of_mercy_depends_on_the_gift_relative_to_the_recipient[where exceedsDesert=exceedsDesert and greaterMercy=greaterMercy and justification=restoration and glorification=creation, OF assms(1,2)])
  have limit: "\<not> (\<forall> x y. greaterMercy x y \<longrightarrow> rankPower y < rankPower x)"
  proof
    assume universal: "\<forall> x y. greaterMercy x y \<longrightarrow> rankPower y < rankPower x"
    have "rankPower creation < rankPower restoration" by (rule universal[rule_format, OF giftOrder])
    with assms(3) show False by simp
  qed
  from giftOrder assms(3) limit show ?thesis by blast
qed

lemma a_single_particular_work_does_not_establish_universal_power_on_the_basis_of_an_unrestricted_generalization:
  fixes first other :: "'p"
    and sign further :: "'e"
    and canDo :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "canDo first sign \<and> canDo other sign"
    "canDo first further \<and> \<not> canDo other further"
  shows "\<not> (\<forall> p q e. canDo p e \<longrightarrow> canDo q e \<longrightarrow> (\<forall> f. canDo p f \<longleftrightarrow> canDo q f))"
  using assms by blast

lemma one_proper_work_can_identify_the_kind_of_agent_under_an_exclusivity_principle_without_enumerating_every_effect:
  fixes christ :: "'p"
    and work :: "'e"
    and own :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and merelyCreated divine :: "'p \<Rightarrow> bool"
    and within strict :: "'e \<Rightarrow> bool"
  assumes "own christ work"
    "strict work"
    "\<forall> p e. merelyCreated p \<longrightarrow> own p e \<longrightarrow> within e"
    "\<forall> e. strict e \<longrightarrow> \<not> within e"
    "merelyCreated christ \<or> divine christ"
  shows "divine christ"
proof -
  have ruledOut: "\<not> merelyCreated christ"
  proof
    assume created: "merelyCreated christ"
    have "\<not> own christ work" by (rule a_work_beyond_the_created_order_cannot_be_produced_by_a_creatures_own_power_under_the_definition_of_miracle[where creatureAgent=christ and wonder=work and own=own and created=merelyCreated and within=within and strict=strict, OF created assms(3,4,2)])
    with assms(1) show False by contradiction
  qed
  with assms(5) show ?thesis by blast
qed

lemma john_ascribes_a_testimonial_role_to_the_works_received_from_the_father:
  fixes work :: "'w"
    and givenByFather testifies :: "'w \<Rightarrow> bool"
  assumes "givenByFather work \<and> testifies work"
  shows "\<exists> w. givenByFather w \<and> testifies w"
  using assms by blast

end
