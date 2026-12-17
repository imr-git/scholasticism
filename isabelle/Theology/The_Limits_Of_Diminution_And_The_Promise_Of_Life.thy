theory The_Limits_Of_Diminution_And_The_Promise_Of_Life
  imports Aquinas_Perfection Aquinas_AdamsConditionalPreservationAndTheHealthOfTheRisenBody Aquinas_TheCorruptionOfACompositeAndTheContinuedLifeOfItsForm The_Stone_The_Lyre_Player_And_The_Moved_Mover Material_Corruptibility_And_The_Good_Conserved_By_Nature
begin

lemma an_equal_number_of_acts_can_dispose_in_opposite_directions_while_the_actor_remains_the_same:
  fixes n :: nat assumes "0 < n"
  shows "effects_of_practice (replicate n True) \<noteq> effects_of_practice (replicate n False)"
  using equal_numbers_of_well_and_ill_executed_practices_can_form_different_dispositions[of n] assms by auto

lemma in_repeated_halving_the_total_removed_and_the_positive_remainder_account_for_the_whole_at_every_finite_stage:
  fixes n :: nat
  shows "((2::nat)^n - 1) + 1 = 2^n \<and> 2^n - 1 < (2::nat)^n \<and> (2^(n+1)-1) = (2::nat)*(2^n-1)+1"
proof -
  have h: "0 < (2::nat)^n" using a_finite_store_can_be_exhausted_by_equal_units_while_the_denominator_of_the_dyadic_remainder_grows_at_every_finite_step[of "0" n] by blast
  have eq: "(2::nat)^(n+1) = 2^n * 2" by simp
  from h eq show ?thesis by arith
qed

lemma the_four_derivations_from_lost_original_order_can_hold_before_any_further_personal_act_has_intensified_the_disorders:
  fixes child actor :: "'p"
    and lacksJustice losesOrder ignorance malice weakness desire actual :: "'p \<Rightarrow> bool"
    and moreDull harderWill moreDifficult strongerDesire :: "'p \<Rightarrow> bool"
  assumes "lacksJustice child"
    "\<forall> p. lacksJustice p \<longrightarrow> losesOrder p"
    "\<forall> p. losesOrder p \<longrightarrow> ignorance p"
    "\<forall> p. losesOrder p \<longrightarrow> malice p"
    "\<forall> p. losesOrder p \<longrightarrow> weakness p"
    "\<forall> p. losesOrder p \<longrightarrow> desire p"
    "\<not> actual child \<and> actual actor"
    "\<forall> p. actual p \<longrightarrow> moreDull p \<and> harderWill p \<and> moreDifficult p \<and> strongerDesire p"
  shows "(ignorance child \<and> malice child \<and> weakness child \<and> desire child \<and> \<not> actual child) \<and> (moreDull actor \<and> harderWill actor \<and> moreDifficult actor \<and> strongerDesire actor) \<and> \<not> (\<forall> p. ignorance p \<and> malice p \<and> weakness p \<and> desire p \<longrightarrow> actual p)"
proof -
  note h = the_loss_of_original_justice_explains_four_distinct_descriptions_through_the_four_powers_ordered_to_truth_good_difficulty_and_measured_pleasure[where person=child and lacksJustice=lacksJustice and losesOrder=losesOrder and ignorance=ignorance and malice=malice and weakness=weakness and desire=desire, OF assms(1-6)]
  from h assms(7,8) show ?thesis by blast
qed

lemma the_two_genesis_notices_of_a_heart_inclined_to_evil_do_not_make_every_notice_a_prediction_of_another_flood:
  fixes before after :: "'o"
    and namesEvilTendency announcesFlood promiseAgainstRepetition :: "'o \<Rightarrow> bool"
  assumes "namesEvilTendency before \<and> namesEvilTendency after"
    "announcesFlood before"
    "promiseAgainstRepetition after"
    "\<forall> scene. promiseAgainstRepetition scene \<longrightarrow> \<not> announcesFlood scene"
  shows "(namesEvilTendency before \<and> announcesFlood before) \<and> (namesEvilTendency after \<and> \<not> announcesFlood after) \<and> \<not> (\<forall> scene. namesEvilTendency scene \<longrightarrow> announcesFlood scene)"
  using assms by blast

lemma a_disordered_act_can_lack_its_due_measure_even_while_the_goodness_of_the_acting_subject_requires_its_own_measure_form_and_order:
  fixes person action :: "'b"
    and good complete form measure order :: "'b \<Rightarrow> bool"
  assumes "good person"
    "\<forall> x. good x \<longrightarrow> complete x"
    "\<forall> x. complete x \<longrightarrow> form x"
    "\<forall> x. form x \<longrightarrow> measure x"
    "\<forall> x. form x \<longrightarrow> order x"
    "\<not> order action"
  shows "(measure person \<and> form person \<and> order person) \<and> \<not> good action \<and> person \<noteq> action"
proof -
  note levels = mode_species_and_order[where good=good and complete=complete and form=form and measure=measure and inclination=order, OF assms(2-5)]
  from levels assms(1,6) show ?thesis by metis
qed

lemma the_penal_order_ascribed_to_divine_justice_can_include_a_loss_the_wrongdoer_did_not_intend:
  fixes offender judge :: "'p"
    and change :: "'p \<Rightarrow> bool"
    and removesProtection liabilityToDeath :: "bool"
    and intendsLoss ordersConsequence :: "'p \<Rightarrow> bool"
  assumes "change offender"
    "change offender \<longrightarrow> removesProtection"
    "removesProtection \<longrightarrow> liabilityToDeath"
    "\<not> intendsLoss offender"
    "liabilityToDeath \<longrightarrow> ordersConsequence judge"
  shows "(removesProtection \<and> liabilityToDeath \<and> \<not> intendsLoss offender) \<and> ordersConsequence judge \<and> \<not> (ordersConsequence judge \<longrightarrow> intendsLoss offender)"
  using assms by blast

lemma the_power_of_the_indwelling_spirit_and_the_dignity_of_his_temple_supply_two_explanations_of_one_promised_resurrection:
  fixes believer :: "'b"
    and indwelt stoodAsTemple empowered templeDignity promisedLife :: "'b \<Rightarrow> bool"
  assumes "indwelt believer"
    "stoodAsTemple believer"
    "\<forall> b. indwelt b \<longrightarrow> empowered b"
    "\<forall> b. stoodAsTemple b \<longrightarrow> templeDignity b"
    "\<forall> b. empowered b \<longrightarrow> promisedLife b"
    "\<forall> b. templeDignity b \<longrightarrow> promisedLife b"
  shows "(empowered believer \<and> promisedLife believer) \<and> (templeDignity believer \<and> promisedLife believer)"
  using assms by blast

lemma the_interval_from_pardon_to_resurrection_allows_a_person_to_be_forgiven_and_still_capable_of_suffering_in_christ:
  fixes pardon resurrection :: "'s"
    and forgiven canMerit bodyRestored passible conformed :: "'s \<Rightarrow> bool"
  assumes "forgiven pardon \<and> canMerit pardon \<and> \<not> bodyRestored pardon"
    "bodyRestored resurrection"
    "passible pardon"
    "\<forall> t. forgiven t \<longrightarrow> canMerit t \<longrightarrow> passible t \<longrightarrow> conformed t"
  shows "(forgiven pardon \<and> conformed pardon \<and> passible pardon) \<and> pardon \<noteq> resurrection \<and> \<not> (\<forall> t. forgiven t \<longrightarrow> bodyRestored t)"
proof -
  note stages = forgiveness_and_the_capacity_for_merit_after_repentance_can_precede_the_body_repaired_in_christ[where penance=pardon and resurrection=resurrection and forgiven=forgiven and canMerit=canMerit and restoredBody=bodyRestored, OF assms(1,2)]
  from stages assms(3,4) show ?thesis by blast
qed

lemma wisdoms_denial_that_god_made_death_accents_a_different_agent_from_the_people_who_call_it_to_themselves:
  fixes creator wicked :: "'p"
    and summonsDeath delightsInDeath intendsLife :: "'p \<Rightarrow> bool"
  assumes "intendsLife creator \<and> \<not> delightsInDeath creator"
    "summonsDeath wicked"
    "\<forall> p. summonsDeath p \<longrightarrow> delightsInDeath p"
  shows "(intendsLife creator \<and> delightsInDeath wicked \<and> creator \<noteq> wicked) \<and> \<not> (\<forall> p. summonsDeath p \<longrightarrow> p = creator)"
  using assms by metis

lemma the_death_of_a_material_composite_need_not_carry_the_subsistent_principle_of_understanding_with_it:
  fixes soul body :: "'p"
    and bodily byOrgan ownAct subsists perishesIncidentally composed dissoluble :: "'p \<Rightarrow> bool"
    and canKnow :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "\<forall> k. canKnow soul k"
    "\<forall> p. bodily p \<or> byOrgan p \<longrightarrow> (\<exists> k. \<not> canKnow p k)"
    "\<forall> p. \<not> byOrgan p \<longrightarrow> ownAct p"
    "\<forall> p. ownAct p \<longrightarrow> subsists p"
    "\<forall> p. perishesIncidentally p \<longrightarrow> \<not> subsists p"
    "composed body"
    "\<forall> p. composed p \<longrightarrow> dissoluble p"
  shows "(ownAct soul \<and> subsists soul \<and> \<not> perishesIncidentally soul) \<and> dissoluble body \<and> \<not> (dissoluble body \<longrightarrow> perishesIncidentally soul)"
proof -
  note h = a_subsistent_principle_of_understanding_cannot_perish_merely_through_the_death_of_another_subject[where soul=soul and canKnow=canKnow and bodily=bodily and byOrgan=byOrgan and ownAct=ownAct and subsists=subsists and perishesIncidentally=perishesIncidentally, OF assms(1-5)]
  from h assms(6,7) show ?thesis by blast
qed

lemma a_change_that_ends_one_living_individual_can_belong_to_the_order_of_succession_without_being_its_own_self_preservation:
  fixes change :: "'c"
    and successor lossOfIndividual servesSuccession preservesIndividual :: "'c \<Rightarrow> bool"
  assumes "successor change \<and> lossOfIndividual change"
    "\<forall> c. successor c \<longrightarrow> servesSuccession c"
    "\<forall> c. preservesIndividual c \<longrightarrow> \<not> lossOfIndividual c"
  shows "(servesSuccession change \<and> \<not> preservesIndividual change) \<and> \<not> (\<forall> c. servesSuccession c \<longrightarrow> preservesIndividual c)"
  using assms by blast

end
