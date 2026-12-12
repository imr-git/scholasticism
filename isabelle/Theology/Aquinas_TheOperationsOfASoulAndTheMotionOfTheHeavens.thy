theory Aquinas_TheOperationsOfASoulAndTheMotionOfTheHeavens
  imports Aquinas_TheLivingHeavensAndTheScopeOfThePatristicWitnesses
begin

lemma nutritive_operation_and_sensory_apprehension_each_require_a_condition_excluded_from_the_medieval_celestial_body:
  fixes star :: "'kind"
    and nourishes senses changes touches mixed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. nourishes x \<longrightarrow> changes x"
    "\<forall> x. senses x \<longrightarrow> touches x"
    "\<forall> x. touches x \<longrightarrow> mixed x"
    "\<not> changes star \<and> \<not> mixed star"
  shows "(\<not> nourishes star \<and> \<not> senses star) \<and> \<not> touches star"
  using assms by blast

lemma the_intellects_need_for_bodily_images_in_humans_supplies_no_corresponding_need_for_union_with_the_unsensing_luminary:
  fixes person star :: "'kind"
    and suppliesImages senses needsBodilyAid :: "'kind \<Rightarrow> bool"
  assumes "suppliesImages person"
    "\<forall> x. needsBodilyAid x \<longrightarrow> suppliesImages x"
    "\<forall> x. suppliesImages x \<longrightarrow> senses x"
    "\<not> senses star"
  shows "(senses person \<and> \<not> suppliesImages star \<and> \<not> needsBodilyAid star) \<and> person \<noteq> star"
  using assms by blast

lemma excluding_nutrition_sensation_and_the_bodily_aid_to_intellect_leaves_only_movement_as_a_proposed_end_of_stellar_union:
  fixes star :: "'kind"
    and unionInView nutrition sense images motion :: "'kind \<Rightarrow> bool"
  assumes "unionInView star"
    "\<forall> x. unionInView x \<longrightarrow> nutrition x \<or> sense x \<or> images x \<or> motion x"
    "\<not> nutrition star \<and> \<not> sense star \<and> \<not> images star"
  shows "motion star \<and> \<not> (\<forall> x. unionInView x \<longrightarrow> nutrition x \<or> sense x \<or> images x)"
  using assms by blast

lemma the_reach_of_an_incorporeal_mover_to_a_heavenly_body_need_not_be_reciprocal_contact_between_two_extended_bodies:
  fixes mover body :: "'person"
    and place :: "'kind"
    and acts present measured :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and extended :: "'person \<Rightarrow> bool"
  assumes "acts mover place"
    "\<forall> x p. acts x p \<longrightarrow> present x p"
    "\<forall> x p. measured x p \<longrightarrow> extended x"
    "\<not> extended mover"
    "present body place \<and> measured body place"
  shows "(present mover place \<and> present body place \<and> mover \<noteq> body) \<and> (measured body place \<and> \<not> measured mover place)"
  proof -
  note h = the_contact_of_an_extended_body_and_the_reach_of_an_angelic_power_do_not_supply_the_same_measure[where angel=mover and body=body and place=place and acts=acts and present=present and measured=measured and extended=extended, OF assms]
  show ?thesis using h assms(5) by blast
qed

lemma a_motion_continuing_after_the_attainment_of_a_position_defeats_the_elemental_model_of_a_single_terminal_place:
  fixes position :: "'kind"
    and reaches atRest continues :: "'kind \<Rightarrow> bool"
    and singlePlace apprehending :: "bool"
  assumes "reaches position \<and> continues position"
    "\<forall> p. continues p \<longrightarrow> \<not> atRest p"
    "singlePlace \<longrightarrow> (\<forall> p. reaches p \<longrightarrow> atRest p)"
    "singlePlace \<or> apprehending"
  shows "\<not> singlePlace \<and> apprehending"
  using assms by blast

lemma using_animated_for_guidance_by_a_spirit_can_agree_in_fact_with_denying_a_luminary_the_soul_of_an_animal:
  fixes mover sphere :: "'kind"
    and moves informs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and animalMode guided :: "'kind \<Rightarrow> bool"
  assumes "moves mover sphere"
    "\<forall> x y. moves x y \<longrightarrow> guided y"
    "\<forall> y. animalMode y \<longrightarrow> (\<exists> x. informs x y)"
    "\<forall> x. \<not> informs x sphere"
  shows "(guided sphere \<and> \<not> animalMode sphere) \<and> \<not> (\<forall> x. guided x \<longrightarrow> animalMode x)"
  proof -
  note h = moving_a_luminary_need_not_be_its_substantial_form[where mover=mover and sphere=sphere and moves=moves and informs=informs and animatedAsAnimal=animalMode and guided=guided, OF assms]
  show ?thesis using h by blast
qed

lemma movement_from_a_living_source_can_be_shared_by_a_star_and_an_animal_without_a_shared_intrinsic_soul:
  fixes star animal spirit :: "'kind"
    and moves :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and living :: "'kind \<Rightarrow> bool"
  assumes "moves spirit star \<and> moves animal animal"
    "living spirit \<and> living animal"
    "\<not> living star"
  shows "((\<exists> m. living m \<and> moves m star) \<and> (\<exists> m. living m \<and> moves m animal)) \<and> \<not> (\<forall> y. (\<exists> m. living m \<and> moves m y) \<longrightarrow> living y)"
  using assms by blast

lemma the_perfection_of_matter_as_matter_can_reverse_the_ranking_obtained_from_life_without_contradiction:
  fixes celestial animal :: "'kind"
    and absolute asForm :: "'kind \<Rightarrow> nat"
  assumes "absolute celestial < absolute animal"
    "asForm animal < asForm celestial"
  shows "(celestial \<noteq> animal \<and> asForm animal < asForm celestial) \<and> \<not> (\<forall> x y. absolute x < absolute y \<longrightarrow> asForm x \<le> asForm y)"
  using assms by (metis leD less_irrefl)

lemma a_living_principal_can_operate_through_a_nonliving_moved_instrument_in_producing_a_living_effect:
  fixes mover tool animal :: "'kind"
    and employs produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and alive :: "'kind \<Rightarrow> bool"
  assumes "alive mover"
    "employs mover tool"
    "produces tool animal \<and> alive animal"
    "\<not> alive tool"
    "\<forall> p i e. employs p i \<longrightarrow> produces i e \<longrightarrow> produces p e"
  shows "(produces mover animal \<and> produces tool animal \<and> mover \<noteq> tool) \<and> \<not> (\<forall> x y. produces x y \<longrightarrow> alive y \<longrightarrow> alive x)"
  using assms by blast

lemma an_intrinsic_aptitude_to_be_moved_does_not_place_the_active_principle_of_that_motion_inside_the_body:
  fixes star :: "'kind"
    and passiveApt natural internalActive :: "'kind \<Rightarrow> bool"
  assumes "passiveApt star"
    "\<forall> x. passiveApt x \<longrightarrow> natural x"
    "\<not> internalActive star"
  shows "(natural star \<and> \<not> internalActive star) \<and> \<not> (\<forall> x. natural x \<longrightarrow> internalActive x)"
  using assms by blast

lemma the_whole_composed_of_mover_and_moved_can_move_itself_without_the_mover_being_the_substantial_form_of_the_moved_part:
  fixes whole mover body :: "'kind"
    and part moves informs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and selfMoving :: "'kind \<Rightarrow> bool"
  assumes "part mover whole \<and> part body whole"
    "moves mover body"
    "\<forall> w m b. part m w \<longrightarrow> part b w \<longrightarrow> moves m b \<longrightarrow> selfMoving w"
    "\<not> informs mover body"
  shows "(selfMoving whole \<and> \<not> informs mover body) \<and> \<not> (\<forall> m x. moves m x \<longrightarrow> informs m x)"
  using assms by blast

end
