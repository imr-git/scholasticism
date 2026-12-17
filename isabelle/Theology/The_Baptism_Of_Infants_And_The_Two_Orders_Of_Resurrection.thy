theory The_Baptism_Of_Infants_And_The_Two_Orders_Of_Resurrection
  imports The_Number_Of_Faults_And_The_Language_Of_The_Psalm_And_Gospel Lombard_Remission_And_Visitation_Arguments Lombard_Resurrection_Memory_And_Suffrages_Arguments Aquinas_TertiaConception Aquinas_TheFiveSignsAndTheirObjects The_Counterfactual_Of_Eve_And_The_Purity_Of_Mary
begin

lemma the_wisdom_clause_about_experiencing_death_does_not_by_itself_name_imitation_as_the_way_of_belonging_to_a_side:
  fixes hearer :: "'p"
    and side experiences :: "'p \<Rightarrow> bool"
  assumes "side hearer"
    "\<forall> p. side p \<longrightarrow> experiences p"
  shows "experiences hearer \<and> (\<exists> imitates :: 'p \<Rightarrow> bool. (\<forall> p. side p \<longrightarrow> experiences p) \<and> imitates hearer) \<and> (\<exists> imitates :: 'p \<Rightarrow> bool. (\<forall> p. side p \<longrightarrow> experiences p) \<and> \<not> imitates hearer)"
proof -
  have a: "\<exists>f :: 'p \<Rightarrow> bool. (\<forall>p. side p \<longrightarrow> experiences p) \<and> f hearer"
    using assms(2) by (intro exI[where x="\<lambda>_. True"]) simp
  have b: "\<exists>f :: 'p \<Rightarrow> bool. (\<forall>p. side p \<longrightarrow> experiences p) \<and> \<not> f hearer"
    using assms(2) by (intro exI[where x="\<lambda>_. False"]) simp
  from a b assms show ?thesis by blast
qed

lemma an_infants_lack_of_a_personal_deed_and_a_real_remission_together_identify_the_inherited_fault_in_augustines_argument:
  fixes infant :: "'p"
    and remitted personal original :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and committed consent holdsInherited :: "'p \<Rightarrow> bool"
  assumes "\<exists> f. remitted infant f"
    "\<forall> p f. remitted p f \<longrightarrow> personal p f \<or> original p f"
    "\<forall> p f. personal p f \<longrightarrow> committed p"
    "\<not> committed infant"
    "\<forall> p f. original p f \<longrightarrow> holdsInherited p"
    "\<forall> p. consent p \<longrightarrow> committed p"
  shows "(\<exists> f. remitted infant f \<and> original infant f \<and> \<not> personal infant f) \<and> \<not> consent infant \<and> \<not> (\<forall> p. holdsInherited p \<longrightarrow> consent p)"
proof -
  obtain f where h: "remitted infant f" using assms(1) by blast
  have n: "\<not> personal infant f" using assms(3,4) by blast
  have origin: "original infant f" using assms(2) h n by blast
  have hs: "holdsInherited infant" using assms(5) origin by blast
  note result = the_childs_own_act_cannot_explain_a_fault_held_to_precede_every_personal_act[where child=infant and ownConsent=consent and actual=committed and inherited=holdsInherited, OF hs assms(4,6)]
  from h n origin result show ?thesis by blast
qed

lemma the_wrath_named_in_ephesians_can_designate_penalty_in_both_peoples_without_turning_the_created_good_or_divine_impassibility_into_their_opposites:
  fixes first second :: "'p"
    and sentenceKind :: "'k"
    and hasNature hasDefect liable :: "'p \<Rightarrow> bool"
    and calledAnger literalAnger involvesPassion :: "'k \<Rightarrow> bool"
    and createdGood :: "'p \<Rightarrow> bool"
  assumes "hasNature first \<and> hasDefect first \<and> hasNature second \<and> hasDefect second"
    "\<forall> p. hasNature p \<longrightarrow> createdGood p"
    "\<forall> p. hasDefect p \<longrightarrow> liable p"
    "calledAnger sentenceKind"
    "\<forall> x. literalAnger x \<longrightarrow> involvesPassion x"
    "\<not> involvesPassion sentenceKind"
  shows "(createdGood first \<and> liable first) \<and> (createdGood second \<and> liable second) \<and> calledAnger sentenceKind \<and> \<not> literalAnger sentenceKind"
proof -
  note h = calling_a_punishment_anger_does_not_entail_a_divine_passion[where punishment=sentenceKind and calledAnger=calledAnger and literalAnger=literalAnger and involvesPassion=involvesPassion, OF assms(4-6)]
  from assms(1-3) h show ?thesis by blast
qed

lemma the_households_exclusion_requires_its_own_ground_even_if_classicianus_himself_deserved_a_sanction:
  fixes father child :: "'p"
    and committed shares sentenced :: "'p \<Rightarrow> bool"
  assumes "\<not> shares child"
    "\<not> committed child"
    "\<forall> p. sentenced p \<longrightarrow> committed p \<or> shares p"
    "\<not> shares father"
  shows "(committed father \<longrightarrow> \<not> sentenced child) \<and> (\<not> committed father \<longrightarrow> \<not> sentenced father \<and> \<not> sentenced child) \<and> \<not> sentenced child"
  using assms by blast

lemma an_increase_in_a_personal_disposition_is_compatible_with_no_further_subtraction_from_the_gift_lost_by_the_first_parent:
  fixes due before after :: "'g \<Rightarrow> bool"
    and witness :: "'g"
    and first later :: "nat"
  assumes "due witness"
    "\<forall> x. due x \<longrightarrow> \<not> before x"
    "\<forall> x. after x \<longrightarrow> before x"
    "first < later"
  shows "(first < later \<and> (\<forall> x. due x \<longrightarrow> \<not> after x)) \<and> \<not> (\<exists> x. due x \<and> before x \<and> \<not> after x)"
proof -
  note h = a_later_parent_cannot_subtract_additional_justice_from_a_child_whose_original_endowment_is_already_entirely_wanting[where due=due and before=before and after=after and witness=witness, OF assms(1-3)]
  from h assms(4) show ?thesis by blast
qed

lemma a_simultaneous_resurrection_of_the_two_groups_can_still_precede_their_common_meeting_with_christ:
  fixes old livingOne :: "'p"
    and aliveAtComing alreadyDead dies rises :: "'p \<Rightarrow> bool"
    and resurrectionTime :: "'p \<Rightarrow> nat"
    and meeting :: "nat"
  assumes "\<forall> p. aliveAtComing p \<or> alreadyDead p"
    "\<forall> p. aliveAtComing p \<longrightarrow> dies p"
    "\<forall> p. alreadyDead p \<longrightarrow> dies p"
    "\<forall> p. dies p \<longrightarrow> rises p"
    "alreadyDead old \<and> aliveAtComing livingOne"
    "resurrectionTime old = resurrectionTime livingOne"
    "resurrectionTime livingOne < meeting"
  shows "(alreadyDead old \<and> aliveAtComing livingOne) \<and> (dies old \<and> rises old) \<and> (dies livingOne \<and> rises livingOne) \<and> resurrectionTime old < meeting \<and> \<not> (resurrectionTime old < resurrectionTime livingOne)"
proof -
  note h = those_alive_at_the_last_summons_can_share_in_a_universal_resurrection_if_they_die_in_the_rapture[where living=aliveAtComing and earlierDead=alreadyDead and dies=dies and rises=rises, OF assms(1-4)]
  from h assms(5-7) show ?thesis by auto
qed

lemma the_four_modes_of_human_origin_include_a_person_from_a_woman_alone_who_can_still_descend_materially_from_adam:
  fixes adam eve ordinary christ mary :: "'p"
    and fromMan fromWoman descended :: "'p \<Rightarrow> bool"
    and fromMother :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<not> fromMan adam \<and> \<not> fromWoman adam"
    "fromMan eve \<and> \<not> fromWoman eve"
    "fromMan ordinary \<and> fromWoman ordinary"
    "\<not> fromMan christ \<and> fromWoman christ"
    "fromMother christ mary"
    "descended mary"
    "\<forall> child parent. fromMother child parent \<longrightarrow> descended parent \<longrightarrow> descended child"
  shows "((\<exists> x. \<not> fromMan x \<and> \<not> fromWoman x) \<and> (\<exists> x. fromMan x \<and> \<not> fromWoman x) \<and> (\<exists> x. fromMan x \<and> fromWoman x) \<and> (\<exists> x. \<not> fromMan x \<and> fromWoman x)) \<and> (descended christ \<and> \<not> fromMan christ) \<and> \<not> (\<forall> p. descended p \<longrightarrow> fromMan p)"
proof -
  note h = the_four_modes_of_origin_include_from_woman_without_man[where adam=adam and eve=eve and ordinary=ordinary and christ=christ and fromMan=fromMan and fromWoman=fromWoman, OF assms(1-4)]
  from h assms(4-7) show ?thesis by blast
qed

lemma the_holiness_of_the_enduring_house_in_the_psalm_and_the_fitting_purity_of_the_mother_apply_the_image_under_different_descriptions:
  fixes church member mary :: "'p"
    and isHouse remains falls receivesGod purityFitting purified maternalRoute :: "'p \<Rightarrow> bool"
  assumes "isHouse church"
    "\<forall> h. isHouse h \<longrightarrow> remains h"
    "falls member"
    "\<forall> p. falls p \<longrightarrow> \<not> remains p"
    "receivesGod mary"
    "\<forall> p. receivesGod p \<longrightarrow> purityFitting p"
    "\<forall> p. purityFitting p \<longrightarrow> purified p"
    "\<not> maternalRoute mary"
  shows "(remains church \<and> \<not> remains member) \<and> (purityFitting mary \<and> purified mary) \<and> \<not> (\<forall> p. purified p \<longrightarrow> maternalRoute p)"
proof -
  note h = the_holiness_befitting_gods_house_supplies_a_ground_for_purification_even_when_no_maternal_transmission_requires_it[where mary=mary and receivesGod=receivesGod and purityFitting=purityFitting and purified=purified and maternalRoute=maternalRoute, OF assms(5-8)]
  from h assms(1-4) show ?thesis by blast
qed

lemma if_every_transmission_of_an_ancestors_fault_required_bearing_that_persons_own_deed_then_ezekiels_exclusion_would_exclude_all_such_transmission:
  fixes father child :: "'p"
    and derives bears :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<not> bears child father"
    "\<forall> c p. derives c p \<longrightarrow> bears c p"
  shows "\<not> derives child father"
  using assms by blast

lemma an_accident_can_descend_only_with_its_subject_under_the_objectors_unqualified_rule_and_the_rational_soul_does_not_descend:
  fixes fault :: "'f"
    and soul :: "'s"
    and inheres :: "'f \<Rightarrow> 's \<Rightarrow> bool"
    and passesF :: "'f \<Rightarrow> bool"
    and passesS :: "'s \<Rightarrow> bool"
  assumes "inheres fault soul"
    "\<forall> f s. inheres f s \<longrightarrow> passesF f \<longrightarrow> passesS s"
    "\<not> passesS soul"
  shows "\<not> passesF fault \<and> \<not> (\<forall> f. inheres f soul \<longrightarrow> passesF f)"
  using assms by blast

lemma requiring_the_semen_to_cause_fault_as_a_rational_agent_would_exclude_originary_transmission:
  fixes source :: "'s"
    and fault :: "'f"
    and rational :: "'s \<Rightarrow> bool"
    and causes :: "'s \<Rightarrow> 'f \<Rightarrow> bool"
    and inherited :: "'f \<Rightarrow> bool"
  assumes "\<forall> f. inherited f \<longrightarrow> causes source f"
    "\<forall> s. causes s fault \<longrightarrow> rational s"
    "\<not> rational source"
  shows "\<not> causes source fault \<and> \<not> inherited fault"
  using assms by blast

lemma successful_cleansing_while_embodied_excludes_the_smaller_source_only_if_maturity_preserves_every_power_to_transmit:
  fixes mature generative :: "'s"
    and higher :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and sufficientForDisorder :: "'s \<Rightarrow> bool"
    and cleansed :: "bool"
  assumes "cleansed"
    "sufficientForDisorder mature \<longrightarrow> \<not> cleansed"
    "higher mature generative"
    "\<forall> x y. higher x y \<longrightarrow> sufficientForDisorder y \<longrightarrow> sufficientForDisorder x"
  shows "\<not> sufficientForDisorder mature \<and> \<not> sufficientForDisorder generative"
  using assms by blast

lemma the_winnowed_grain_and_the_renewed_parent_exclude_automatic_inheritance_of_an_acquired_cleansing:
  fixes seed harvest :: "'g"
    and clean :: "'g \<Rightarrow> bool"
    and comesFrom :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and parent child :: "'p"
    and renewed carriesOldCondition requiresRite :: "'p \<Rightarrow> bool"
    and bodilyGeneration :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "clean seed"
    "comesFrom seed harvest"
    "\<not> clean harvest"
    "renewed parent"
    "carriesOldCondition parent"
    "bodilyGeneration parent child"
    "\<forall> p q. bodilyGeneration p q \<longrightarrow> carriesOldCondition p \<longrightarrow> carriesOldCondition q"
    "\<not> renewed child"
    "\<forall> q. carriesOldCondition q \<longrightarrow> \<not> renewed q \<longrightarrow> requiresRite q"
  shows "(clean seed \<and> \<not> clean harvest) \<and> (renewed parent \<and> carriesOldCondition child \<and> requiresRite child) \<and> \<not> (\<forall> p q. bodilyGeneration p q \<longrightarrow> renewed p \<longrightarrow> \<not> requiresRite q)"
proof -
  note h = the_parent_can_be_renewed_by_baptism_without_passing_that_renewal_on_by_bodily_generation[where seed=seed and harvest=harvest and clean=clean and comesFrom=comesFrom and parent=parent and child=child and renewed=renewed and carriesOldCondition=carriesOldCondition and bodilyGeneration=bodilyGeneration, OF assms(1-7)]
  from h assms(1,3,4,6,8,9) show ?thesis by blast
qed

end
