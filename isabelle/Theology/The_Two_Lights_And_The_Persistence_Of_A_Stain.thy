theory The_Two_Lights_And_The_Persistence_Of_A_Stain
  imports Moral_Need_For_Grace Aquinas_WisdomLoveAndTwoInseparableMissions Aquinas_IntellectualFaculty The_Obstacle_The_Departure_And_The_Return
begin

lemma solomons_stained_glory_and_the_divided_kingdom_are_compatible_with_the_continued_promise_to_davids_line:
  fixes solomon heir :: "'p"
    and followsDesire stained :: "'p \<Rightarrow> bool"
    and childOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and bearsDivision survivingRoot :: "'p \<Rightarrow> bool"
  assumes "followsDesire solomon"
    "\<forall> p. followsDesire p \<longrightarrow> stained p"
    "childOf heir solomon"
    "\<forall> p. childOf p solomon \<longrightarrow> bearsDivision p"
    "survivingRoot heir"
  shows "(stained solomon \<and> bearsDivision heir \<and> survivingRoot heir) \<and> \<not> (\<forall> p. childOf p solomon \<longrightarrow> bearsDivision p \<longrightarrow> \<not> survivingRoot p)"
  using assms by blast

lemma failing_to_order_an_act_by_either_light_does_not_require_losing_the_natural_power_of_understanding:
  fixes human divine :: "'p"
    and understood fault :: "'a"
    and understands hasPower :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and participates :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and orderedByReason orderedByLaw disordered :: "'a \<Rightarrow> bool"
  assumes "understands human understood"
    "\<forall> p a. understands p a \<longrightarrow> hasPower p a"
    "participates human divine"
    "\<not> orderedByReason fault \<and> \<not> orderedByLaw fault"
    "\<forall> a. \<not> orderedByReason a \<longrightarrow> \<not> orderedByLaw a \<longrightarrow> disordered a"
  shows "(hasPower human understood \<and> participates human divine) \<and> (disordered fault \<and> \<not> orderedByReason fault \<and> \<not> orderedByLaw fault)"
proof -
  note ability = participated_intellectual_light_is_intrinsic_to_the_soul[where human=human and divine=divine and abstraction=understood and personallyPerforms=understands and intrinsicPower=hasPower and participates=participates, OF assms(1-3)]
  from ability assms(4,5) show ?thesis by blast
qed

lemma approving_the_true_account_of_a_vice_can_instruct_the_intellect_while_the_will_refuses_what_the_account_describes:
  fixes vice account :: "'k"
    and known approved teaches :: "'k \<Rightarrow> bool"
  assumes "known vice \<and> known account"
    "\<not> approved vice \<and> approved account"
    "\<forall> x. known x \<longrightarrow> approved x \<longrightarrow> teaches x"
  shows "(vice \<noteq> account \<and> teaches account \<and> \<not> approved vice) \<and> \<not> (\<forall> x. known x \<longrightarrow> approved x)"
proof -
  note distinction = augustines_approval_of_knowing_what_a_vice_is_does_not_approve_the_vice[where intemperance=vice and itsDefinition=account and known=known and approved=approved, OF assms(1,2)]
  from distinction assms(1-3) show ?thesis by blast
qed

lemma describing_each_stain_only_by_its_missing_good_collapses_all_the_traces_of_grave_faults_into_one:
  fixes first second :: "'f"
    and grace :: "'g"
    and trace :: "'f \<Rightarrow> 's"
    and missing :: "'s \<Rightarrow> 'g"
    and grave :: "'f \<Rightarrow> bool"
  assumes "grave first \<and> grave second"
    "\<forall> f. grave f \<longrightarrow> missing (trace f) = grace"
    "\<forall> x y. missing x = missing y \<longrightarrow> x = y"
  shows "(trace first = trace second) \<and> (\<forall> x y. grave x \<longrightarrow> grave y \<longrightarrow> trace x = trace y)"
  using assms by metis

lemma both_pronouns_in_the_peor_citation_locate_an_earlier_faults_consequence_in_the_present_without_naming_the_same_party:
  fixes sumReading bibleReading :: "'r"
    and speaker hearer :: "'p"
    and bears :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
    and recallsPeor :: "'r \<Rightarrow> bool"
    and firstPerson :: "'r \<Rightarrow> bool"
  assumes "recallsPeor sumReading \<and> recallsPeor bibleReading"
    "bears sumReading hearer"
    "firstPerson bibleReading"
    "\<forall> r. firstPerson r \<longrightarrow> bears r speaker"
    "\<not> firstPerson sumReading"
  shows "((recallsPeor sumReading \<and> (\<exists> p. bears sumReading p)) \<and> (recallsPeor bibleReading \<and> (\<exists> p. bears bibleReading p))) \<and> (bears sumReading hearer \<and> bears bibleReading speaker) \<and> \<not> (\<forall> r. recallsPeor r \<longrightarrow> (\<exists> p. bears r p) \<longrightarrow> firstPerson r)"
  using assms by blast

lemma the_gracious_return_that_restores_light_and_moves_the_will_requires_more_than_a_pause_in_the_earlier_act:
  fixes restored paused :: "'p"
    and rises relit returns gift moved ceased :: "'p \<Rightarrow> bool"
  assumes "rises restored"
    "\<forall> p. rises p \<longrightarrow> relit p \<and> returns p"
    "\<forall> p. relit p \<longrightarrow> gift p"
    "\<forall> p. returns p \<longrightarrow> moved p"
    "ceased paused \<and> \<not> returns paused"
  shows "(gift restored \<and> moved restored) \<and> (ceased paused \<and> \<not> rises paused) \<and> \<not> (\<forall> p. ceased p \<longrightarrow> rises p)"
proof -
  note healing = recovery_from_sin_requires_both_renewal_and_motion[where a=restored and rises=rises and lightRestored=relit and turnsToGod=returns and habitualGift=gift and divineMotion=moved, OF assms(1-4)]
  from healing assms(2,5) show ?thesis by blast
qed

end
