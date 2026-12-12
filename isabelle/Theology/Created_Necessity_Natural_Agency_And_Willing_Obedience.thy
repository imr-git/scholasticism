theory Created_Necessity_Natural_Agency_And_Willing_Obedience
  imports Moral_Eternal_Law Moral_Wounds Subjection_And_Prayer One_Order_Many_Exemplars_And_The_Knowledge_Of_Eternal_Law
begin

lemma calling_the_divine_will_rational_would_make_an_eternal_thing_subject_to_law_if_every_rational_reality_were_under_a_distinct_rule:
  fixes volition :: "'k"
    and eternal just rational ruled :: "'k \<Rightarrow> bool"
  assumes "eternal volition \<and> just volition"
    "\<forall> x. just x \<longrightarrow> rational x"
    "\<forall> x. rational x \<longrightarrow> ruled x"
  shows "\<exists> x. eternal x \<and> ruled x"
  using assms by blast

lemma the_will_identified_with_the_divine_essence_and_a_created_effect_of_that_will_stand_in_different_relations_to_law:
  fixes will essence creature :: "'k"
    and governed willedEffect :: "'k \<Rightarrow> bool"
  assumes "will = essence"
    "\<not> governed essence"
    "willedEffect creature"
    "\<forall> x. willedEffect x \<longrightarrow> governed x"
  shows "(governed creature \<and> \<not> governed will) \<and> creature \<noteq> will"
  using assms by metis

lemma the_sons_final_subjection_in_first_corinthians_yields_an_eternal_subject_under_law_if_the_subjection_is_predicated_without_qualification:
  fixes son :: "'p"
    and eternal subjectToFather underLaw :: "'p \<Rightarrow> bool"
  assumes "eternal son"
    "subjectToFather son"
    "\<forall> p. subjectToFather p \<longrightarrow> underLaw p"
  shows "\<exists> p. eternal p \<and> underLaw p"
  using assms by blast

lemma the_subjection_predicated_of_the_son_in_his_humanity_does_not_put_his_uncreated_divinity_under_law:
  fixes human divine :: "'r"
    and applies subjectToLaw equalToFather appropriated :: "'r \<Rightarrow> bool"
  assumes "subjectToLaw human"
    "equalToFather divine"
    "\<forall> r. equalToFather r \<longrightarrow> \<not> subjectToLaw r"
    "applies divine"
    "appropriated divine"
  shows "(subjectToLaw human \<and> \<not> (\<forall> r. applies r \<longrightarrow> subjectToLaw r)) \<and> appropriated divine \<and> \<not> subjectToLaw divine"
proof -
  have distinction: "subjectToLaw human \<and> \<not> (\<forall>r. applies r \<longrightarrow> subjectToLaw r)"
    by (rule qualifying_service_preserves_divine_equality[where divine=divine and equal=equalToFather]) (use assms in blast)+
  from distinction assms(2,3,5) show ?thesis by blast
qed

lemma the_permanence_of_an_incorporeal_created_substance_exhibits_a_necessary_thing_under_providence:
  fixes incorporeal :: "'k"
    and necessarilyPersists inProvidence subject :: "'k \<Rightarrow> bool"
  assumes "necessarilyPersists incorporeal \<and> inProvidence incorporeal"
    "\<forall> x. inProvidence x \<longrightarrow> subject x"
  shows "\<exists> x. necessarilyPersists x \<and> subject x"
  using assms by blast

lemma accepting_the_created_necessary_example_leaves_the_status_of_the_uncreated_essence_open_to_a_different_judgment:
  fixes effect essence :: "'k"
    and necessary created governed underLaw :: "'k \<Rightarrow> bool"
  assumes "necessary effect \<and> created effect"
    "\<forall> x. created x \<longrightarrow> governed x"
    "\<forall> x. governed x \<longrightarrow> underLaw x"
    "necessary essence \<and> \<not> underLaw essence"
  shows "(necessary effect \<and> underLaw effect) \<and> \<not> (\<forall> x. necessary x \<longrightarrow> underLaw x)"
proof -
  note necessary_subject = created_necessity_does_not_exempt_a_thing_from_eternal_law[where a=effect and necessary=necessary and created=created and governed=governed and underLaw=underLaw, OF assms(1-3)]
  from necessary_subject assms(4) show ?thesis by blast
qed

lemma the_absence_of_alternatives_excludes_a_need_for_preventive_restraint_and_excludes_law_only_if_all_governance_serves_this_need:
  fixes fixed :: "'k"
    and canOtherwise needsRestraint underLaw :: "'k \<Rightarrow> bool"
  assumes "\<not> canOtherwise fixed"
    "\<forall> x. needsRestraint x \<longrightarrow> canOtherwise x"
    "\<forall> x. underLaw x \<longrightarrow> needsRestraint x"
  shows "\<not> underLaw fixed"
  using assms by blast

lemma a_necessary_effect_can_owe_its_inability_to_be_otherwise_to_the_cause_from_which_it_receives_its_necessity:
  fixes effect source :: "'k"
    and receivesNecessity governedBy :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and canOtherwise :: "'k \<Rightarrow> bool"
  assumes "receivesNecessity effect source"
    "\<forall> x y. receivesNecessity x y \<longrightarrow> \<not> canOtherwise x"
    "\<forall> x y. receivesNecessity x y \<longrightarrow> governedBy x y"
  shows "(\<not> canOtherwise effect \<and> governedBy effect source) \<and> \<not> (\<forall> x. \<not> canOtherwise x \<longrightarrow> \<not> governedBy x source)"
  using assms by blast

lemma restricting_promulgation_to_announcement_would_exclude_a_nonrational_natural_subject_from_law:
  fixes element :: "'x"
    and subject notified understands :: "'x \<Rightarrow> bool"
  assumes "\<not> understands element"
    "\<forall> x. notified x \<longrightarrow> understands x"
    "\<forall> x. subject x \<longrightarrow> notified x"
  shows "\<not> subject element"
  using assms by blast

lemma notification_to_a_rational_agent_and_an_impressed_principle_in_a_natural_agent_can_each_supply_an_interior_source_of_direction:
  fixes hearer element :: "'x"
    and notified receivesPrinciple directed :: "'x \<Rightarrow> bool"
  assumes "notified hearer"
    "receivesPrinciple element"
    "\<forall> x. notified x \<longrightarrow> directed x"
    "\<forall> x. receivesPrinciple x \<longrightarrow> directed x"
    "\<not> notified element"
  shows "(directed hearer \<and> directed element) \<and> \<not> (\<forall> x. directed x \<longrightarrow> notified x)"
  using assms by blast

lemma irrationality_excludes_governance_by_supreme_reason_if_obedience_to_reason_always_requires_a_rational_faculty:
  fixes element :: "'x"
    and rational obeysReason underLaw :: "'x \<Rightarrow> bool"
  assumes "\<not> rational element"
    "\<forall> x. obeysReason x \<longrightarrow> rational x"
    "\<forall> x. underLaw x \<longrightarrow> obeysReason x"
  shows "\<not> underLaw element"
  using assms by blast

lemma a_bodily_member_moved_by_reason_exemplifies_direction_without_a_separate_rational_apprehension_in_what_is_moved:
  fixes limb element :: "'x"
    and impressed moved apprehends :: "'x \<Rightarrow> bool"
  assumes "moved limb \<and> \<not> apprehends limb"
    "impressed element"
    "\<forall> x. impressed x \<longrightarrow> moved x"
    "\<not> apprehends element"
  shows "(moved limb \<and> \<not> apprehends limb) \<and> (moved element \<and> \<not> apprehends element) \<and> \<not> (\<forall> x. moved x \<longrightarrow> apprehends x)"
proof -
  note natural = natural_inclination_orders_an_irrational_creature_without_recognition[where a=element and impressed=impressed and directed=moved and understandsPrecept=apprehends, OF assms(2-4)]
  from natural assms(1) show ?thesis by blast
qed

lemma a_particular_natural_failure_challenges_divine_governance_only_if_perfect_efficacy_excludes_every_particular_failure:
  fixes failure :: "'e"
    and defective underEfficaciousLaw :: "'e \<Rightarrow> bool"
  assumes "defective failure"
    "\<forall> e. underEfficaciousLaw e \<longrightarrow> \<not> defective e"
  shows "\<not> underEfficaciousLaw failure"
  using assms by blast

lemma failure_outside_the_order_of_a_particular_cause_can_still_fall_within_the_order_of_universal_providence:
  fixes event :: "'e"
    and actual intendedByParticular inProvidence underLaw :: "'e \<Rightarrow> bool"
  assumes "actual event"
    "\<not> intendedByParticular event"
    "\<forall> e. actual e \<longrightarrow> inProvidence e"
    "\<forall> e. inProvidence e \<longrightarrow> underLaw e"
  shows "(underLaw event \<and> \<not> intendedByParticular event) \<and> \<not> (\<forall> e. underLaw e \<longrightarrow> intendedByParticular e)"
  using assms by blast

lemma the_boundary_given_to_the_waters_in_proverbs_exemplifies_order_in_a_subject_without_rational_apprehension:
  fixes waters :: "'x"
    and bounded rational followsOrder :: "'x \<Rightarrow> bool"
  assumes "bounded waters"
    "\<not> rational waters"
    "\<forall> x. bounded x \<longrightarrow> followsOrder x"
  shows "(\<exists> x. followsOrder x \<and> \<not> rational x) \<and> \<not> (\<forall> x. followsOrder x \<longrightarrow> rational x)"
  using assms by blast

lemma combining_adoptive_sonship_in_romans_with_galatians_excludes_every_subject_only_if_under_law_is_read_in_one_unqualified_sense:
  fixes child :: "'p"
    and adopted led underLaw :: "'p \<Rightarrow> bool"
  assumes "adopted child"
    "\<forall> p. adopted p \<longrightarrow> led p"
    "\<forall> p. led p \<longrightarrow> \<not> underLaw p"
  shows "\<exists> p. adopted p \<and> \<not> underLaw p"
  using assms by blast

lemma fulfilling_the_law_by_charity_and_acting_through_the_spirit_answer_two_distinct_readings_of_not_being_under_law:
  fixes person :: "'p"
    and act :: "'a"
    and led loves fulfills servesByFear :: "'p \<Rightarrow> bool"
    and fromSpirit :: "'a \<Rightarrow> bool"
    and subjectAsSpiritsAct :: "'a \<Rightarrow> bool"
  assumes "led person"
    "\<forall> p. led p \<longrightarrow> loves p"
    "\<forall> p. loves p \<longrightarrow> fulfills p \<and> \<not> servesByFear p"
    "fromSpirit act"
    "\<forall> a. fromSpirit a \<longrightarrow> \<not> subjectAsSpiritsAct a"
  shows "(fulfills person \<and> \<not> servesByFear person) \<and> \<not> subjectAsSpiritsAct act \<and> \<not> (\<forall> p. fulfills p \<longrightarrow> servesByFear p)"
  using assms by blast

lemma the_fleshly_mind_described_as_unsubject_in_romans_yields_a_counterexample_given_a_person_dominated_by_it:
  fixes person :: "'p"
    and dominated resists subject :: "'p \<Rightarrow> bool"
  assumes "dominated person"
    "\<forall> p. dominated p \<longrightarrow> resists p"
    "\<forall> p. resists p \<longrightarrow> \<not> subject p"
  shows "\<not> (\<forall> p. subject p)"
  using assms by blast

lemma resistance_to_law_in_action_can_leave_both_the_natural_root_of_virtue_and_subjection_by_consequence_intact:
  fixes person :: "'p"
    and rational hasRoot impeded disobeys undergoes subject :: "'p \<Rightarrow> bool"
  assumes "rational person"
    "impeded person"
    "\<forall> p. rational p \<longrightarrow> hasRoot p"
    "disobeys person"
    "\<forall> p. disobeys p \<longrightarrow> undergoes p"
    "\<forall> p. undergoes p \<longrightarrow> subject p"
  shows "(impeded person \<and> hasRoot person) \<and> (disobeys person \<and> subject person)"
proof -
  note root = impediments_leave_the_natural_root_of_virtue[where a=person and rational=rational and retainsRoot=hasRoot and impeded=impeded, OF assms(1-3)]
  note passive_order = failure_of_obedience_leaves_subjection_by_consequence[where a=person and disobeys=disobeys and undergoesOrder=undergoes and subjectToOrder=subject, OF assms(4-6)]
  from root passive_order assms(4) show ?thesis by blast
qed

lemma the_end_of_meriting_excludes_continued_governance_only_if_subjection_always_requires_present_acquisition_of_the_end:
  fixes arrived :: "'p"
    and merits subject :: "'p \<Rightarrow> bool"
  assumes "\<not> merits arrived"
    "\<forall> p. subject p \<longrightarrow> merits p"
  shows "\<not> subject arrived"
  using assms by blast

lemma one_cause_can_govern_both_motion_to_an_end_and_remaining_there_after_motion_has_ceased:
  fixes journey rest :: "'s"
    and law :: "'k"
    and governedBy :: "'s \<Rightarrow> 'k \<Rightarrow> bool"
    and movesToward remains merits :: "'s \<Rightarrow> bool"
  assumes "movesToward journey"
    "remains rest"
    "\<forall> s. movesToward s \<longrightarrow> governedBy s law"
    "\<forall> s. remains s \<longrightarrow> governedBy s law"
    "\<not> merits rest"
  shows "(governedBy journey law \<and> governedBy rest law) \<and> \<not> (\<forall> s. governedBy s law \<longrightarrow> merits s)"
  using assms by blast

lemma augustines_peace_of_the_universe_encompasses_even_the_subject_whose_own_conduct_is_disordered:
  fixes dissenter :: "'p"
    and created governed personallyPeaceful :: "'p \<Rightarrow> bool"
  assumes "created dissenter"
    "\<not> personallyPeaceful dissenter"
    "\<forall> p. created p \<longrightarrow> governed p"
  shows "(governed dissenter \<and> \<not> personallyPeaceful dissenter) \<and> \<not> (\<forall> p. governed p \<longrightarrow> personallyPeaceful p)"
  using assms by blast

end
