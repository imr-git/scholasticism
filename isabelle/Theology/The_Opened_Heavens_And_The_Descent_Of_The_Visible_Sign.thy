theory The_Opened_Heavens_And_The_Descent_Of_The_Visible_Sign
  imports Lombard_Visible_Mission_Arguments Age_Exceptions_And_The_Two_Crossings
begin

lemma opening_heaven_for_one_who_is_already_there_is_inappropriate_only_if_the_opening_serves_his_own_initial_entry:
  fixes son :: "'p"
    and alreadyThere openedFor :: "'p \<Rightarrow> bool"
  assumes "alreadyThere son"
    "\<forall> p. openedFor p \<longrightarrow> \<not> alreadyThere p"
  shows "\<not> openedFor son"
  using assms by blast

lemma the_opening_shown_in_the_human_economy_can_benefit_others_while_the_son_remains_in_heaven_according_to_divinity:
  fixes son :: "'p"
    and openingShown everInHeaven :: "'p \<Rightarrow> bool"
  assumes "openingShown son"
    "everInHeaven son"
  shows "(openingShown son \<and> everInHeaven son) \<and> \<not> (\<forall> p. openingShown p \<longrightarrow> \<not> everInHeaven p)"
  using assms by blast

lemma excluding_both_a_fracture_and_new_knowledge_in_christ_eliminates_the_opening_only_if_those_two_alternatives_are_exhaustive:
  fixes jordan :: "'e"
    and openingSign fracture firstKnowledge :: "'e \<Rightarrow> bool"
  assumes "\<not> fracture jordan"
    "\<not> firstKnowledge jordan"
    "\<forall> e. openingSign e \<longrightarrow> fracture e \<or> firstKnowledge e"
  shows "\<not> openingSign jordan"
  using assms by blast

lemma knowing_beforehand_that_access_will_open_is_distinct_from_knowing_that_the_opening_is_now_effective_for_others:
  fixes before now :: "'t"
    and foresees knowsPresent accessForOthers :: "'t \<Rightarrow> bool"
  assumes "foresees before"
    "\<not> accessForOthers before"
    "accessForOthers now"
    "\<forall> t. accessForOthers t \<longrightarrow> knowsPresent t"
  shows "(foresees before \<and> knowsPresent now) \<and> before \<noteq> now"
  using assms by auto

lemma the_passion_as_the_common_cause_of_entry_excludes_the_baptismal_sign_only_if_sign_and_cause_must_occur_at_the_same_occasion:
  fixes jordan passion :: "'t"
    and signifiesEntry :: "'t \<Rightarrow> bool"
  assumes "jordan \<noteq> passion"
    "\<forall> t. signifiesEntry t \<longrightarrow> t = passion"
  shows "\<not> signifiesEntry jordan"
  using assms by blast

lemma a_common_cause_of_access_and_its_application_to_a_particular_person_supply_two_distinct_roles:
  fixes recipient waiting :: "'p"
    and applied canEnter :: "'p \<Rightarrow> bool"
    and commonCause :: "bool"
  assumes "commonCause"
    "applied recipient"
    "\<not> applied waiting"
    "\<forall> p. canEnter p \<longleftrightarrow> commonCause \<and> applied p"
  shows "(canEnter recipient \<and> \<not> canEnter waiting) \<and> \<not> (commonCause \<longrightarrow> (\<forall> p. canEnter p))"
  using assms by blast

lemma luke_conjoins_the_opening_of_heaven_with_jesuss_baptism_and_prayer:
  fixes jordan :: "'t"
    and baptized prays heavenOpened :: "'t \<Rightarrow> bool"
  assumes "baptized jordan \<and> prays jordan \<and> heavenOpened jordan"
  shows "\<exists> t. baptized t \<and> prays t \<and> heavenOpened t"
  using assms by blast

lemma prior_fullness_of_grace_rules_out_a_new_sending_only_if_every_sending_begins_a_previously_absent_indwelling:
  fixes christ :: "'p"
    and filledFromFirst sendingAtJordan :: "'p \<Rightarrow> bool"
  assumes "filledFromFirst christ"
    "\<forall> p. sendingAtJordan p \<longrightarrow> \<not> filledFromFirst p"
  shows "\<not> sendingAtJordan christ"
  using assms by blast

lemma the_spirits_visible_manifestation_on_christ_can_represent_the_gift_to_the_church_without_his_first_receiving_it_at_thirty:
  fixes christ member :: "'p"
    and signShown giftSignified priorPossession :: "'p \<Rightarrow> bool"
  assumes "signShown christ"
    "\<forall> p. signShown p \<longrightarrow> giftSignified member"
    "priorPossession christ"
  shows "giftSignified member \<and> \<not> (\<forall> p. signShown p \<longrightarrow> \<not> priorPossession p)"
proof -
  have church: "giftSignified member" by (rule a_manifestation_on_the_exemplar_can_announce_a_gift_to_others[where christ=christ and baptized=member and spiritShownOn=signShown and giftSignifiedFor=giftSignified, OF assms(1,2)])
  from church assms(1,3) show ?thesis by blast
qed

lemma the_sons_descent_in_assuming_flesh_would_prohibit_descent_language_of_the_spirit_only_if_every_such_use_named_incarnation:
  fixes son spirit :: "'p"
    and descends incarnate :: "'p \<Rightarrow> bool"
  assumes "descends son \<and> incarnate son"
    "\<not> incarnate spirit"
    "\<forall> p. descends p \<longrightarrow> incarnate p"
  shows "incarnate son \<and> \<not> descends spirit"
  using assms by blast

lemma the_doves_motion_may_signify_the_inward_gift_without_the_spirits_spatial_arrival_or_a_personal_assumption_of_the_dove:
  fixes jordan :: "'p"
    and dove :: "'s"
    and moves signifies :: "'s \<Rightarrow> 'p \<Rightarrow> bool"
    and present arrives :: "'p \<Rightarrow> bool"
    and personallyAssumed :: "'s \<Rightarrow> bool"
  assumes "moves dove jordan"
    "signifies dove jordan"
    "\<forall> p. present p"
    "\<forall> p. arrives p \<longrightarrow> \<not> present p"
    "\<not> personallyAssumed dove"
  shows "((moves dove jordan \<and> signifies dove jordan) \<and> \<not> arrives jordan) \<and> \<not> personallyAssumed dove"
proof -
  have difference: "(moves dove jordan \<and> signifies dove jordan) \<and> \<not> arrives jordan" by (rule the_doves_or_tongues_temporal_arrival_can_signify_inward_gift_without_spatial_arrival_of_the_spirit[where destination=jordan and appearance=dove and movesTo=moves and signifiesInwardGift=signifies and present=present and arrives=arrives, OF assms(1-4)])
  from difference assms(5) show ?thesis by blast
qed

lemma the_absence_of_a_visible_mission_in_later_baptism_excludes_one_in_the_exemplar_only_if_every_visible_detail_must_recur:
  fixes first later :: "'e"
    and visibleMission :: "'e \<Rightarrow> bool"
  assumes "\<not> visibleMission later"
    "visibleMission first \<longrightarrow> visibleMission later"
  shows "\<not> visibleMission first"
  using assms by blast

lemma a_visible_sign_at_the_beginning_can_warrant_assent_to_a_later_invisible_gift_without_reappearing:
  fixes first later :: "'t"
    and visible gift :: "'t \<Rightarrow> bool"
  assumes "visible first"
    "gift later \<and> \<not> visible later"
  shows "(visible first \<and> gift later) \<and> \<not> (\<forall> t. gift t \<longrightarrow> visible t)"
  using assms by blast

lemma the_same_spirit_as_source_would_require_the_same_visible_form_only_if_the_form_were_fixed_by_its_source_alone:
  fixes jordan pentecost :: "'e"
    and source :: "'e \<Rightarrow> 's"
    and form :: "'e \<Rightarrow> 'f"
    and fire :: "'f"
  assumes "source jordan = source pentecost"
    "form pentecost = fire"
    "\<forall> x y. source x = source y \<longrightarrow> form x = form y"
  shows "form jordan = fire"
proof -
  have equalForms: "form jordan = form pentecost" by (rule assms(3)[rule_format, OF assms(1)])
  from equalForms assms(2) show ?thesis by (rule trans)
qed

lemma dove_and_fire_can_signify_different_effects_of_one_spirit_on_different_occasions:
  fixes jordan pentecost :: "'e"
    and source :: "'e \<Rightarrow> 's"
    and form :: "'e \<Rightarrow> 'f"
    and dove fire :: "'f"
  assumes "source jordan = source pentecost"
    "form jordan = dove"
    "form pentecost = fire"
    "dove \<noteq> fire"
  shows "(source jordan = source pentecost \<and> form jordan \<noteq> form pentecost) \<and> \<not> (\<forall> x y. source x = source y \<longrightarrow> form x = form y)"
proof -
  have different: "form jordan \<noteq> form pentecost" using assms(2-4) by simp
  have counter: "\<not> (\<forall> x y. source x = source y \<longrightarrow> form x = form y)"
  proof
    assume universal: "\<forall> x y. source x = source y \<longrightarrow> form x = form y"
    have "form jordan = form pentecost" by (rule universal[rule_format, OF assms(1)])
    with different show False by contradiction
  qed
  from assms(1) different counter show ?thesis by blast
qed

lemma lukes_ascription_of_a_bodily_appearance_identifies_a_sensible_sign_of_the_spirit:
  fixes dove :: "'s"
    and spirit :: "'p"
    and bodily :: "'s \<Rightarrow> bool"
    and manifests :: "'s \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "bodily dove \<and> manifests dove spirit"
  shows "\<exists> s. bodily s \<and> manifests s spirit"
  using assms by blast

end
