theory Fittingness_Of_Incarnation
  imports Aquinas_Power
begin

lemma personal_union_as_highest_communication:
  fixes union :: "'mode"
  assumes personal: "achievable union" and supreme: "\<And>m. achievable m \<Longrightarrow> at_least union m"
    and fitting: "\<And>m. achievable m \<Longrightarrow> (\<forall>n. achievable n \<longrightarrow> at_least m n) \<Longrightarrow> fitting m"
  shows "\<exists>m. m = union \<and> achievable m \<and> fitting m"
  using assms by blast

datatype divine_perfection = Goodness | Wisdom | Justice | Power

lemma visible_work_discloses_the_four:
  assumes "manifests incarnation Goodness" "manifests incarnation Wisdom"
    "manifests incarnation Justice" "manifests incarnation Power"
    and purpose: "\<And>w. (\<forall>p. manifests w p) \<Longrightarrow> fitting w"
  shows "fitting incarnation"
proof (rule purpose, intro allI)
  fix p show "manifests incarnation p" using assms(1-4) by (cases p) auto
qed

lemma union_without_divine_change_or_local_confinement:
  "\<exists>(state :: bool \<Rightarrow> unit) (united :: bool \<Rightarrow> bool)
     (fitting :: bool) (owed :: bool) (present :: bool \<Rightarrow> bool \<Rightarrow> bool).
    state False = state True \<and> \<not> united False \<and> united True \<and> fitting \<and> \<not> owed \<and>
    (\<forall>place. present True place) \<and> present True False \<and> present True True"
  apply (rule exI[of _ "\<lambda>_. ()"])
  apply (rule exI[of _ "\<lambda>t. t"])
  apply (rule exI[of _ True])
  apply (rule exI[of _ False])
  apply (rule exI[of _ "\<lambda>_ _. True"])
  by simp

lemma bodily_difference_is_not_fault:
  assumes "ordered body" "\<not> ordered fault"
    "\<And>c. ordered c \<Longrightarrow> assumable c" "\<And>c. assumable c \<Longrightarrow> ordered c"
  shows "body \<noteq> fault \<and> assumable body \<and> \<not> assumable fault"
  using assms by blast

lemma best_remedy_can_have_an_alternative:
  assumes "restores inc" "restores other" "other \<noteq> inc"
    "\<And>w. restores w \<Longrightarrow> at_least inc w"
  shows "(restores inc \<and> (\<forall>w. restores w \<longrightarrow> at_least inc w)) \<and>
    \<not> (\<forall>w. restores w \<longrightarrow> w = inc)"
  using assms by blast

lemma visible_exemplar_and_adequate_mediator:
  assumes "human christ \<and> divine christ" "\<And>x. human x \<Longrightarrow> visible x"
    "\<And>x. divine x \<Longrightarrow> worthy x" "\<And>x. owes x \<Longrightarrow> human x"
    "\<And>x. able x \<Longrightarrow> divine x"
  shows "(visible christ \<and> worthy christ) \<and>
    (\<forall>x. owes x \<longrightarrow> able x \<longrightarrow> human x \<and> divine x)"
  using assms by blast

lemma accepted_satisfaction_can_fall_short_of_equivalence:
  "\<exists>(value :: bool \<Rightarrow> nat) (accepted :: bool \<Rightarrow> bool) debt.
     (\<forall>x. value x = debt \<longrightarrow> accepted x) \<and>
     accepted False \<and> value False < debt \<and> value True = debt"
  apply (rule exI[of _ "\<lambda>x. if x then 2 else 1"])
  apply (rule exI[of _ "\<lambda>_. True"])
  apply (rule exI[of _ "2::nat"])
  by simp

lemma unchanged_majesty_and_greater_reverence:
  fixes majesty knowledge reverence :: "'stage \<Rightarrow> nat"
  assumes "majesty earlier = majesty later" "knowledge earlier < knowledge later"
    "\<And>x y. majesty x = majesty y \<Longrightarrow> knowledge x < knowledge y \<Longrightarrow> reverence x < reverence y"
  shows "majesty later = majesty earlier \<and> reverence earlier < reverence later"
  using assms(1)[symmetric] assms(3)[OF assms(1,2)] by (rule conjI)

lemma grounds_for_faith_hope_and_charity:
  fixes union :: "'deed"
  assumes "speaks son saying" "is_truth son"
    "\<And>p w. is_truth p \<Longrightarrow> speaks p w \<Longrightarrow> credible w"
    "shares_our_nature union"
    "\<And>d. shares_our_nature d \<Longrightarrow> shows_love d"
    "\<And>d. shows_love d \<Longrightarrow> reason_for_hope d"
    "\<And>d. shows_love d \<Longrightarrow> reason_to_return_love d"
  shows "credible saying \<and> reason_for_hope union \<and> reason_to_return_love union"
  using assms by blast

lemma participation_supplies_the_end:
  assumes "conferred_through participation humanity" "participation = beatitude" "end_of_life beatitude"
  shows "\<exists>g. conferred_through g humanity \<and> end_of_life g"
  using assms by auto

lemma fleshlessness_is_insufficient_for_superiority:
  fixes above :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "embodied christ" "\<not> embodied spirit" "above christ spirit \<and> dignified christ"
    "\<And>x y. above x y \<Longrightarrow> \<not> above y x" "\<And>x. dignified x \<Longrightarrow> to_be_honored x"
  shows "\<not> (\<forall>x y. \<not> embodied x \<longrightarrow> embodied y \<longrightarrow> above x y) \<and> to_be_honored christ"
  using assms by blast

lemma gratuitous_union_and_humility_undercut_pride:
  fixes union :: "'gift"
  assumes "given union \<and> \<not> prior_merit union" "humble assumption_act \<and> exemplary assumption_act"
    "\<And>a. humble a \<Longrightarrow> exemplary a \<Longrightarrow> opposes_pride a"
  shows "\<not> (\<forall>g. given g \<longrightarrow> prior_merit g) \<and> opposes_pride assumption_act"
  using assms by blast

lemma finite_recompense_cannot_meet_unbounded_measure:
  fixes covers :: "'offer \<Rightarrow> nat \<Rightarrow> bool"
  assumes required: "\<And>w n. adequate w \<Longrightarrow> covers w n"
    and bound: "\<And>w. limited w \<Longrightarrow> \<exists>b. \<forall>n. covers w n \<longrightarrow> n \<le> b"
  shows "\<forall>w. limited w \<longrightarrow> \<not> adequate w"
proof (intro allI impI notI)
  fix w assume h: "limited w" and enough: "adequate w"
  from bound[OF h] obtain b where greatest: "\<forall>n. covers w n \<longrightarrow> n \<le> b" by blast
  have "covers w (Suc b)" by (rule required[OF enough])
  with greatest have "Suc b \<le> b" by blast
  then show False by simp
qed

lemma the_decreed_remedy_and_absolute_power:
  "\<exists>incarnate :: bool \<Rightarrow> bool \<Rightarrow> bool.
     (\<forall>fallen. incarnate False fallen = fallen) \<and>
     incarnate False True \<and> \<not> incarnate False False \<and> (\<exists>ord. incarnate ord False)"
  apply (rule exI[of _ "\<lambda>alternative fallen. alternative \<or> fallen"])
  by auto

lemma a_remedial_benefit_can_depend_on_the_fall:
  "\<exists>(has_light :: bool \<Rightarrow> bool) needs_instruction bodily_remedy_fits.
     has_light False \<and> \<not> has_light True \<and> (\<forall>w. needs_instruction w = (\<not> has_light w)) \<and>
     (\<forall>w. bodily_remedy_fits w = needs_instruction w) \<and> bodily_remedy_fits True \<and> \<not> bodily_remedy_fits False"
  apply (rule exI[of _ "\<lambda>fallen. \<not> fallen"])
  apply (rule exI[of _ "\<lambda>fallen. fallen"])
  apply (rule exI[of _ "\<lambda>fallen. fallen"])
  by simp

lemma natural_fulfillment_leaves_room_for_elevation:
  assumes "\<And>g. naturally_due g \<Longrightarrow> bestowed g" "\<exists>g. possible g \<and> \<not> bestowed g"
  shows "\<exists>g. possible g \<and> \<not> naturally_due g \<and> \<not> bestowed g"
  using assms by blast

lemma created_capacity_from_alternative_fitting_orders:
  assumes different: "other \<noteq> chosen" and good: "fitting other"
    and scope: "\<forall>x. fitting x \<longrightarrow> possible x" and actual: "\<forall>x. made x \<longrightarrow> x = chosen"
    and given: "\<And>x. naturally_due x \<Longrightarrow> made x"
  shows "\<exists>x. possible x \<and> \<not> naturally_due x \<and> \<not> made x"
proof -
  have alternate: "\<exists>x. possible x \<and> \<not> made x"
    by (rule other_fitting_orders_are_within_divine_power[where chosen=chosen and other=other and fitting=fitting])
       (fact different, fact good, fact scope, fact actual)
  show ?thesis by (rule natural_fulfillment_leaves_room_for_elevation[OF given alternate])
qed

lemma revelation_of_effect_can_leave_its_cause_unknown:
  "\<exists>knows :: bool \<Rightarrow> bool \<Rightarrow> bool.
     knows True True \<and> knows True False \<and> knows False True \<and> \<not> knows False False"
  apply (rule exI[of _ "\<lambda>divine effect. divine \<or> effect"])
  by simp

lemma a_decreed_end_can_include_its_means:
  assumes "\<And>w. appointed w \<Longrightarrow> reached w \<Longrightarrow> means w"
  shows "\<forall>w. appointed w \<longrightarrow> \<not> means w \<longrightarrow> \<not> reached w"
  using assms by blast

lemma priority_by_extent_with_greater_personal_intensity:
  fixes inherited_intensity actual_intensity :: nat
  assumes "\<And>p. inherited p" "\<And>p. actual p \<Longrightarrow> p = agent" "another \<noteq> agent"
    "inherited_intensity < actual_intensity"
  shows "(\<forall>p. actual p \<longrightarrow> inherited p) \<and> (\<exists>p. inherited p \<and> \<not> actual p) \<and>
    inherited_intensity < actual_intensity"
  using assms by blast

lemma universal_sufficiency_and_particular_reception:
  "\<exists>(offered :: bool \<Rightarrow> bool) adheres receives.
     (\<forall>p. offered p) \<and> (\<forall>p. receives p = (offered p \<and> adheres p)) \<and>
     receives True \<and> \<not> receives False \<and> offered False"
  apply (rule exI[of _ "\<lambda>_. True"])
  apply (rule exI[of _ "\<lambda>p. p"])
  apply (rule exI[of _ "\<lambda>p. p"])
  by simp

lemma temporal_pain_and_final_loss_are_compatible:
  "\<exists>(pain :: bool \<Rightarrow> bool) loss. pain False \<and> \<not> pain True \<and> loss True"
  apply (rule exI[of _ "\<lambda>final. \<not> final"])
  apply (rule exI[of _ "\<lambda>final. final"])
  by simp

lemma preparation_and_completion_bound_the_advent:
  fixes fall preparation coming glory :: nat
  assumes "fall < preparation" "preparation \<le> coming" "coming < glory"
  shows "fall < coming \<and> coming < glory \<and> coming \<noteq> fall \<and> coming \<noteq> glory"
  using assms by arith

lemma charity_and_the_time_of_treatment:
  assumes "can_give now \<and> in_need now" "\<not> receives_well now" "receives_well prepared"
    "\<And>t. appropriate t = (can_give t \<and> in_need t \<and> receives_well t)"
    "can_give prepared \<and> in_need prepared"
  shows "(can_give now \<and> in_need now \<and> \<not> appropriate now) \<and> appropriate prepared"
  using assms by blast

lemma a_responsive_city_blocks_the_explanation:
  assumes "would_repent tyre" "\<not> saw_signs tyre"
  shows "\<not> (\<forall>c. \<not> saw_signs c \<longrightarrow> \<not> would_repent c)"
  using assms by blast

lemma heralds_and_enduring_fervor_constrain_timing:
  fixes herald coming end_time endurance :: nat
  assumes "herald < coming" "coming + endurance < end_time \<Longrightarrow> \<not> fervent_at_end" "fervent_at_end"
  shows "0 < coming \<and> end_time \<le> coming + endurance"
  using assms by arith

lemma delaying_beyond_the_loss_of_reverence:
  assumes alternatives: "\<And>p. preserves p \<Longrightarrow> earlier_remedy \<or> (received_law p \<and> kept_law p)"
    and failure: "\<And>p. received_law p \<Longrightarrow> \<not> kept_law p"
  shows "(\<not> earlier_remedy \<longrightarrow> (\<forall>p. \<not> preserves p)) \<and>
    ((\<exists>p. preserves p) \<longrightarrow> earlier_remedy)"
  using assms by blast

lemma faith_after_the_event_requires_time_to_remain:
  fixes last_time event :: nat assumes "\<exists>t. event < t \<and> t \<le> last_time"
  shows "event < last_time" using assms by auto

lemma age_by_chronology_and_vigor:
  "\<exists>(age :: bool \<Rightarrow> nat) (vigor :: bool \<Rightarrow> nat). age True = 6 \<and> vigor False < vigor True \<and>
    \<not> (\<forall>x y. age x < age y \<longrightarrow> vigor y \<le> vigor x)"
  apply (rule exI[of _ "\<lambda>era. if era then 6 else 5"])
  apply (rule exI[of _ "\<lambda>era. if era then 2 else 1"])
  by (auto split: if_splits)

lemma judgment_without_prior_remission:
  assumes "\<And>p. guilty p" "\<And>p. guilty p \<Longrightarrow> saved p \<Longrightarrow> remitted p"
    "\<And>p. \<not> remitted p"
  shows "\<forall>p. \<not> saved p" using assms by blast

end
