theory The_Angles_Of_A_Triangle_And_The_Act_Of_Reasoning
  imports Moral_Delight_Effects The_Flute_And_The_Contrary_Rest Perceiving_The_Good_Already_Possessed
begin

lemma enjoyment_of_a_proof_can_help_the_act_of_reasoning_through_attention:
  fixes enjoys attends aided blocked :: "'a \<Rightarrow> bool"
  assumes joy: "enjoys proofAct" and attention: "\<forall>a. enjoys a \<longrightarrow> attends a"
    and exercise: "\<forall>a. attends a \<longrightarrow> aided a" and success: "\<And>a. aided a \<Longrightarrow> \<not> blocked a"
  shows "(aided proofAct \<and> \<not> blocked proofAct) \<and> \<not> (\<forall>a. enjoys a \<longrightarrow> blocked a)"
proof -
  have assisted: "aided proofAct" by (rule proper_pleasure_supports_reason_by_attention[where enjoys=enjoys and attends=attends and aided=aided and reasoning=proofAct, OF joy attention exercise])
  from assisted success joy show ?thesis by blast
qed

lemma distraction_can_interrupt_a_geometrical_argument_while_its_angle_sum_still_follows:
  fixes enjoysMusic listening attentive followsArgument :: "'t \<Rightarrow> bool" and a b c exterior :: nat
  assumes music: "enjoysMusic now" and occupied: "\<And>t. enjoysMusic t \<Longrightarrow> listening t"
    and interferes: "\<And>t. listening t \<Longrightarrow> \<not> attentive t" and needs: "\<And>t. followsArgument t \<Longrightarrow> attentive t"
    and exteriorAngle: "a+b = exterior" and straight: "exterior+c=180"
  shows "\<not> followsArgument now \<and> a+b+c=180"
proof -
  have prior: "enjoysMusic now \<and> \<not> followsArgument now \<and> \<not> (\<forall>t. enjoysMusic t \<longrightarrow> followsArgument t)"
    by (rule a_welcome_competing_activity_can_exclude_the_attention_needed_for_an_argument[where now=now and enjoysMusic=enjoysMusic and listening=listening and attentive=attentive and followsArgument=followsArgument, OF music occupied interferes needs])
  from prior exteriorAngle straight show ?thesis by simp
qed

lemma the_loss_of_a_right_practical_estimate_need_not_reverse_assent_to_the_angle_sum:
  "\<exists>(pleasureOutOfOrder::bool \<Rightarrow> bool) seesPracticalEnd assentsToGeometry.
    (\<forall>t. pleasureOutOfOrder t \<longrightarrow> \<not> seesPracticalEnd t) \<and> (seesPracticalEnd False \<and> assentsToGeometry False) \<and>
    (pleasureOutOfOrder True \<and> \<not> seesPracticalEnd True \<and> assentsToGeometry True) \<and>
    \<not> (\<forall>t. \<not> seesPracticalEnd t \<longrightarrow> \<not> assentsToGeometry t)"
  by (rule exI[of _ id], rule exI[of _ Not], rule exI[of _ "\<lambda>_. True"]) (simp add: all_bool_eq ex_bool_eq)

lemma rest_of_appetite_in_a_good_need_not_imply_quiet_in_the_bodily_powers:
  "\<exists>(atRest::bool \<Rightarrow> bool) bodilyQuiet reasonAided.
    (atRest False \<and> \<not> bodilyQuiet False \<and> \<not> reasonAided False) \<and>
    (atRest True \<and> bodilyQuiet True \<and> reasonAided True) \<and> \<not> (\<forall>t. atRest t \<longrightarrow> bodilyQuiet t)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ id]) (simp add: all_bool_eq ex_bool_eq)

lemma an_apprehension_can_cause_pleasure_which_later_interrupts_a_condition_of_reasoning:
  assumes "apprehends earlier" "\<And>t. apprehends t \<Longrightarrow> delights t" "delights earlier \<Longrightarrow> disturbed later"
    "\<And>t. disturbed t \<Longrightarrow> \<not> imagines t" "\<And>t. reasons t \<Longrightarrow> imagines t"
  shows "(delights earlier \<and> disturbed later \<and> \<not> reasons later) \<and> \<not> (\<forall>t. disturbed t \<longrightarrow> reasons t)"
  using assms by blast

lemma the_completion_delight_superadds_to_an_act_is_compatible_with_production_in_one_direction:
  fixes produces completes soughtFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes operation: "produces activity joy" and rest: "completes joy activity"
    and asym: "\<And>x y. produces x y \<Longrightarrow> \<not> produces y x" and motive: "\<not> soughtFor activity joy"
  shows "activity \<noteq> joy \<and> (completes joy activity \<and> \<not> produces joy activity) \<and> \<not> (\<forall>x y. completes y x \<longrightarrow> soughtFor x y)"
proof -
  have distinct: "activity \<noteq> joy \<and> completes joy activity \<and> \<not> produces joy activity"
    by (rule an_operation_can_cause_delight_and_be_perfected_by_it_without_identity_or_reversed_causation[where activity=activity and pleasure=joy and causes=produces and completes=completes, OF operation rest asym])
  from distinct motive show ?thesis by blast
qed

lemma one_who_rejoices_in_an_activity_can_perform_it_carefully_without_delight_initiating_it:
  fixes enjoys attends diligent startsThroughDelight :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes joy: "enjoys p a" and attentive: "\<forall>x y. enjoys x y \<longrightarrow> attends x y"
    and execution: "\<forall>x y. attends x y \<longrightarrow> diligent x y" and prior: "\<not> startsThroughDelight p a"
  shows "diligent p a \<and> \<not> (\<forall>x y. diligent x y \<longrightarrow> startsThroughDelight x y)"
proof -
  have work: "diligent p a" by (rule delight_indirectly_perfects_operation[where p=p and act=a and enjoys=enjoys and attendsCarefully=attends and performsDiligently=diligent, OF joy attentive execution])
  from work prior show ?thesis by blast
qed

lemma the_operation_strengthened_by_a_pleasure_can_differ_from_the_one_it_impedes:
  assumes "strengthened own" "impeded other" "\<And>a. strengthened a \<Longrightarrow> \<not> impeded a"
  shows "own \<noteq> other \<and> strengthened own \<and> impeded other \<and> \<not> (\<forall>a. impeded a \<longrightarrow> strengthened a)"
  using assms by blast

lemma a_completion_of_an_act_can_be_distinct_from_its_habit_and_the_end_for_which_it_was_chosen:
  "\<exists>(habit::nat) act relish purpose (makesPossible::nat \<Rightarrow> nat \<Rightarrow> bool) completes chosenFor.
    (habit \<noteq> relish \<and> act \<noteq> relish \<and> purpose \<noteq> relish) \<and>
    (makesPossible habit act \<and> completes relish act \<and> chosenFor act purpose) \<and>
    (\<not> makesPossible relish act \<and> \<not> chosenFor act relish)"
  by (rule exI[of _ 0], rule exI[of _ 1], rule exI[of _ 2], rule exI[of _ 3],
    rule exI[of _ "\<lambda>a b. a=0 \<and> b=1"], rule exI[of _ "\<lambda>a b. a=2 \<and> b=1"], rule exI[of _ "\<lambda>a b. a=1 \<and> b=3"]) simp

end
