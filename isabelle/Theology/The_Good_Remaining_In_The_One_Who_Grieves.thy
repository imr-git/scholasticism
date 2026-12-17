theory The_Good_Remaining_In_The_One_Who_Grieves
  imports Moral_Sorrow_Value Force_Consent_And_Fear Lombard_First_Evil_And_Privation_Arguments
begin

lemma the_loss_of_repose_and_the_fitting_rejection_of_an_evil_can_belong_to_one_response:
  fixes present recognizes rejects sorrows rests fitting :: "'e \<Rightarrow> bool"
  assumes evil: "present injury" and awareness: "recognizes injury" and refusal: "rejects injury"
    and absence: "\<forall>e. \<not> sorrows e \<longrightarrow> \<not> recognizes e \<or> \<not> rejects e"
    and disturbance: "\<And>e. sorrows e \<Longrightarrow> \<not> rests e"
    and due: "\<And>e. present e \<Longrightarrow> recognizes e \<Longrightarrow> rejects e \<Longrightarrow> fitting e"
  shows "(sorrows injury \<and> \<not> rests injury \<and> fitting injury) \<and> \<not> (\<forall>e. \<not> rests e \<longrightarrow> \<not> fitting e)"
  using sorrow_fitting_given_an_evil[where recognizes=recognizes and rejects=rejects and sorrows=sorrows and e=injury, OF awareness refusal absence] assms by blast

lemma the_mourning_itself_can_attest_a_good_surviving_the_loss:
  fixes heldBefore heldAfter :: "'g \<Rightarrow> bool"
  assumes sorrow: "grieves" and privation: "\<not> (\<exists>g. heldAfter g) \<Longrightarrow> \<not> grieves"
    and injury: "harmed" and intact: "(\<forall>g. heldBefore g \<longrightarrow> heldAfter g) \<longrightarrow> \<not> harmed"
  shows "\<exists>lost remaining. heldBefore lost \<and> \<not> heldAfter lost \<and> heldAfter remaining \<and> lost \<noteq> remaining"
proof -
  have survival: "\<exists>g. heldAfter g" using privation sorrow by blast
  from corruption_that_harms_a_surviving_nature_distinguishes_a_lost_good_from_a_remaining_good[where heldBefore=heldBefore and heldAfter=heldAfter and harm=harmed, OF injury intact survival] show ?thesis .
qed

lemma censure_of_delight_in_wrongdoing_requires_a_norm_to_commend_the_contrary_sorrow:
  "(\<exists>grievesOverDeed rejectsItsWrong :: bool \<Rightarrow> bool. grievesOverDeed False \<and> \<not> rejectsItsWrong False \<and> grievesOverDeed True \<and> rejectsItsWrong True) \<and>
   (\<forall>(person :: 't) (wrongdoer :: 't \<Rightarrow> bool) (grieves :: 't \<Rightarrow> bool) (refusesDeed :: 't \<Rightarrow> bool) (fitting :: 't \<Rightarrow> bool).
    wrongdoer person \<longrightarrow> grieves person \<longrightarrow> refusesDeed person \<longrightarrow> (\<forall>t. wrongdoer t \<longrightarrow> grieves t \<longrightarrow> refusesDeed t \<longrightarrow> fitting t) \<longrightarrow> fitting person)"
proof
  show "\<exists>grievesOverDeed rejectsItsWrong :: bool \<Rightarrow> bool. grievesOverDeed False \<and> \<not> rejectsItsWrong False \<and> grievesOverDeed True \<and> rejectsItsWrong True"
    by (rule exI[of _ "\<lambda>t. True"], rule exI[of _ "\<lambda>t. t"], simp)
qed blast

lemma conditional_approval_of_shame_can_follow_the_same_order_as_jettison_in_a_storm:
  fixes chooses refuses :: "'s \<Rightarrow> 'a \<Rightarrow> bool" and shameDue :: "bool \<Rightarrow> bool"
  assumes actual: "chooses storm cargo" and otherwise: "refuses calm cargo"
    and opposition: "\<forall>s a. refuses s a \<longrightarrow> \<not> chooses s a" and givenFault: "shameDue True" and innocence: "\<not> shameDue False"
  shows "(chooses storm cargo \<and> \<not> (\<forall>s. chooses s cargo)) \<and> (shameDue True \<and> \<not> (\<forall>s. shameDue s))"
  using a_mixed_choice_retains_the_actual_course_and_the_qualified_refusal[where storm=storm and calm=calm and cargo=cargo and chooses=chooses and refuses=refuses, OF actual otherwise opposition] givenFault innocence by blast

lemma avoiding_injury_is_compatible_with_valuing_the_power_to_detect_it:
  fixes rejectsHarm valuesDiscernment avoidsDiscernment :: "'t \<Rightarrow> bool"
  assumes "rejectsHarm bodily \<and> rejectsHarm inward" "valuesDiscernment bodily \<and> valuesDiscernment inward"
    "\<And>e. valuesDiscernment e \<Longrightarrow> \<not> avoidsDiscernment e"
  shows "(rejectsHarm bodily \<and> \<not> avoidsDiscernment bodily) \<and> (rejectsHarm inward \<and> \<not> avoidsDiscernment inward) \<and> \<not> (\<forall>e. rejectsHarm e \<longrightarrow> avoidsDiscernment e)"
  using assms by blast

end
