theory Aquinas_SupplementCommunionAndCorrection
  imports Aquinas_SupplementScopeOfJurisdiction Lombard_Remission_And_Power_Of_The_Keys_Arguments
begin

lemma prayer_offered_for_an_outsider_would_counter_a_definition_excluding_all_prayer_for_the_censured:
  fixes outsider :: "'e"
    and outside prayedFor :: "'e \<Rightarrow> bool"
  assumes "outside outsider"
      "prayedFor outsider"
  shows "\<not> ((\<forall> x. outside x \<longrightarrow> \<not> prayedFor x))"
  using assms by blast

lemma classification_of_censure_as_penalty_excludes_loss_of_prayer_only_if_every_loss_is_a_fault_of_the_same_kind:
  fixes censure :: "'e"
    and isFault cutsOffCommonSuffrages :: "'e \<Rightarrow> bool"
  assumes "\<not> isFault censure"
      "(\<forall> x. cutsOffCommonSuffrages x \<longrightarrow> isFault x)"
  shows "\<not> cutsOffCommonSuffrages censure"
  using assms by blast

lemma the_claim_that_every_spiritual_fruit_is_a_suffrage_requires_excluding_other_spiritual_sources:
  fixes sacramentalFruit :: "'e"
    and spiritualFruit fromSuffrage :: "'e \<Rightarrow> bool"
  assumes "spiritualFruit sacramentalFruit"
      "\<not> fromSuffrage sacramentalFruit"
  shows "\<not> ((\<forall> x. spiritualFruit x \<longrightarrow> fromSuffrage x))"
  using assms by blast

lemma minor_censure_counters_a_definition_of_every_censure_by_loss_of_common_suffrages:
  fixes minor :: "'e"
    and censure losesSuffrages :: "'e \<Rightarrow> bool"
  assumes "censure minor"
      "\<not> losesSuffrages minor"
  shows "\<not> ((\<forall> x. censure x \<longrightarrow> losesSuffrages x))"
  using assms by blast

lemma intending_a_persons_conversion_and_including_the_person_in_common_member_prayers_are_distinct:
  fixes person :: "'e"
    and targetOfConversionPrayer includedAsMember :: "'e \<Rightarrow> bool"
  assumes "targetOfConversionPrayer person"
      "\<not> includedAsMember person"
  shows "\<not> ((\<forall> x. targetOfConversionPrayer x \<longrightarrow> includedAsMember x))"
  using assms by blast

lemma an_unjustly_censured_person_can_retain_charity_while_outside_the_intention_of_public_suffrages:
  fixes person :: "'e"
    and unitedByCharity includedInSharedIntention :: "'e \<Rightarrow> bool"
  assumes "unitedByCharity person"
      "\<not> includedInSharedIntention person"
  shows "\<not> ((\<forall> x. unitedByCharity x \<longrightarrow> includedInSharedIntention x))"
  using assms by blast

lemma sacramental_reception_and_fellowship_can_bear_spiritual_fruit_as_well_as_common_suffrages:
  fixes sacrament fellowship suffrage :: "'e"
    and spiritualFruit :: "'f \<Rightarrow> bool"
    and fruitOf :: "'e \<Rightarrow> 'f"
    and differsInSource :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "spiritualFruit (fruitOf sacrament)"
      "spiritualFruit (fruitOf fellowship)"
      "differsInSource sacrament suffrage \<and> differsInSource fellowship suffrage"
  shows "(\<exists> x y. spiritualFruit (fruitOf x) \<and> spiritualFruit (fruitOf y) \<and> differsInSource x suffrage \<and> differsInSource y suffrage)"
  using assms by blast

lemma exclusion_from_sacramental_participation_without_loss_of_fellowship_is_only_partial_separation:
  fixes subject :: "'e"
    and sacramentalParticipation faithfulFellowship fullyCutOff :: "'e \<Rightarrow> bool"
  assumes "\<not> sacramentalParticipation subject"
      "faithfulFellowship subject"
      "(\<forall> x. fullyCutOff x \<longrightarrow> \<not> faithfulFellowship x)"
  shows "\<not> sacramentalParticipation subject \<and> \<not> fullyCutOff subject"
  using assms by blast

lemma the_pauline_prohibition_would_exclude_every_censure_only_if_each_fell_under_the_prohibited_kind_of_cursing:
  fixes censure :: "'e"
    and forbiddenCurse permissible :: "'e \<Rightarrow> bool"
  assumes "forbiddenCurse censure"
      "(\<forall> x. forbiddenCurse x \<longrightarrow> \<not> permissible x)"
  shows "\<not> permissible censure"
  using assms by blast

lemma michaels_restraint_transfers_to_a_human_case_only_if_the_relevant_prospects_for_correction_are_equal:
  fixes devil human :: "'e"
    and shouldReceiveCensure :: "'e \<Rightarrow> bool"
    and relevantlyLike :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> shouldReceiveCensure devil"
      "relevantlyLike devil human"
      "(\<forall> x y. relevantlyLike x y \<longrightarrow> shouldReceiveCensure y \<longrightarrow> shouldReceiveCensure x)"
  shows "\<not> shouldReceiveCensure human"
  using assms by blast

lemma a_ban_on_handing_over_anyone_who_can_recover_would_exclude_censure_of_the_living:
  fixes offender :: "'e"
    and recoveryPossible handedOver canCensure :: "'e \<Rightarrow> bool"
  assumes "recoveryPossible offender"
      "(\<forall> x. recoveryPossible x \<longrightarrow> \<not> handedOver x)"
      "(\<forall> x. canCensure x \<longrightarrow> handedOver x)"
  shows "\<not> canCensure offender"
  using assms by blast

lemma a_particular_apostolic_command_is_incompatible_with_a_universal_prohibition_of_censure:
  fixes corinthianCase :: "'e"
    and apostolicallyCommanded permissible :: "'e \<Rightarrow> bool"
  assumes "apostolicallyCommanded corinthianCase"
      "(\<forall> x. apostolicallyCommanded x \<longrightarrow> permissible x)"
  shows "\<not> ((\<forall> x. \<not> permissible x))"
  using assms by blast

lemma the_gospel_response_to_persistent_refusal_underwrites_treating_the_person_as_outside:
  fixes person :: "'e"
    and refusesChurch treatedAsOutsider :: "'e \<Rightarrow> bool"
  assumes "refusesChurch person"
      "(\<forall> x. refusesChurch x \<longrightarrow> treatedAsOutsider x)"
  shows "treatedAsOutsider person"
  using assms by blast

lemma a_corrective_harm_can_have_a_good_end_under_the_medical_analogy:
  fixes incision :: "'e"
    and presentlyPainful intendedForCure endsInHarm :: "'e \<Rightarrow> bool"
  assumes "presentlyPainful incision"
      "intendedForCure incision"
      "(\<forall> x. intendedForCure x \<longrightarrow> \<not> endsInHarm x)"
  shows "presentlyPainful incision \<and> \<not> endsInHarm incision"
  using assms by blast

lemma incorrigibility_withdraws_the_condition_for_imposing_a_remedy_capable_of_benefiting_the_subject:
  fixes devil :: "'e"
    and corrigible canBenefitFromCensure :: "'e \<Rightarrow> bool"
  assumes "\<not> corrigible devil"
      "(\<forall> x. canBenefitFromCensure x \<longrightarrow> corrigible x)"
  shows "\<not> canBenefitFromCensure devil"
  using assms by blast

lemma loss_of_special_protection_does_not_remove_universal_providence_or_make_reconciliation_impossible:
  fixes censured :: "'e"
    and speciallyProtected underProvidence canBeRestored :: "'e \<Rightarrow> bool"
  assumes "\<not> speciallyProtected censured"
      "underProvidence censured"
      "canBeRestored censured"
  shows "\<not> speciallyProtected censured \<and> underProvidence censured \<and> canBeRestored censured"
  using assms by blast

lemma the_distinct_uses_of_suffrages_explain_the_masters_three_losses_while_providence_and_possible_return_remain:
  fixes earlier excluded :: "'condition" and alreadyInGrace :: bool
    and deserved lacksSuffrages specialProtection underProvidence recoverable :: "'condition \<Rightarrow> bool"
    and aid growthAid acquisitionAid guarding adversaryScope :: "'condition \<Rightarrow> nat"
  assumes justSentence: "deserved excluded"
    and interruption: "\<forall>s. deserved s \<longrightarrow> lacksSuffrages s"
    and firstLoss: "\<forall>s. lacksSuffrages s \<longrightarrow> aid s < aid earlier"
    and secondLoss: "\<forall>s. lacksSuffrages s \<longrightarrow> guarding s < guarding earlier"
    and thirdLoss: "\<forall>s. lacksSuffrages s \<longrightarrow> adversaryScope earlier < adversaryScope s"
    and increase: "alreadyInGrace \<longrightarrow> (\<forall>s. aid s = growthAid s)"
    and receiving: "\<not> alreadyInGrace \<longrightarrow> (\<forall>s. aid s = acquisitionAid s)"
    and particular: "\<forall>s. lacksSuffrages s \<longrightarrow> \<not> specialProtection s"
    and universal: "\<forall>s. underProvidence s" and correction: "recoverable excluded"
  shows "((alreadyInGrace \<longrightarrow> growthAid excluded < growthAid earlier) \<and>
          (\<not> alreadyInGrace \<longrightarrow> acquisitionAid excluded < acquisitionAid earlier)) \<and>
         (guarding excluded < guarding earlier \<and> adversaryScope earlier < adversaryScope excluded) \<and>
         (\<not> specialProtection excluded \<and> underProvidence excluded \<and> recoverable excluded) \<and>
         \<not> (\<forall>s. lacksSuffrages s \<longrightarrow> \<not> underProvidence s)"
proof -
  note reading = the_masters_three_losses_under_a_deserved_exclusion_distinguish_reduced_help_from_increased_permission_to_assail[where before=earlier and exclusion=excluded and deserved=deserved and lacksSuffrages=lacksSuffrages and assistance=aid and safeguard=guarding and scopeOfAdversary=adversaryScope, OF justSentence interruption firstLoss secondLoss thirdLoss]
  have absent: "lacksSuffrages excluded" and lessAid: "aid excluded < aid earlier" using reading by blast+
  have withdrawn: "\<not> specialProtection excluded" and kept: "underProvidence excluded" using absent particular universal by blast+
  note limits = loss_of_special_protection_does_not_remove_universal_providence_or_make_reconciliation_impossible[where censured=excluded and speciallyProtected=specialProtection and underProvidence=underProvidence and canBeRestored=recoverable, OF withdrawn kept correction]
  have forGrowth: "alreadyInGrace \<longrightarrow> growthAid excluded < growthAid earlier" using increase lessAid by metis
  have forReceiving: "\<not> alreadyInGrace \<longrightarrow> acquisitionAid excluded < acquisitionAid earlier" using receiving lessAid by metis
  show ?thesis using reading limits forGrowth forReceiving by blast
qed

end
