theory Aquinas_SupplementDissolutionOfBetrothal
  imports Aquinas_SupplementDiscretionAndRatification
begin

lemma entry_into_religion_would_violate_a_previous_promise_if_self_dedication_transferred_an_already_alienated_good:
  fixes promisedMoney personalDedication :: "'e"
    and alreadyAssigned mayOfferElsewhere :: "'e \<Rightarrow> bool"
  assumes "alreadyAssigned promisedMoney"
      "alreadyAssigned promisedMoney \<longrightarrow> alreadyAssigned personalDedication"
      "(\<forall> x. alreadyAssigned x \<longrightarrow> \<not> mayOfferElsewhere x)"
  shows "\<not> mayOfferElsewhere personalDedication"
  using assms by blast

lemma the_requirement_to_wait_depends_on_the_continuation_of_doubt_about_the_absent_party:
  fixes absentParty :: "'e"
    and uncertain mustWait :: "'e \<Rightarrow> bool"
  assumes "uncertain absentParty"
      "(\<forall> x. uncertain x \<longrightarrow> mustWait x)"
  shows "mustWait absentParty"
  using assms by blast

lemma loss_after_illness_would_be_unjust_punishment_if_every_adverse_consequence_were_a_new_penalty:
  fixes illParty :: "'e"
    and lossFromIllness newlyPunished justLoss :: "'e \<Rightarrow> bool"
  assumes "lossFromIllness illParty"
      "(\<forall> x. lossFromIllness x \<longrightarrow> newlyPunished x)"
      "(\<forall> x. newlyPunished x \<longrightarrow> \<not> justLoss x)"
  shows "\<not> justLoss illParty"
  using assms by blast

lemma a_change_of_affinity_would_be_excluded_as_a_ground_if_it_punished_the_other_party_for_someone_elses_fault:
  fixes innocentParty :: "'e"
    and losesExpectedUnion punishedForAnother permissible :: "'e \<Rightarrow> bool"
  assumes "losesExpectedUnion innocentParty"
      "(\<forall> x. losesExpectedUnion x \<longrightarrow> punishedForAnother x)"
      "(\<forall> x. punishedForAnother x \<longrightarrow> \<not> permissible x)"
  shows "\<not> permissible innocentParty"
  using assms by blast

lemma mutual_release_would_be_excluded_if_retracting_a_promise_were_always_fickleness:
  fixes mutualRelease :: "'e"
    and retracts fickle tolerated :: "'e \<Rightarrow> bool"
  assumes "retracts mutualRelease"
      "(\<forall> x. retracts x \<longrightarrow> fickle x)"
      "(\<forall> x. fickle x \<longrightarrow> \<not> tolerated x)"
  shows "\<not> tolerated mutualRelease"
  using assms by blast

lemma the_absence_of_present_marital_rights_excludes_any_breach_only_if_the_promise_protects_no_future_fidelity:
  fixes interval :: "'e"
    and presentMaritalRight violatesPromise :: "'e \<Rightarrow> bool"
  assumes "\<not> presentMaritalRight interval"
      "(\<forall> x. violatesPromise x \<longrightarrow> presentMaritalRight x)"
  shows "\<not> violatesPromise interval"
  using assms by blast

lemma the_priority_of_an_earlier_sale_transfers_to_a_betrothal_only_if_a_present_marriage_is_of_the_same_kind_as_an_earlier_promise:
  fixes earlierPromise laterMarriage :: "'e"
    and sameContractKind displaces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sameContractKind earlierPromise laterMarriage"
      "(\<forall> x y. sameContractKind x y \<longrightarrow> \<not> displaces y x)"
  shows "\<not> displaces laterMarriage earlierPromise"
  using assms by blast

lemma absence_of_a_true_earlier_promise_precludes_strict_dissolution_of_that_promise:
  fixes arrangement :: "'e"
    and trueBetrothal strictlyDissolved :: "'e \<Rightarrow> bool"
  assumes "\<not> trueBetrothal arrangement"
      "(\<forall> x. strictlyDissolved x \<longrightarrow> trueBetrothal x)"
  shows "\<not> strictlyDissolved arrangement"
  using assms by blast

datatype historical_ground_to_end_betrothal = GroundReligiousLife | GroundDistantDeparture | GroundSubsequentIllness | GroundInterveningAffinity | GroundMutualRelease | GroundInfidelity | GroundPresentMarriageElsewhere | GroundDefectOfAge
fun operates_by_law_itself :: "historical_ground_to_end_betrothal \<Rightarrow> bool" where
  "operates_by_law_itself GroundReligiousLife = True" |
  "operates_by_law_itself GroundDistantDeparture = False" |
  "operates_by_law_itself GroundSubsequentIllness = False" |
  "operates_by_law_itself GroundInterveningAffinity = False" |
  "operates_by_law_itself GroundMutualRelease = False" |
  "operates_by_law_itself GroundInfidelity = False" |
  "operates_by_law_itself GroundPresentMarriageElsewhere = True" |
  "operates_by_law_itself GroundDefectOfAge = False"

lemma the_eight_discussed_grounds_partition_into_two_automatic_cases_and_six_for_ecclesial_judgment:
  "(operates_by_law_itself g \<longleftrightarrow> g = GroundReligiousLife \<or> g = GroundPresentMarriageElsewhere) \<and>
   (\<not> operates_by_law_itself g \<longleftrightarrow> g \<noteq> GroundReligiousLife \<and> g \<noteq> GroundPresentMarriageElsewhere)"
  by (cases g) simp_all

lemma religious_profession_terminates_the_preliminary_spiritual_undertaking_under_the_spiritual_death_analogy:
  fixes profession :: "'e"
    and spiritualDeath releasesPreliminaryPromise :: "'e \<Rightarrow> bool"
  assumes "spiritualDeath profession"
      "(\<forall> x. spiritualDeath x \<longrightarrow> releasesPreliminaryPromise x)"
  shows "releasesPreliminaryPromise profession"
  using assms by blast

lemma missing_the_appointed_time_can_release_the_innocent_party_without_excusing_the_person_who_caused_the_breach:
  fixes innocent defaulter :: "'e"
    and timelyOnOwnSide causedBreach freeToMarry owesPenance :: "'e \<Rightarrow> bool"
  assumes "timelyOnOwnSide innocent \<and> causedBreach defaulter"
      "(\<forall> x. timelyOnOwnSide x \<longrightarrow> freeToMarry x)"
      "(\<forall> x. causedBreach x \<longrightarrow> owesPenance x)"
  shows "freeToMarry innocent \<and> owesPenance defaulter"
  using assms by blast

lemma suffering_a_loss_through_a_prior_affliction_does_not_of_itself_identify_an_additional_penalty:
  fixes caseOfIllness :: "'e"
    and seriousChange exposesToLoss imposedAsPunishment :: "'e \<Rightarrow> bool"
  assumes "seriousChange caseOfIllness"
      "(\<forall> x. seriousChange x \<longrightarrow> exposesToLoss x)"
      "\<not> imposedAsPunishment caseOfIllness"
  shows "\<not> ((\<forall> x. exposesToLoss x \<longrightarrow> imposedAsPunishment x))"
  using assms by blast

lemma a_later_impediment_can_block_the_prospective_effect_of_a_promise_without_denoting_a_defect_at_its_origin:
  fixes earlier laterTime :: "'e"
    and impediment mayMarryUnderPromise :: "'e \<Rightarrow> bool"
  assumes "\<not> impediment earlier \<and> impediment laterTime"
      "(\<forall> t. mayMarryUnderPromise t \<longrightarrow> \<not> impediment t)"
  shows "\<not> impediment earlier \<and> \<not> mayMarryUnderPromise laterTime"
  using assms by blast

lemma a_legitimate_mutual_release_after_changed_expectations_refutes_the_claim_that_every_retraction_is_fickle:
  fixes caseOfRelease :: "'e"
    and mutuallyRetracted supportedByDecretal fickle :: "'e \<Rightarrow> bool"
  assumes "mutuallyRetracted caseOfRelease"
      "supportedByDecretal caseOfRelease"
      "(\<forall> x. supportedByDecretal x \<longrightarrow> \<not> fickle x)"
  shows "\<not> ((\<forall> x. mutuallyRetracted x \<longrightarrow> fickle x))"
  using assms by blast

lemma the_loss_of_reason_to_trust_future_fidelity_can_exist_before_any_present_marital_right:
  fixes caseAtIssue :: "'e"
    and presentMaritalRight reasonableSuspicion maySeekRelease :: "'e \<Rightarrow> bool"
  assumes "\<not> presentMaritalRight caseAtIssue"
      "reasonableSuspicion caseAtIssue"
      "(\<forall> x. reasonableSuspicion x \<longrightarrow> maySeekRelease x)"
  shows "\<not> presentMaritalRight caseAtIssue \<and> maySeekRelease caseAtIssue"
  using assms by blast

lemma a_stronger_present_contract_can_displace_a_preliminary_promise_without_violating_a_rule_for_equal_contracts:
  fixes betrothal marriage :: "'e"
    and force :: "'e \<Rightarrow> nat"
    and displaces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "force betrothal < force marriage"
      "(\<forall> x y. force x < force y \<longrightarrow> displaces y x)"
  shows "force betrothal \<noteq> force marriage \<and> displaces marriage betrothal"
  using assms by auto

lemma a_declaration_can_disclaim_an_apparent_arrangement_even_when_there_is_no_actual_betrothal_to_dissolve:
  fixes arrangement :: "'e"
    and apparent trulyBinding declarationAppropriate :: "'e \<Rightarrow> bool"
  assumes "apparent arrangement \<and> \<not> trulyBinding arrangement"
      "(\<forall> x. apparent x \<longrightarrow> \<not> trulyBinding x \<longrightarrow> declarationAppropriate x)"
  shows "\<not> trulyBinding arrangement \<and> declarationAppropriate arrangement"
  using assms by blast

end
