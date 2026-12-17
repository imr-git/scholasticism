theory The_Daughters_Of_Anger_And_The_Omission_Of_A_Due_Response_Disputed
  imports The_Duration_Of_Anger_And_Its_Two_Kinds_Of_Causal_Priority_Disputed
begin

lemma isidores_classification_of_blasphemy_under_pride_excludes_an_origin_in_anger_only_given_exclusivity:
  fixes produces :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and pride anger blasphemy :: "'v"
  assumes "pride \<noteq> anger"
    "produces pride blasphemy"
    "\<forall> x y z. produces x z \<longrightarrow> produces y z \<longrightarrow> x = y"
  shows "\<not> produces anger blasphemy"
  by (rule an_alternative_source_for_rancor_excludes_a_second_one_only_under_an_exclusivity_premise[where produces=produces and envy=pride and acedia=anger and rancor=blasphemy, OF assms])

lemma augustines_warning_that_anger_can_grow_into_hatred_is_insufficient_to_classify_hatred_as_its_primary_offspring:
  fixes sometimesFrom primarilyFrom :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and hatred anger :: "'v"
  assumes "sometimesFrom hatred anger"
    "\<not> primarilyFrom hatred anger"
  shows "\<not> (\<forall> x y. sometimesFrom x y \<longrightarrow> primarilyFrom x y)"
  using assms by blast

lemma identifying_the_swelling_of_the_mind_with_pride_would_transfer_the_objections_claim_that_pride_is_no_daughter:
  fixes bornFromAnger :: "'v \<Rightarrow> bool"
    and swelling pride :: "'v"
  assumes "swelling = pride"
    "\<not> bornFromAnger pride"
  shows "\<not> bornFromAnger swelling"
  using assms by metis

datatype anger_offspring = IndignationResponse | MentalPreoccupation | DisorderlyClamor | BlasphemousSpeech | InsultingSpeech | OutwardQuarrel
datatype anger_seat = InHeart | InMouth | InDeed
fun seat_of_anger_offspring where
  "seat_of_anger_offspring IndignationResponse = InHeart"
| "seat_of_anger_offspring MentalPreoccupation = InHeart"
| "seat_of_anger_offspring DisorderlyClamor = InMouth"
| "seat_of_anger_offspring BlasphemousSpeech = InMouth"
| "seat_of_anger_offspring InsultingSpeech = InMouth"
| "seat_of_anger_offspring OutwardQuarrel = InDeed"

definition anger_catalogue where
  "anger_catalogue = [IndignationResponse, MentalPreoccupation, DisorderlyClamor, BlasphemousSpeech, InsultingSpeech, OutwardQuarrel]"

lemma gregorys_six_names_are_partitioned_by_the_seats_of_their_characteristic_effects:
  "(\<forall>x::anger_offspring. x \<in> set anger_catalogue) \<and>
   length (filter (\<lambda>x. seat_of_anger_offspring x = InHeart) anger_catalogue) = 2 \<and>
   length (filter (\<lambda>x. seat_of_anger_offspring x = InMouth) anger_catalogue) = 3 \<and>
   length (filter (\<lambda>x. seat_of_anger_offspring x = InDeed) anger_catalogue) = 1"
  unfolding anger_catalogue_def by (auto, metis anger_offspring.exhaust)

lemma a_deliberate_speech_of_irreverence_and_an_angry_outburst_can_belong_to_the_same_verbal_kind_with_different_origins:
  fixes blasphemous :: "'a \<Rightarrow> bool"
    and origin :: "'a \<Rightarrow> 'c"
    and considered burst :: "'a"
    and pride anger :: "'c"
  assumes "blasphemous considered \<and> blasphemous burst"
    "origin considered = pride"
    "origin burst = anger"
    "pride \<noteq> anger"
  shows "\<exists> a b. blasphemous a \<and> blasphemous b \<and> origin a \<noteq> origin b"
  using assms by metis

lemma a_common_prior_sorrow_can_give_rise_to_hatred_without_anger_being_an_intermediate_stage_in_every_case:
  fixes sorrow hatred priorAnger :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "sorrow person"
    "hatred person"
    "\<not> priorAnger person"
  shows "\<not> (\<forall> p. sorrow p \<and> hatred p \<longrightarrow> priorAnger p)"
  using assms by blast

lemma mental_swelling_in_the_catalogue_names_a_bold_intention_and_need_not_mean_pride:
  fixes denotesBold denotesPride :: "'t \<Rightarrow> bool"
    and expression :: "'t"
  assumes "denotesBold expression"
    "\<not> denotesPride expression"
  shows "\<not> (\<forall> t. denotesBold t \<longrightarrow> denotesPride t)"
  using assms by blast

lemma lack_of_sensible_anger_can_resemble_divine_tranquillity_without_resembling_divine_judgment_in_every_respect:
  fixes resemblesTranquillity resemblesJudgment :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "resemblesTranquillity omission"
    "\<not> resemblesJudgment omission"
  shows "\<not> (\<forall> a. resemblesTranquillity a \<longrightarrow> resemblesJudgment a)"
  using assms by blast

lemma senecas_argument_against_the_usefulness_of_anger_requires_absence_of_every_use_in_executing_a_reasoned_judgment:
  fixes angry aidsRightExecution useful :: "'a \<Rightarrow> bool"
    and zeal :: "'a"
  assumes "angry zeal"
    "aidsRightExecution zeal"
    "\<forall> a. aidsRightExecution a \<longrightarrow> useful a"
  shows "\<not> (\<forall> a. angry a \<longrightarrow> \<not> useful a)"
  using assms by blast

lemma the_presence_of_an_unimpaired_judgment_does_not_settle_whether_the_will_acts_on_what_it_judges_due:
  fixes knowsDuty due omits rightlyOrdered :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "knowsDuty episode"
    "due episode"
    "omits episode"
    "\<forall> a. due a \<longrightarrow> rightlyOrdered a \<longrightarrow> \<not> omits a"
  shows "knowsDuty episode \<and> \<not> rightlyOrdered episode"
proof
  show "knowsDuty episode" by (rule assms(1))
  show "\<not> rightlyOrdered episode" by (rule failure_to_will_a_due_correction_can_be_a_defect[where correctionDue=due and declinesDueResponse=omits, OF assms(2-4)])
qed

lemma the_homily_on_matthew_rebukes_an_omission_when_a_reasoned_response_is_due:
  fixes due omits rightlyOrdered :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "due omission"
    "omits omission"
    "\<forall> a. due a \<longrightarrow> rightlyOrdered a \<longrightarrow> \<not> omits a"
  shows "\<not> rightlyOrdered omission"
  by (rule failure_to_will_a_due_correction_can_be_a_defect[where correctionDue=due and declinesDueResponse=omits and rightlyOrdered=rightlyOrdered and response=omission, OF assms])

lemma one_form_of_resemblance_to_god_does_not_compensate_for_omission_of_a_duty_of_judgment:
  fixes passionless fulfillsJudgment resemblesInBoth :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "passionless omission"
    "\<not> fulfillsJudgment omission"
    "\<forall> a. resemblesInBoth a \<longrightarrow> fulfillsJudgment a"
  shows "passionless omission \<and> \<not> resemblesInBoth omission"
  using assms by blast

lemma a_sensitive_movement_governed_by_an_earlier_judgment_can_extend_the_rational_good_to_an_additional_capacity:
  fixes governed :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and will appetite :: "'f"
    and person :: "'p"
  assumes "will \<noteq> appetite"
    "governed person will"
    "governed person appetite"
  shows "\<exists> f g. f \<noteq> g \<and> governed person f \<and> governed person g"
  by (rule regulated_affection_extends_rational_good[where governed=governed and will=will and appetite=appetite and p=person, OF assms])

lemma inferring_a_missing_rational_cause_from_an_absent_passion_requires_the_condition_that_nothing_blocked_its_effect:
  fixes activeJudgment barrier orderedFeeling :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<forall> p. activeJudgment p \<longrightarrow> \<not> barrier p \<longrightarrow> orderedFeeling p"
    "\<not> barrier person"
    "\<not> orderedFeeling person"
  shows "\<not> activeJudgment person"
  using assms by blast

end
