theory Who_Makes_A_Public_Rule_And_Whom_Its_Promulgation_Reaches
  imports Desire_Attention_And_Ignorance Lombard_Consent_And_Free_Judgment_Arguments The_Custodian_Of_The_Community_And_Public_Promulgation
begin

lemma an_imperial_benefit_for_one_person_can_have_juridical_force_without_furnishing_a_precedent_for_another:
  fixes recipient another :: "'p"
    and grant :: "'d"
    and disposition :: "'d \<Rightarrow> bool"
    and applies :: "'d \<Rightarrow> 'p \<Rightarrow> bool"
    and general :: "'d \<Rightarrow> bool"
  assumes "disposition grant \<and> applies grant recipient"
    "another \<noteq> recipient"
    "\<forall> p. applies grant p \<longrightarrow> p = recipient"
    "\<forall> d. general d \<longrightarrow> (\<forall> p. applies d p)"
  shows "(disposition grant \<and> applies grant recipient \<and> \<not> applies grant another) \<and> \<not> general grant \<and> \<not> (\<forall> d. disposition d \<longrightarrow> general d)"
  using assms by blast

lemma retaining_a_practical_principle_and_its_possible_application_does_not_require_presently_executing_the_conclusion:
  fixes awake asleep :: "'t"
    and holds considers chooses :: "'t \<Rightarrow> bool"
  assumes "holds awake \<and> holds asleep"
    "chooses awake"
    "\<not> considers asleep"
    "\<forall> t. chooses t \<longrightarrow> considers t"
  shows "(holds awake \<and> chooses awake \<and> considers awake) \<and> (holds asleep \<and> \<not> chooses asleep) \<and> awake \<noteq> asleep \<and> \<not> (\<forall> t. holds t \<longrightarrow> chooses t)"
  using assms by blast

lemma isidores_qualifications_on_religion_discipline_and_welfare_restrict_the_inference_from_a_private_rational_arrangement:
  fixes arrangement :: "'n"
    and coherent fitsReligion suitsDiscipline aidsWelfare eligible :: "'n \<Rightarrow> bool"
  assumes "coherent arrangement"
    "fitsReligion arrangement \<and> suitsDiscipline arrangement \<and> \<not> aidsWelfare arrangement"
    "\<forall> n. eligible n \<longrightarrow> fitsReligion n \<and> suitsDiscipline n \<and> aidsWelfare n"
  shows "(coherent arrangement \<and> fitsReligion arrangement \<and> suitsDiscipline arrangement) \<and> \<not> eligible arrangement \<and> \<not> (\<forall> n. coherent n \<longrightarrow> eligible n)"
  using assms by blast

lemma a_civic_end_shared_by_the_community_can_be_served_by_a_precept_immediately_benefiting_one_member:
  fixes beneficiary other :: "'p"
    and award repair :: "'a"
    and common :: "'e"
    and kind :: "'a \<Rightarrow> 'k"
    and endOf :: "'a \<Rightarrow> 'e"
    and helps :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "kind award \<noteq> kind repair"
    "endOf award = common \<and> endOf repair = common"
    "helps award beneficiary \<and> \<not> helps award other"
  shows "(endOf award = endOf repair \<and> kind award \<noteq> kind repair) \<and> (helps award beneficiary \<and> \<not> helps award other) \<and> \<not> (\<forall> a p. endOf a = common \<longrightarrow> helps a p)"
proof -
 note h = two_actions_of_different_kinds_can_share_one_end_without_sharing_a_species[where one=award and other=repair and civic=common and species=kind and endOf=endOf, OF assms(1,2)]
 from h assms(2,3) show ?thesis by blast
qed

lemma two_enactments_can_aim_at_the_civic_good_while_differing_in_how_well_they_preserve_its_conditions:
  fixes sound hasty :: "'d"
    and aims fitsMeans preserves :: "'d \<Rightarrow> bool"
  assumes "aims sound \<and> aims hasty"
    "fitsMeans sound \<and> \<not> fitsMeans hasty"
    "\<forall> d. aims d \<longrightarrow> (preserves d \<longleftrightarrow> fitsMeans d)"
  shows "(aims sound \<and> preserves sound) \<and> (aims hasty \<and> \<not> preserves hasty) \<and> sound \<noteq> hasty \<and> \<not> (\<forall> d. aims d \<longrightarrow> preserves d)"
  using assms by blast

lemma a_plebiscite_may_bind_the_entire_people_without_every_bound_class_having_been_part_of_the_enacting_assembly:
  fixes plebeian patrician :: "'p"
    and citizen partOfAssembly subjectToMeasure :: "'p \<Rightarrow> bool"
  assumes "citizen plebeian \<and> partOfAssembly plebeian"
    "citizen patrician \<and> \<not> partOfAssembly patrician"
    "\<forall> p. citizen p \<longrightarrow> subjectToMeasure p"
  shows "(partOfAssembly plebeian \<and> subjectToMeasure plebeian) \<and> (subjectToMeasure patrician \<and> \<not> partOfAssembly patrician) \<and> plebeian \<noteq> patrician \<and> \<not> (\<forall> p. subjectToMeasure p \<longrightarrow> partOfAssembly p)"
  using assms by blast

lemma moral_testimony_in_the_heart_can_make_a_person_answerable_without_an_office_to_legislate_or_possession_of_the_written_law:
  fixes wrong right :: "'o"
    and good evil :: "'a"
    and chosen :: "'o \<Rightarrow> 'a"
    and judgesGood judgesEvil :: "'o \<Rightarrow> 'a \<Rightarrow> bool"
    and aided written liable saved faith canLegislate :: "'o \<Rightarrow> bool"
  assumes "\<forall> c. judgesGood c good \<and> judgesEvil c evil"
    "\<forall> c a. judgesEvil c a \<longrightarrow> \<not> judgesGood c a"
    "chosen wrong = evil"
    "chosen right = good"
    "\<forall> c. chosen c = good \<longrightarrow> aided c"
    "\<not> written wrong"
    "\<forall> c. judgesEvil c (chosen c) \<longrightarrow> liable c"
    "saved right"
    "\<forall> c. saved c \<longrightarrow> aided c \<and> faith c"
    "\<not> canLegislate wrong"
  shows "(judgesEvil wrong (chosen wrong) \<and> liable wrong \<and> \<not> canLegislate wrong) \<and> (chosen right = good \<and> aided right \<and> faith right) \<and> \<not> (\<forall> c. liable c \<longrightarrow> written c) \<and> \<not> (\<forall> c. liable c \<longrightarrow> canLegislate c)"
proof -
 note h = the_absence_of_the_written_law_does_not_excuse_a_recognized_wrong_or_supply_the_grace_and_faith_of_the_salvific_reading[where wrong=wrong and right=right and good=good and evil=evil and chosen=chosen and judgesGood=judgesGood and judgesEvil=judgesEvil and aided=aided and hasWritten=written and liable=liable and saved=saved and hasFaith=faith, OF assms(1-9)]
 from h assms(10) show ?thesis by blast
qed

lemma an_adviser_can_move_a_willing_pupil_without_public_power_over_an_unpersuaded_hearer:
  fixes mentor pupil other :: "'p"
    and advises persuades :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and publicCharge canEnforce :: "'p \<Rightarrow> bool"
  assumes "advises mentor pupil \<and> advises mentor other"
    "persuades mentor pupil \<and> \<not> persuades mentor other"
    "\<not> publicCharge mentor"
    "\<forall> p. canEnforce p \<longrightarrow> publicCharge p"
  shows "(advises mentor pupil \<and> persuades mentor pupil) \<and> (advises mentor other \<and> \<not> persuades mentor other \<and> \<not> canEnforce mentor) \<and> \<not> (\<forall> p q. persuades p q \<longrightarrow> canEnforce p)"
  using assms by blast

lemma the_code_distinguishes_future_business_and_an_express_exception_for_an_earlier_case_that_is_still_pending:
  fixes concluded pending future :: "'c"
    and earlier openCase expresslyCovered prospective applies :: "'c \<Rightarrow> bool"
  assumes "earlier concluded \<and> earlier pending"
    "\<not> openCase concluded"
    "openCase pending \<and> expresslyCovered pending"
    "prospective future"
    "\<forall> c. prospective c \<longrightarrow> applies c"
    "\<forall> c. earlier c \<longrightarrow> (applies c \<longleftrightarrow> openCase c \<and> expresslyCovered c)"
  shows "(\<not> applies concluded \<and> applies pending \<and> applies future) \<and> concluded \<noteq> pending \<and> \<not> (\<forall> c. earlier c \<longrightarrow> \<not> applies c)"
  using assms by blast

lemma the_clerical_fast_in_gratians_example_can_have_been_prescribed_without_its_nonobservance_establishing_transgression:
  fixes fast accepted :: "'t"
    and announced approved instituted confirmed disobeys incurs :: "'t \<Rightarrow> bool"
  assumes "announced fast"
    "approved accepted"
    "\<not> approved fast"
    "\<forall> t. announced t \<longrightarrow> instituted t"
    "\<forall> t. approved t \<longrightarrow> confirmed t"
    "\<forall> t. confirmed t \<longrightarrow> approved t"
    "disobeys fast"
    "incurs fast \<longrightarrow> confirmed fast"
  shows "(instituted fast \<and> disobeys fast \<and> \<not> incurs fast) \<and> (confirmed accepted \<and> fast \<noteq> accepted) \<and> \<not> (\<forall> t. instituted t \<longrightarrow> disobeys t \<longrightarrow> incurs t)"
proof -
 note h = gratians_institution_by_promulgation_and_confirmation_by_usage_mark_two_distinct_juridical_questions[where publication=fast and reception=accepted and promulgated=announced and approvedByUse=approved and instituted=instituted and confirmedByUse=confirmed, OF assms(1-6)]
 from h assms(7,8) show ?thesis by blast
qed

lemma ignorance_after_publication_can_have_different_consequences_for_one_who_neglects_notice_and_one_who_cannot_receive_it:
  fixes negligent distant :: "'p"
    and due reachable learned attributable excused :: "'p \<Rightarrow> bool"
  assumes "due negligent"
    "reachable negligent"
    "\<not> learned negligent"
    "\<forall> p. due p \<longrightarrow> reachable p \<longrightarrow> \<not> learned p \<longrightarrow> attributable p"
    "\<forall> p. attributable p \<longrightarrow> \<not> excused p"
    "\<not> reachable distant \<and> \<not> learned distant"
    "\<forall> p. \<not> reachable p \<longrightarrow> \<not> learned p \<longrightarrow> excused p"
  shows "(attributable negligent \<and> \<not> excused negligent) \<and> (\<not> learned distant \<and> excused distant \<and> \<not> attributable distant) \<and> negligent \<noteq> distant \<and> \<not> (\<forall> p. \<not> learned p \<longrightarrow> attributable p)"
proof -
 note h = ignorance_of_a_binding_norm_can_be_voluntary_through_failure_to_learn[where occasion=negligent and due=due and possible=reachable and learns=learned and attributable=attributable and unqualifiedExcuse=excused, OF assms(1-5)]
 from h assms(2,5-7) show ?thesis by blast
qed

lemma the_permanence_of_a_written_rule_can_explain_its_reach_without_excluding_the_authority_of_a_reasonable_unwritten_custom:
  fixes statute custom :: "'n"
    and written persists learnedByLater usedByCommunity receivedAsLaw :: "'n \<Rightarrow> bool"
  assumes "written statute \<and> persists statute"
    "\<forall> n. written n \<longrightarrow> persists n \<longrightarrow> learnedByLater n"
    "\<not> written custom \<and> usedByCommunity custom"
    "receivedAsLaw custom"
  shows "learnedByLater statute \<and> (usedByCommunity custom \<and> receivedAsLaw custom \<and> \<not> written custom) \<and> statute \<noteq> custom \<and> \<not> (\<forall> n. receivedAsLaw n \<longrightarrow> written n)"
  using assms by blast

end
