theory Who_Can_Be_Held_Answerable_For_An_Injury
  imports Moral_Anger The_Habit_Of_Justice_And_Its_Relation_To_Another_Disputed Aquinas_TertiaPenanceAndVirtue
begin

lemma a_rationally_addressed_redress_requires_imputability_but_not_every_eligible_party_has_injured_us:
  assumes passion: "angryAt offender" and source: "\<forall>p. angryAt p \<longrightarrow> imputed p"
    and agency: "\<forall>p. imputed p \<longrightarrow> answerable p" and response: "\<And>p. angryAt p \<Longrightarrow> canReceive p"
    and innocent: "answerable neighbor \<and> \<not> imputed neighbor"
  shows "(imputed offender \<and> answerable offender \<and> canReceive offender) \<and>
    (answerable neighbor \<and> \<not> angryAt neighbor) \<and> \<not> (\<forall>p. answerable p \<longrightarrow> angryAt p)"
proof -
  have eligible: "answerable offender" using anger_ranges_over_those_regarded_as_answerable[OF passion source agency] .
  show ?thesis using eligible source response[OF passion] passion innocent by blast
qed

datatype target_of_occasion = WritersPen | RidersHorse | DeadRecipient | AnswerableLivingAgent

fun can_feel_response :: "target_of_occasion \<Rightarrow> bool" where
  "can_feel_response WritersPen = False" | "can_feel_response RidersHorse = True" |
  "can_feel_response DeadRecipient = False" | "can_feel_response AnswerableLivingAgent = True"

fun can_commit_injustice :: "target_of_occasion \<Rightarrow> bool" where
  "can_commit_injustice WritersPen = False" | "can_commit_injustice RidersHorse = False" |
  "can_commit_injustice DeadRecipient = False" | "can_commit_injustice AnswerableLivingAgent = True"

definition proper_anger_target where "proper_anger_target t = (can_feel_response t \<and> can_commit_injustice t)"

lemma the_pen_the_horse_and_the_dead_exhibit_different_limits_of_a_rationally_directed_response:
  shows "\<exists>imaginationReports. (imaginationReports WritersPen \<and> imaginationReports RidersHorse) \<and>
    (\<not> can_feel_response WritersPen \<and> \<not> proper_anger_target WritersPen) \<and>
    (can_feel_response RidersHorse \<and> \<not> proper_anger_target RidersHorse) \<and>
    (\<not> can_feel_response DeadRecipient \<and> \<not> proper_anger_target DeadRecipient) \<and> proper_anger_target AnswerableLivingAgent"
  by (rule exI[of _ "\<lambda>t. t = WritersPen \<or> t = RidersHorse"], simp add: proper_anger_target_def)

lemma governance_of_both_appetites_can_be_realized_within_one_bearer_without_strict_interpersonal_redress:
  assumes r: "bearer reason = person" and i: "bearer irascible = person" and c: "bearer concupiscible = person"
    and gov: "governs reason irascible \<and> governs reason concupiscible"
    and another: "\<And>x y. strict x y \<Longrightarrow> x \<noteq> y"
  shows "(governs reason irascible \<and> governs reason concupiscible) \<and>
    (\<not> strict (bearer reason) (bearer irascible) \<and> \<not> strict (bearer reason) (bearer concupiscible))"
proof -
  have first: "\<not> (bearer reason \<noteq> bearer irascible)" using the_rule_of_reason_over_appetite_within_one_person_uses_the_analogy_of_justice[where bearer=bearer and reason=reason and appetite=irascible and person=person, OF r i] .
  have second: "\<not> (bearer reason \<noteq> bearer concupiscible)" using the_rule_of_reason_over_appetite_within_one_person_uses_the_analogy_of_justice[where bearer=bearer and reason=reason and appetite=concupiscible and person=person, OF r c] .
  show ?thesis using first second gov another[of "bearer reason" "bearer irascible"]
    another[of "bearer reason" "bearer concupiscible"] by blast
qed

lemma penitential_self_reproof_can_accompany_reparation_to_another:
  assumes different: "offended \<noteq> self" and penitent: "rebukes e self \<and> intendsReparation e offended"
    and restores: "\<forall>a. intendsReparation a offended \<longrightarrow> aimsAtRecompense a" and justice: "\<forall>a. aimsAtRecompense a \<longrightarrow> belongsToJustice a"
  shows "(rebukes e self \<and> belongsToJustice e) \<and> (\<exists>other. intendsReparation e other \<and> other \<noteq> self)"
proof -
  have repair: "intendsReparation e offended" using penitent by blast
  have just: "belongsToJustice e"
    using reparation_to_an_offended_party_places_penance_within_the_domain_of_justice[where repairsOffense="\<lambda>a. intendsReparation a offended" and actOfPenance=e and aimsAtRecompense=aimsAtRecompense and belongsToJustice=belongsToJustice, OF repair restores justice] .
  show ?thesis using penitent just different by blast
qed

lemma one_city_can_be_the_particular_agent_of_an_act_without_each_member_being_its_agent:
  assumes belongs: "member resident city" and different: "resident \<noteq> city" and publicAct: "agent act = city"
  shows "(agent act = city \<and> member resident city) \<and> agent act \<noteq> resident \<and> \<not> (\<forall>p. member p city \<longrightarrow> agent act = p)"
  using assms by auto

lemma a_shared_description_cannot_identify_who_committed_the_particular_injury:
  assumes same: "kind a = kind b" and different: "a \<noteq> b" and source: "actor act = a" and aversion: "hatedKind (kind a)"
  shows "(hatedKind (kind a) \<and> hatedKind (kind b)) \<and> actor act \<noteq> b \<and> \<not> (\<exists>decides. \<forall>p. decides (kind p) \<longleftrightarrow> actor act = p)"
proof -
  have negative: "\<not> (\<exists>decides. \<forall>p. decides (kind p) \<longleftrightarrow> actor act = p)"
  proof
    assume "\<exists>decides. \<forall>p. decides (kind p) \<longleftrightarrow> actor act = p"
    then obtain decides where eq: "\<And>p. decides (kind p) \<longleftrightarrow> actor act = p" by blast
    show False using eq[of a] eq[of b] same different source by simp
  qed
  show ?thesis using same different source aversion negative by simp
qed

datatype warning_reading = InitialImpulse | RepentanceReading | CorrectionOfAnother

fun observes_warning :: "warning_reading \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
  "observes_warning InitialImpulse consentsToSin sinsAgain correctsInordinately = (\<not> consentsToSin)" |
  "observes_warning RepentanceReading consentsToSin sinsAgain correctsInordinately = (\<not> sinsAgain)" |
  "observes_warning CorrectionOfAnother consentsToSin sinsAgain correctsInordinately = (\<not> correctsInordinately)"

lemma the_three_expositions_of_the_psalms_warning_place_different_conditions_on_the_response:
  shows "(observes_warning InitialImpulse False True True \<and> \<not> observes_warning RepentanceReading False True True) \<and>
    (observes_warning RepentanceReading True False True \<and> \<not> observes_warning CorrectionOfAnother True False True) \<and>
    (observes_warning CorrectionOfAnother True True False \<and> \<not> observes_warning InitialImpulse True True False)"
  by simp


end
