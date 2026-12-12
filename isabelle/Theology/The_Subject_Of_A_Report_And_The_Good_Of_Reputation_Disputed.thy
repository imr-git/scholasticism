theory The_Subject_Of_A_Report_And_The_Good_Of_Reputation_Disputed
  imports Patience_Charitable_Correction_And_The_Causes_Of_Insult_Disputed Justice_And_Detraction
begin

lemma the_objection_about_publicity_treats_it_as_merely_a_count_of_how_many_people_know:
  fixes accidental specifiesKind :: "'f \<Rightarrow> bool"
    and audienceSize :: "'f"
  assumes "accidental audienceSize"
    "\<forall> f. accidental f \<longrightarrow> \<not> specifiesKind f"
  shows "\<not> specifiesKind audienceSize"
  using assms by blast

lemma public_reputation_and_knowledge_on_the_part_of_the_person_named_are_different_relations:
  fixes knows :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and hearer subject :: "'p"
    and report :: "'f"
  assumes "knows hearer report"
    "\<not> knows subject report"
  shows "\<not> (\<forall> p q f. knows p f \<longrightarrow> knows q f)"
  using assms by blast

lemma a_factually_true_disclosure_can_lower_the_reputation_of_the_person_described:
  fixes trueReport diminishesStanding :: "'r \<Rightarrow> bool"
    and disclosure :: "'r"
  assumes "trueReport disclosure"
    "diminishesStanding disclosure"
  shows "\<not> (\<forall> r. diminishesStanding r \<longrightarrow> \<not> trueReport r)"
  using assms by blast

lemma the_ecclesiastes_comparison_identifies_a_harm_that_can_reach_someone_before_they_know_of_it:
  fixes harmsName subjectAware :: "'c \<Rightarrow> bool"
    and citedCase :: "'c"
  assumes "harmsName citedCase"
    "\<not> subjectAware citedCase"
  shows "\<exists> c. harmsName c \<and> \<not> subjectAware c"
  using assms by blast

lemma the_earlier_distinction_of_involuntary_grounds_limits_the_claim_that_public_and_private_are_always_incidental:
  fixes groundOfInvoluntariness :: "'a \<Rightarrow> 'g"
    and theft robbery :: "'a"
    and ignorance compulsion :: "'g"
  assumes "groundOfInvoluntariness theft = ignorance"
    "groundOfInvoluntariness robbery = compulsion"
    "ignorance \<noteq> compulsion"
  shows "theft \<noteq> robbery"
  using assms by (rule ignorance_and_compulsion_are_different_grounds_of_involuntariness)

lemma one_hearer_can_change_their_estimation_while_the_other_hearer_retains_a_good_opinion:
  "\<exists>(before :: bool \<Rightarrow> bool) (afterwards :: bool \<Rightarrow> bool).
     (\<forall>p. before p) \<and> \<not> afterwards True \<and> afterwards False"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>p. p = False"], simp)

lemma a_loss_of_good_name_can_result_from_a_truthful_disclosure_as_well_as_from_an_untrue_allegation:
  fixes trueReport injuresName :: "'r \<Rightarrow> bool"
    and truthfulDisclosure falseAllegation :: "'r"
  assumes "trueReport truthfulDisclosure"
    "\<not> trueReport falseAllegation"
    "injuresName truthfulDisclosure"
    "injuresName falseAllegation"
  shows "truthfulDisclosure \<noteq> falseAllegation \<and> injuresName truthfulDisclosure \<and> injuresName falseAllegation"
  using assms by metis

lemma corrective_denunciation_and_a_just_accusation_challenge_a_classification_by_disclosure_alone:
  fixes disclosure virtuous mortal :: "'a \<Rightarrow> bool"
    and correction :: "'a"
  assumes "disclosure correction"
    "virtuous correction"
    "\<forall> a. virtuous a \<longrightarrow> \<not> mortal a"
  shows "\<not> (\<forall> a. disclosure a \<longrightarrow> mortal a)"
  using assms by blast

lemma the_argument_from_universality_requires_every_person_to_commit_the_same_kind_of_fault:
  fixes faultInQuestion mortal :: "'p \<Rightarrow> bool"
    and abstinent :: "'p"
  assumes "\<forall> p. faultInQuestion p"
    "\<not> mortal abstinent"
  shows "\<not> (\<forall> p. faultInQuestion p \<longrightarrow> mortal p)"
  using assms by blast

lemma the_passage_attributed_to_augustine_gives_a_light_fault_without_determining_every_speech_injury:
  fixes illSpeaking minorFault :: "'a \<Rightarrow> bool"
    and rashRemark :: "'a"
  assumes "illSpeaking rashRemark"
    "minorFault rashRemark"
  shows "\<exists> a. illSpeaking a \<and> minorFault a"
  using assms by blast

lemma the_gloss_on_romans_rejects_reducing_the_gravity_of_a_wrong_simply_because_it_is_spoken:
  fixes verbal light :: "'a \<Rightarrow> bool"
    and detraction :: "'a"
  assumes "verbal detraction"
    "\<not> light detraction"
  shows "\<not> (\<forall> a. verbal a \<longrightarrow> light a)"
  using assms by blast

lemma the_aim_of_a_just_disclosure_can_be_correction_or_public_justice_without_a_purpose_to_destroy_a_good_name:
  fixes orderedToCorrection seeksLossOfName formalDetraction :: "'a \<Rightarrow> bool"
    and disclosure :: "'a"
  assumes "orderedToCorrection disclosure"
    "\<not> seeksLossOfName disclosure"
    "\<forall> a. formalDetraction a \<longrightarrow> seeksLossOfName a"
  shows "orderedToCorrection disclosure \<and> \<not> formalDetraction disclosure"
  using assms by blast

lemma almost_everyone_and_everyone_have_different_logical_force:
  fixes engages :: "'p \<Rightarrow> bool"
    and affected exceptionPerson :: "'p"
  assumes "engages affected"
    "\<not> engages exceptionPerson"
  shows "(\<exists> p. engages p) \<and> \<not> (\<forall> p. engages p)"
  using assms by blast

lemma a_light_unintended_remark_in_the_quoted_homily_does_not_define_deliberate_reputational_injury:
  fixes lightAdverseRemark intendsInjury formalDetraction :: "'a \<Rightarrow> bool"
    and remark :: "'a"
  assumes "lightAdverseRemark remark"
    "\<not> intendsInjury remark"
    "\<forall> a. formalDetraction a \<longrightarrow> intendsInjury a"
  shows "lightAdverseRemark remark \<and> \<not> formalDetraction remark"
  using assms by blast

end
