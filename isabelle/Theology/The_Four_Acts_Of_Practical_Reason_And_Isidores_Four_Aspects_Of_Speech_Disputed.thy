theory The_Four_Acts_Of_Practical_Reason_And_Isidores_Four_Aspects_Of_Speech_Disputed
  imports Natural_Function_Pauline_Stewardship_And_The_Causal_Senses_Of_Capital_Disputed
begin

lemma a_general_association_with_imprudence_does_not_preclude_a_characteristic_cause_in_a_particular_case:
  fixes imprudent :: "'e \<Rightarrow> bool"
    and speciallyCausedBy :: "'e \<Rightarrow> 'v \<Rightarrow> bool"
    and impairment :: "'e"
    and vice :: "'v"
  assumes "imprudent impairment"
    "speciallyCausedBy impairment vice"
  shows "\<not> (\<forall> e v. imprudent e \<longrightarrow> \<not> speciallyCausedBy e v)"
  using assms by blast

lemma the_inference_from_constancys_relation_to_fortitude_to_causal_exclusion_assumes_every_effect_has_its_causes_matter:
  fixes matter :: "'v \<Rightarrow> 'g"
    and givesRiseTo :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and cause effect :: "'v"
  assumes "givesRiseTo cause effect"
    "matter cause \<noteq> matter effect"
  shows "\<not> (\<forall> x y. givesRiseTo x y \<longrightarrow> matter x = matter y)"
  using assms by blast

lemma an_unqualified_principle_of_self_love_does_not_exclude_a_specific_appetite_as_an_effect:
  fixes motivates :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and general particular subsequent :: "'v"
  assumes "motivates general particular"
    "motivates particular subsequent"
  shows "\<exists> v. (\<exists> p. motivates p v) \<and> (\<exists> q. motivates v q)"
  by (rule the_general_role_of_pride_allows_vainglory_to_receive_a_motive_and_to_supply_one[where motivates=motivates and pride=general and vainglory=particular and boast=subsequent, OF assms])

lemma isidores_four_outward_faults_do_not_exhaust_inner_effects_merely_by_exhausting_a_class_of_speech:
  fixes speechFault effect :: "'e \<Rightarrow> bool"
    and internal :: "'e"
  assumes "effect internal"
    "\<not> speechFault internal"
  shows "\<not> (\<forall> e. effect e \<longrightarrow> speechFault e)"
  using assms by blast

datatype moral_consequence = Moral_Blindness | Moral_Haste | Moral_Inconsideration | Moral_Inconstancy | Self_Love_Effect | Hatred_Of_God_Effect | Present_Attachment | Future_Aversion
datatype practical_or_volitional_operation = Apprehending_Good | Deliberating_About_Means | Judging_The_Act | Commanding_Execution | Willing_An_End | Willing_The_Means
fun affected_operation :: "moral_consequence \<Rightarrow> practical_or_volitional_operation" where
  "affected_operation Moral_Blindness = Apprehending_Good"
| "affected_operation Moral_Haste = Deliberating_About_Means"
| "affected_operation Moral_Inconsideration = Judging_The_Act"
| "affected_operation Moral_Inconstancy = Commanding_Execution"
| "affected_operation Self_Love_Effect = Willing_An_End"
| "affected_operation Hatred_Of_God_Effect = Willing_An_End"
| "affected_operation Present_Attachment = Willing_The_Means"
| "affected_operation Future_Aversion = Willing_The_Means"

lemma gregorys_eight_named_consequences_cover_four_acts_of_reason_and_two_paired_orders_of_the_will: "(\<forall>opn. \<exists>c. affected_operation c = opn) \<and> affected_operation Self_Love_Effect = affected_operation Hatred_Of_God_Effect \<and> affected_operation Present_Attachment = affected_operation Future_Aversion"
proof -
  have cover: "\<exists>c. affected_operation c = opn" for opn
  proof (cases opn)
    case Apprehending_Good then show ?thesis by (intro exI[where x=Moral_Blindness]) simp
  next
    case Deliberating_About_Means then show ?thesis by (intro exI[where x=Moral_Haste]) simp
  next
    case Judging_The_Act then show ?thesis by (intro exI[where x=Moral_Inconsideration]) simp
  next
    case Commanding_Execution then show ?thesis by (intro exI[where x=Moral_Inconstancy]) simp
  next
    case Willing_An_End then show ?thesis by (intro exI[where x=Self_Love_Effect]) simp
  next
    case Willing_The_Means then show ?thesis by (intro exI[where x=Present_Attachment]) simp
  qed
  show ?thesis using cover by simp
qed

lemma the_connection_between_intemperance_and_imprudence_depends_on_an_impediment_to_practical_consideration:
  fixes absorbed obstructs impairs :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "absorbed act"
    "\<forall> a. absorbed a \<longrightarrow> obstructs a"
    "\<forall> a. obstructs a \<longrightarrow> impairs a"
  shows "impairs act"
  by (rule intense_absorption_can_disable_practical_consideration[where absorbedInPleasure=absorbed and obstructsDeliberation=obstructs and impairsPracticalJudgment=impairs and act=act, OF assms])

lemma steadiness_before_danger_and_steadiness_in_resisting_excessive_pleasure_have_distinct_matters:
  fixes matter :: "'a \<Rightarrow> 'm"
    and holdingFirm refraining :: "'a"
    and feared attractive :: "'m"
  assumes "matter holdingFirm = feared"
    "matter refraining = attractive"
    "feared \<noteq> attractive"
  shows "matter holdingFirm \<noteq> matter refraining"
  using assms by metis

lemma the_self_regard_named_as_a_consequence_is_restricted_to_the_pleasure_sought_in_this_vice:
  fixes selfRegarding seeksThisPleasure :: "'a \<Rightarrow> bool"
    and otherGood :: "'a"
  assumes "selfRegarding otherGood \<and> \<not> seeksThisPleasure otherGood"
  shows "\<not> (\<forall> a. selfRegarding a \<longleftrightarrow> seeksThisPleasure a)"
  by (rule retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain[where broadPolitical=selfRegarding and narrowPolitical=seeksThisPleasure and legislativeOffice=otherGood, OF assms])

datatype moral_speech_fault = Shameful_Content | Rash_Levity | Speech_For_Amusement | Foolish_Estimate
datatype moral_speech_aspect = Subject_Of_Speech | Cause_Of_Speech | Purpose_Of_Speech | Meaning_Of_Speech
fun fault_aspect :: "moral_speech_fault \<Rightarrow> moral_speech_aspect" where
 "fault_aspect Shameful_Content = Subject_Of_Speech"
| "fault_aspect Rash_Levity = Cause_Of_Speech"
| "fault_aspect Speech_For_Amusement = Purpose_Of_Speech"
| "fault_aspect Foolish_Estimate = Meaning_Of_Speech"
fun aspect_fault :: "moral_speech_aspect \<Rightarrow> moral_speech_fault" where
 "aspect_fault Subject_Of_Speech = Shameful_Content"
| "aspect_fault Cause_Of_Speech = Rash_Levity"
| "aspect_fault Purpose_Of_Speech = Speech_For_Amusement"
| "aspect_fault Meaning_Of_Speech = Foolish_Estimate"

lemma isidores_four_classes_of_outward_speech_correspond_to_subject_cause_end_and_meaning_in_aquinass_interpretation: "(\<forall>f. aspect_fault (fault_aspect f) = f) \<and> (\<forall>a. fault_aspect (aspect_fault a) = a)"
proof -
  have left: "aspect_fault (fault_aspect f) = f" for f by (cases f) simp_all
  have right: "fault_aspect (aspect_fault a) = a" for a by (cases a) simp_all
  show ?thesis using left right by blast
qed

end
