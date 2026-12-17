theory To_Oppose_Or_To_Follow_An_Erroneous_Judgment
  imports Lombard_Mixed_Worship_Affinity_And_Sponsorship_Arguments Moral_Good_Will Aquinas_IntellectualFaculty Desire_Attention_And_Ignorance
begin

lemma pauls_rule_about_eating_with_doubt_leaves_the_food_itself_permitted:
  fixes eating :: "'act"
    and againstConscience lacksRightEnd defective unlawful judgedWrong :: "'act \<Rightarrow> bool"
  assumes doubt: "judgedWrong eating"
    and deliberate: "(\<forall> a. judgedWrong a \<longrightarrow> againstConscience a)"
    and conscienceRule: "(\<forall> a. againstConscience a \<longrightarrow> defective a)"
    and endRule: "(\<forall> a. lacksRightEnd a \<longrightarrow> defective a)"
    and food: "\<not> unlawful eating"
  shows "judgedWrong eating \<and> defective eating \<and> \<not> ((\<forall> a. defective a \<longrightarrow> unlawful a))"
proof -
  have actual: "againstConscience eating \<or> lacksRightEnd eating" using doubt deliberate by blast
  have reading: "defective eating \<and> \<not> (\<forall>a. defective a \<longrightarrow> unlawful a)" by (rule either_reading_of_romans_can_separate_an_acts_object_from_the_defect_ascribed_to_its_agents_conscience_or_end[where action=eating and againstConscience=againstConscience and lacksDueEnd=lacksRightEnd and deficientMode=defective and unlawfulObject=unlawful, OF actual conscienceRule endRule food])
  then show ?thesis using doubt by blast
qed

lemma opposing_conscience_opposes_a_particular_application_of_what_the_agent_takes_as_known:
  fixes conscience :: "'item"
    and deed :: "'deed"
    and applies :: "'item \<Rightarrow> 'deed \<Rightarrow> bool"
    and exercise faculty :: "'item \<Rightarrow> bool"
    and opposes :: "'deed \<Rightarrow> 'item \<Rightarrow> bool"
  assumes particular: "applies conscience deed"
    and application: "(\<forall> x d. applies x d \<longrightarrow> exercise x)"
    and distinct: "(\<forall> x. exercise x \<longrightarrow> \<not> faculty x)"
    and choice: "opposes deed conscience"
  shows "(exercise conscience \<and> \<not> faculty conscience) \<and> ((\<exists> x. applies x deed \<and> opposes deed x))"
proof -
  have h: "exercise conscience \<and> \<not> faculty conscience" by (rule conscience_applies_knowledge_to_an_individual_deed[where conscience=conscience and act=deed and applies=applies and operation=exercise and faculty=faculty, OF particular application distinct])
  show ?thesis using h particular choice by blast
qed

lemma a_good_object_taken_under_the_aspect_of_evil_defeats_the_restriction_to_indifferent_objects:
  fixes agent :: "'person"
    and act :: "'action"
    and appearsEvil wills badWilling :: "'person \<Rightarrow> 'action \<Rightarrow> bool"
    and intrinsicGood neutral :: "'action \<Rightarrow> bool"
  assumes goodInItself: "intrinsicGood act"
    and mistake: "appearsEvil agent act"
    and chooses: "wills agent act"
    and criterion: "(\<forall> p a. wills p a \<longrightarrow> appearsEvil p a \<longrightarrow> badWilling p a)"
    and separate: "(\<forall> a. intrinsicGood a \<longrightarrow> \<not> neutral a)"
  shows "badWilling agent act \<and> \<not> neutral act \<and> \<not> ((\<forall> p a. badWilling p a \<longrightarrow> neutral a))"
proof -
  have appearance: "intrinsicGood act \<and> appearsEvil agent act" using goodInItself mistake by blast
  have h: "intrinsicGood act \<and> badWilling agent act" by (rule acting_against_erring_conscience[where appearsEvil=appearsEvil and wills=wills and illWill=badWilling and objectivelyGood=intrinsicGood and p=agent and g=act, OF appearance chooses criterion])
  show ?thesis using h separate by blast
qed

lemma a_precept_presented_as_the_sovereigns_command_can_be_false_in_its_attribution:
  fixes order :: "'precept"
    and actuallyHigher believedHigher deliberatelyRejects rejectsAsHigher :: "'precept \<Rightarrow> bool"
  assumes mistaken: "believedHigher order"
    and lower: "\<not> actuallyHigher order"
    and refusal: "deliberatelyRejects order"
    and meaning: "(\<forall> x. believedHigher x \<longrightarrow> deliberatelyRejects x \<longrightarrow> rejectsAsHigher x)"
  shows "rejectsAsHigher order \<and> \<not> actuallyHigher order \<and> \<not> ((\<forall> x. believedHigher x \<longrightarrow> actuallyHigher x))"
using assms by blast

lemma a_mistaken_judgment_can_specify_the_defect_by_the_ground_it_ascribes_to_a_choice:
  fixes choiceAct :: "'volition"
    and allegedGround :: "'ground"
    and takesToBeWrongFor willDefectiveAs :: "'volition \<Rightarrow> 'ground \<Rightarrow> bool"
    and chosen :: "'volition \<Rightarrow> bool"
  assumes ground: "takesToBeWrongFor choiceAct allegedGround"
    and assent: "chosen choiceAct"
    and attribution: "(\<forall> a g. takesToBeWrongFor a g \<longrightarrow> chosen a \<longrightarrow> willDefectiveAs a g)"
  shows "(\<exists> g. takesToBeWrongFor choiceAct g \<and> willDefectiveAs choiceAct g)"
using assms by blast

lemma in_johns_prediction_a_person_can_believe_a_wrongful_deed_is_divine_service:
  fixes persecutor :: "'person"
    and believesServes choosesAccordingly goodWill :: "'person \<Rightarrow> bool"
  assumes expectation: "believesServes persecutor"
    and conformity: "choosesAccordingly persecutor"
    and moralPremise: "\<not> goodWill persecutor"
  shows "(believesServes persecutor \<and> choosesAccordingly persecutor) \<and> \<not> ((\<forall> p. choosesAccordingly p \<longrightarrow> goodWill p))"
using assms by blast

lemma the_two_conditions_of_good_willing_make_conformity_alone_insufficient:
  fixes sincereError :: "'act"
    and rightInItself rightAsPresented goodInBoth :: "'act \<Rightarrow> bool"
  assumes conformity: "rightAsPresented sincereError"
    and defect: "\<not> rightInItself sincereError"
    and integrity: "(\<forall> a. goodInBoth a \<longleftrightarrow> rightInItself a \<and> rightAsPresented a)"
  shows "\<not> goodInBoth sincereError \<and> \<not> ((\<forall> a. rightAsPresented a \<longrightarrow> goodInBoth a))"
using assms by blast

lemma a_culpably_unlearned_rule_and_an_unavoidable_mistake_about_a_person_need_different_judgments:
  fixes negligent innocent :: "'case"
    and duty able learns imputable excused follows involuntary :: "'case \<Rightarrow> bool"
  assumes owed: "duty negligent"
    and canLearn: "able negligent"
    and omitted: "\<not> learns negligent"
    and omissions: "(\<forall> c. duty c \<longrightarrow> able c \<longrightarrow> \<not> learns c \<longrightarrow> imputable c)"
    and blame: "(\<forall> c. imputable c \<longrightarrow> \<not> excused c)"
    and identityError: "involuntary innocent"
    and nonvoluntary: "(\<forall> c. involuntary c \<longrightarrow> excused c)"
    and followsBoth: "follows negligent \<and> follows innocent"
  shows "(imputable negligent \<and> \<not> excused negligent) \<and> excused innocent \<and> \<not> ((\<forall> c. follows c \<longrightarrow> excused c))"
proof -
  have fault: "imputable negligent \<and> \<not> excused negligent" by (rule ignorance_of_a_binding_norm_can_be_voluntary_through_failure_to_learn[where occasion=negligent and due=duty and possible=able and learns=learns and attributable=imputable and unqualifiedExcuse=excused, OF owed canLearn omitted omissions blame])
  have idimp: "\<forall>c. imputable c \<longrightarrow> imputable c" by simp
  have pair: "excused innocent \<and> \<not> excused negligent" by (rule culpable_and_inculpable_error[where ignoranceInvoluntary=involuntary and excusedForError=excused and blameworthy=imputable and negligent=imputable and mistaken=innocent and careless=negligent, OF identityError nonvoluntary conjunct1[OF fault] idimp blame])
  show ?thesis using fault pair followsBoth by blast
qed

lemma conformity_to_a_fallible_presentation_does_not_entail_conformity_to_the_rule_presented:
  "\<exists>command judged commandedChoice :: bool \<Rightarrow> bool. (\<forall>a. commandedChoice a \<longleftrightarrow> judged a) \<and>
    (\<exists>a. commandedChoice a \<and> \<not> command a) \<and> (\<exists>a. command a \<and> \<not> judged a)"
  by (rule exI[of _ "\<lambda>b. b"], rule exI[of _ "\<lambda>b. \<not> b"], rule exI[of _ "\<lambda>b. \<not> b"]) auto

datatype response_to_error = Obey_Without_Correction | Defy_Without_Correction | Correct_The_Error
lemma two_faulty_branches_under_a_retained_error_do_not_exhaust_the_available_courses:
  "\<exists>retains bad feasible :: response_to_error \<Rightarrow> bool. (\<forall>r. retains r \<longrightarrow> bad r) \<and> retains Obey_Without_Correction \<and>
    retains Defy_Without_Correction \<and> (\<forall>r. feasible r) \<and> (\<exists>r. feasible r \<and> \<not> retains r \<and> \<not> bad r)"
  by (rule exI[of _ "\<lambda>r. r \<noteq> Correct_The_Error"], rule exI[of _ "\<lambda>r. r \<noteq> Correct_The_Error"], rule exI[of _ "\<lambda>_. True"]) auto

end
