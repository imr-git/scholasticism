theory The_Faithful_Craftsman_And_The_Work_Of_Reason
  imports Moral_Intellectual_Virtues Justice_As_Virtue
begin

lemma equal_work_can_receive_equal_craft_assessment_although_only_one_maker_acts_faithfully:
  fixes workOf :: "'p \<Rightarrow> 'w" and quality :: "'w \<Rightarrow> 's" and assessment :: "'p \<Rightarrow> 's" and faithful :: "'p \<Rightarrow> bool"
  assumes criterion: "\<forall>p. assessment p = quality (workOf p)"
    and equalWork: "quality (workOf first) = quality (workOf second)"
    and keptWord: "faithful first" and brokeWord: "\<not> faithful second"
  shows "assessment first = assessment second \<and> first \<noteq> second \<and> \<not> (\<forall>p q. assessment p = assessment q \<longrightarrow> (faithful p \<longleftrightarrow> faithful q))"
proof -
  have eq: "assessment first = assessment second"
    by (rule craft_is_assessed_by_the_work[where workOf=workOf and quality=quality and craftAssessment=assessment and p=first and q=second, OF criterion equalWork])
  then show ?thesis using keptWord brokeWord by blast
qed

lemma changing_the_geometers_emotion_can_preserve_the_truth_demonstrated:
  fixes conclusion ground :: bool and soundAt :: "bool \<Rightarrow> bool"
  assumes given: "ground" and proofStep: "ground \<longrightarrow> conclusion"
  defines s: "soundAt \<equiv> (\<lambda>m. ground \<and> (ground \<longrightarrow> conclusion))"
  shows "soundAt True \<and> soundAt False \<and> (\<forall>m. soundAt m \<longrightarrow> conclusion)"
  using given proofStep unfolding s by simp

lemma a_defective_work_by_an_artisan_and_a_lie_by_a_knower_do_not_proceed_from_their_rules:
  fixes trained followsArt adequate knows speaksFromKnowledge saysTrue :: "'a \<Rightarrow> bool"
  assumes craftsman: "trained error" and defect: "\<not> adequate error" and artRule: "\<forall>a. followsArt a \<longrightarrow> adequate a"
    and knowledge: "knows lie" and falseReport: "\<not> saysTrue lie" and truthRule: "\<forall>a. speaksFromKnowledge a \<longrightarrow> saysTrue a"
  shows "(trained error \<and> \<not> followsArt error) \<and> (knows lie \<and> \<not> speaksFromKnowledge lie) \<and>
    \<not> (\<forall>a. trained a \<longrightarrow> followsArt a) \<and> \<not> (\<forall>a. knows a \<longrightarrow> speaksFromKnowledge a)"
  using craftsman defect artRule knowledge falseReport truthRule by blast

lemma doing_what_is_owed_requires_both_fidelity_and_skill_in_the_contract_for_a_work:
  fixes skill faithful delivers accords good :: "'a \<Rightarrow> bool"
  assumes both: "skill fulfilled \<and> faithful fulfilled" and owes: "\<forall>a. skill a \<longrightarrow> faithful a \<longrightarrow> delivers a"
    and rational: "\<forall>a. delivers a \<longrightarrow> accords a" and criterion: "\<forall>a. accords a \<longrightarrow> good a"
    and insufficient: "skill defect \<and> \<not> faithful defect" and honesty: "\<forall>a. delivers a \<longrightarrow> faithful a"
    and technical: "\<forall>a. delivers a \<longrightarrow> skill a" and learning: "faithful apprentice \<and> \<not> skill apprentice"
  shows "(delivers fulfilled \<and> good fulfilled) \<and> \<not> delivers defect \<and>
    (\<forall>a. delivers a \<longrightarrow> skill a \<and> faithful a) \<and> \<not> (\<forall>a. skill a \<longrightarrow> delivers a) \<and>
    \<not> (\<forall>a. faithful a \<longrightarrow> delivers a)"
proof -
  have due: "delivers fulfilled" using both owes by blast
  have right: "good fulfilled"
    by (rule giving_the_other_person_what_is_due_makes_the_operation_good[where rendersDue=delivers and accordsWithReason=accords and goodOperation=good and deed=fulfilled, OF due rational criterion])
  show ?thesis using due right insufficient honesty technical learning by blast
qed

datatype exercise_kind = Syllogism | GrammaticalSentence | Counting | Measuring | Building | Contemplation
datatype work_kind = RationalConstruction | BodilyProduct | NoConstructedWork
fun result_of :: "exercise_kind \<Rightarrow> work_kind" where
  "result_of Syllogism = RationalConstruction" | "result_of GrammaticalSentence = RationalConstruction"
| "result_of Counting = RationalConstruction" | "result_of Measuring = RationalConstruction"
| "result_of Building = BodilyProduct" | "result_of Contemplation = NoConstructedWork"

lemma constructing_a_syllogism_and_measuring_can_share_an_analogy_with_craft_without_a_bodily_product:
  "(\<forall>e. result_of e = RationalConstruction \<longrightarrow> result_of e \<noteq> BodilyProduct) \<and>
    (result_of Syllogism = result_of GrammaticalSentence \<and> result_of Counting = result_of Measuring) \<and>
    result_of Syllogism = RationalConstruction \<and> result_of Building = BodilyProduct \<and>
    result_of Contemplation \<noteq> result_of Syllogism \<and> result_of Contemplation \<noteq> result_of Building"
  by auto

end
