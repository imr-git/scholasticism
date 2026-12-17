theory The_Order_Of_Recollection_And_The_Parts_Of_Prudence
  imports Moral_Virtue_Subjects Prudence_Integral_Parts
begin

datatype power_of_operation = Reasoning | Imaging | Desiring
datatype completed_work = Judging | Feeling

fun contributes :: "power_of_operation \<Rightarrow> completed_work \<Rightarrow> bool" where
  "contributes Reasoning w = True"
| "contributes Imaging Judging = True" | "contributes Desiring Feeling = True"
| "contributes Imaging Feeling = False" | "contributes Desiring Judging = False"

fun terminus :: "completed_work \<Rightarrow> power_of_operation" where
  "terminus Judging = Reasoning" | "terminus Feeling = Desiring"

lemma a_preparatory_image_and_a_directed_appetite_can_contribute_on_opposite_sides_of_completion:
  "contributes Reasoning Judging \<and> contributes Reasoning Feeling \<and>
   (contributes Imaging Judging \<and> terminus Judging \<noteq> Imaging) \<and>
   (contributes Desiring Feeling \<and> terminus Feeling = Desiring) \<and>
   \<not> (\<forall>f w. contributes f w \<longrightarrow> terminus w = f)"
proof -
  have example: "contributes Imaging Judging \<and> terminus Judging \<noteq> Imaging" by simp
  hence "\<not> (\<forall>f w. contributes f w \<longrightarrow> terminus w = f)" by blast
  thus ?thesis by simp
qed

lemma the_intellectual_and_appetitive_division_excludes_an_independent_virtue_in_an_internal_sense:
  fixes virtue intellectual moral :: "'h \<Rightarrow> bool" and subject :: "'h \<Rightarrow> power_of_operation"
  assumes division: "\<forall>h. virtue h \<longrightarrow> intellectual h \<or> moral h"
    and knowing: "\<forall>h. intellectual h \<longrightarrow> subject h = Reasoning"
    and choosing: "\<forall>h. moral h \<longrightarrow> subject h = Desiring"
  shows "\<forall>h. subject h = Imaging \<longrightarrow> \<not> virtue h"
  using division knowing choosing by (metis power_of_operation.distinct)

lemma following_two_trained_cues_establishes_an_order_without_guaranteeing_its_reverse:
  fixes first middle last :: "'c" and successor :: "'c \<Rightarrow> 'c"
  assumes firstLink: "successor first = middle" and secondLink: "successor middle = last" and distinct: "first \<noteq> last"
  shows "successor (successor first) = last \<and> successor middle \<noteq> first \<and>
    \<not> (\<forall>x y. successor x = y \<longrightarrow> successor y = x)"
  using firstLink secondLink distinct by metis

lemma an_order_formed_by_practice_may_aid_judgment_without_becoming_its_principal_virtue:
  fixes practice ordered annexed principal aids :: "'h \<Rightarrow> bool"
  assumes acquired: "practice h" and custom: "\<forall>x. practice x \<longrightarrow> ordered x"
    and relation: "\<forall>x. practice x \<longrightarrow> annexed x" and place: "\<forall>x. principal x \<longrightarrow> \<not> annexed x"
    and helpful: "\<forall>x. ordered x \<longrightarrow> aids x"
  shows "(ordered h \<and> aids h) \<and> \<not> principal h \<and> \<not> (\<forall>x. aids x \<longrightarrow> principal x)"
proof -
  have formation: "ordered h \<and> \<not> principal h"
    by (rule trained_memory_is_annexed_to_intellectual_habit[where memoryPractice=practice and habitualOrdered=ordered and subordinate=annexed and principalVirtue=principal and h=h, OF acquired custom relation place])
  then show ?thesis using helpful by blast
qed

lemma remembering_the_same_particulars_leaves_open_whether_the_agent_judges_prudently:
  fixes experienced wellJudges :: "'p \<Rightarrow> bool" and remembers :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes sound: "wellJudges prudent" and mistake: "\<not> wellJudges rash"
    and contingent: "\<forall>p. wellJudges p \<longrightarrow> experienced p"
    and accumulated: "\<forall>p. experienced p \<longrightarrow> (\<exists>e f. remembers p e \<and> remembers p f \<and> e \<noteq> f)"
    and shared: "\<forall>e. remembers prudent e \<longrightarrow> remembers rash e"
  shows "(\<exists>e f. remembers prudent e \<and> remembers prudent f \<and> remembers rash e \<and> remembers rash f \<and> e \<noteq> f) \<and>
    \<not> (\<forall>p. (\<exists>e f. remembers p e \<and> remembers p f \<and> e \<noteq> f) \<longrightarrow> wellJudges p)"
proof -
  have cases: "\<exists>e f. remembers prudent e \<and> remembers prudent f \<and> e \<noteq> f"
    by (rule experience_of_contingent_cases_requires_remembered_particulars[where experienced=experienced and wellJudges=wellJudges and remembers=remembers and person=prudent, OF sound contingent accumulated])
  show ?thesis using cases shared mistake by blast
qed

end
