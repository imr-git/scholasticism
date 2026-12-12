theory Why_Thought_Word_And_Deed_Form_One_Course
  imports Moral_Sin_Species Lombard_Counting_Faults_And_Final_Impenitence_Arguments
begin

datatype interior_stage = Thought_Stage | Delight_Stage | Consent_Stage
datatype expression_mode = Heart_Mode | Word_Mode | Deed_Mode
datatype fault_occurrence = Inward interior_stage | Utterance | Action
fun expression_mode_of where
  "expression_mode_of (Inward s) = Heart_Mode"
| "expression_mode_of Utterance = Word_Mode"
| "expression_mode_of Action = Deed_Mode"
lemma three_distinct_interior_stages_can_all_be_hidden:
  "(\<forall>s. expression_mode_of (Inward s) = Heart_Mode) \<and>
   Thought_Stage \<noteq> Delight_Stage \<and> Delight_Stage \<noteq> Consent_Stage \<and> Thought_Stage \<noteq> Consent_Stage"
  by simp
fun is_public_mode where
  "is_public_mode Heart_Mode = False"
| "is_public_mode Word_Mode = True"
| "is_public_mode Deed_Mode = True"
lemma publicity_groups_words_and_works_while_their_modes_remain_distinct:
  "is_public_mode (expression_mode_of Utterance) \<and> is_public_mode (expression_mode_of Action) \<and>
    expression_mode_of Utterance \<noteq> expression_mode_of Action"
  by simp

lemma a_shared_intention_can_specify_an_angry_course_with_distinct_modes_of_expression:
  fixes thought utterance deed :: "'occurrencetype"
    and intended :: "'occurrencetype \<Rightarrow> 'motive"
    and kind :: "'motive \<Rightarrow> 'kind"
    and mode :: "'occurrencetype \<Rightarrow> 'mode"
    and expresses :: "'occurrencetype \<Rightarrow> 'occurrencetype \<Rightarrow> bool"
  assumes develops: "expresses utterance thought \<and> expresses deed thought"
    and retains: "(\<forall> x t. expresses x t \<longrightarrow> intended x = intended t)"
    and distinct: "mode utterance \<noteq> mode deed"
  shows "kind (intended thought) = kind (intended deed) \<and> mode utterance \<noteq> mode deed"
proof -
  have prior: "intended utterance = intended deed \<and> mode utterance \<noteq> mode deed \<and> \<not> (\<forall>x y. intended x = intended y \<longrightarrow> mode x = mode y)"
    by (rule speech_and_deed_proceeding_from_one_intention_can_share_a_motive_while_differing_in_mode[where thought=thought and motive=intended and mode=mode and expresses=expresses and speechMode="mode utterance" and deedMode="mode deed", OF develops retains refl refl distinct])
  have first: "intended thought = intended utterance" using retains develops by metis
  have lastEq: "intended utterance = intended deed" using prior by blast
  have same: "kind (intended thought) = kind (intended deed)"
    by (rule one_intended_end_can_order_thought_speech_and_deed[where intended=intended and kind=kind and thought=thought and speech=utterance and deed=deed, OF first lastEq])
  show ?thesis using same prior by blast
qed

lemma manifesting_a_fault_and_carrying_it_out_have_different_immediate_aims:
  fixes utterance deed :: "'act"
    and disclosure fulfillment :: "'purpose"
    and principalAim :: "'act \<Rightarrow> 'purpose"
    and manifests :: "'act \<Rightarrow> bool"
  assumes speech: "principalAim utterance = disclosure"
    and work: "principalAim deed = fulfillment"
    and different: "disclosure \<noteq> fulfillment"
    and outward: "manifests utterance \<and> manifests deed"
  shows "(manifests utterance \<and> manifests deed) \<and> \<not> ((\<forall> a b. manifests a \<longrightarrow> manifests b \<longrightarrow> principalAim a = principalAim b))"
using assms by blast

lemma a_later_habit_or_despair_can_follow_a_fault_that_is_already_complete:
  fixes first later :: "'moment"
    and complete established :: "'moment \<Rightarrow> bool"
  assumes deed: "complete first"
    and beforeHabit: "\<not> established first"
    and subsequent: "established later"
  shows "((\<exists> t. established t)) \<and> \<not> ((\<forall> t. complete t \<longrightarrow> established t))"
using assms by blast

lemma a_course_stopped_at_utterance_has_an_endpoint_distinct_from_the_complete_course:
  "\<exists>stopped complete. stopped = [Heart_Mode, Word_Mode] \<and> complete = stopped @ [Deed_Mode] \<and>
    last stopped = Word_Mode \<and> last complete = Deed_Mode \<and> stopped \<noteq> complete"
  by auto

end
