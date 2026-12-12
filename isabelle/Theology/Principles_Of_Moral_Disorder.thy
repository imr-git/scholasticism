theory Principles_Of_Moral_Disorder
 imports Moral_Malice
begin

lemma two_voluntary_utterances_need_not_share_the_same_moral_classification:
  fixes a b :: "'a" and said human contrary disordered sin :: "'a \<Rightarrow> bool"
  assumes a: "said a" and b: "said b" and speech: "\<And>x. said x \<Longrightarrow> human x"
    and against: "contrary a" and conforms: "\<not> contrary b" and measure: "\<forall>x. contrary x \<longrightarrow> disordered x"
    and account: "\<forall>x. human x \<longrightarrow> disordered x \<longrightarrow> sin x" and form: "\<And>x. sin x \<Longrightarrow> contrary x"
  shows "said a \<and> said b \<and> sin a \<and> \<not> sin b \<and> a \<noteq> b"
  using formal_and_material_conditions_of_sin[OF speech[OF a] against measure account] a b against conforms form by blast

lemma a_passion_can_move_a_choice_even_when_ignorance_does_not_explain_that_choice:
  fixes a :: "'a" and stillActs knowledgeWouldPrevent ignoranceCauses fixedAttention changedJudgment moved :: "'a \<Rightarrow> bool"
  assumes resolution: "stillActs a" and contrast: "\<forall>x. stillActs x \<longrightarrow> \<not> knowledgeWouldPrevent x"
    and test: "\<forall>x. ignoranceCauses x \<longrightarrow> knowledgeWouldPrevent x" and attention: "fixedAttention a"
    and estimate: "\<forall>x. fixedAttention x \<longrightarrow> changedJudgment x" and practical: "\<forall>x. changedJudgment x \<longrightarrow> moved x"
  shows "\<not> ignoranceCauses a \<and> changedJudgment a \<and> moved a"
  using concomitant_ignorance_does_not_explain_the_choice[OF resolution contrast test]
    passion_can_move_the_will_through_judgment[OF attention estimate practical] estimate attention by blast

lemma deliberate_choice_of_a_known_loss_supplies_a_will_based_explanation:
  fixes a :: "'a" and accepts knows chooses malice ignorant :: "'a \<Rightarrow> bool"
  assumes preference: "accepts a" and awareness: "knows a" and election: "\<forall>x. accepts x \<longrightarrow> knows x \<longrightarrow> chooses x"
    and disorder: "\<forall>x. chooses x \<longrightarrow> malice x" and opposed: "\<And>x. knows x \<Longrightarrow> \<not> ignorant x"
  shows "malice a \<and> \<not> ignorant a \<and> \<not> (\<forall>x. malice x \<longrightarrow> ignorant x)"
  using a_known_spiritual_loss_can_be_chosen_for_a_temporal_gain[OF preference awareness election disorder] opposed[OF awareness] by blast

end
