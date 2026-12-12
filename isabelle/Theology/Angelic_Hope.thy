theory Angelic_Hope
  imports Lombard_Angelic_Innocence_Arguments
begin

lemma revealed_perseverance_can_give_happiness_in_hope_before_fulfilment:
  assumes "\<And>p. revealed p \<Longrightarrow> certain p" "\<And>p. certain p \<Longrightarrow> happy_in_hope p" "\<not> possesses a"
  shows "revealed a \<longrightarrow> happy_in_hope a \<and> \<not> possesses a" using assms by blast

lemma absence_of_punishment_does_not_alone_determine_disclosure:
  "\<exists>(guilty :: bool \<Rightarrow> bool) (punished :: bool \<Rightarrow> bool) (informed :: bool \<Rightarrow> bool).
    (\<forall>p. punished p \<longrightarrow> guilty p) \<and> (\<forall>p. \<not> guilty p) \<and> informed True \<and> \<not> informed False"
  by (rule exI[of _ "\<lambda>_. False"], rule exI[of _ "\<lambda>_. False"], rule exI[of _ id]) simp

lemma common_initial_uncertainty_yields_the_same_qualified_verdict_for_both_classes:
  fixes certain blessed guilty miserable :: "'a \<Rightarrow> bool"
  assumes no_answer: "\<not> certain standing \<and> \<not> certain fallen" and innocence: "\<not> guilty standing \<and> \<not> guilty fallen"
    and assurance: "\<And>p. blessed p \<Longrightarrow> certain p" and penalty: "\<And>p. miserable p \<Longrightarrow> guilty p"
  shows "(\<not> blessed standing \<and> \<not> miserable standing) \<and> (\<not> blessed fallen \<and> \<not> miserable fallen)"
proof (intro conjI)
  have standing: "\<not> blessed standing \<and> \<not> miserable standing"
    by (rule an_uncertain_innocent_angel_lacks_full_beatitude_without_being_miserable[where certain=certain and guilty=guilty])
       (use no_answer innocence assurance penalty in auto)
  have fallen: "\<not> blessed fallen \<and> \<not> miserable fallen"
    by (rule an_uncertain_innocent_angel_lacks_full_beatitude_without_being_miserable[where certain=certain and guilty=guilty])
       (use no_answer innocence assurance penalty in auto)
  from standing fallen show "\<not> blessed standing" "\<not> miserable standing" "\<not> blessed fallen" "\<not> miserable fallen" by auto
qed

lemma perfection_of_a_glorified_nature_does_not_entail_universal_sourcehood:
  assumes stage: "\<And>f. due_now f \<Longrightarrow> at_creation f" and due: "for_glory future" and awaited: "\<not> at_creation future"
    and confirmed: "\<And>f. for_glory f \<Longrightarrow> in_glory f" and derived: "\<exists>f. \<not> proceeds_from_creature f"
  shows "(\<forall>f. due_now f \<longrightarrow> at_creation f) \<and> \<not> (\<forall>f. for_glory f \<longrightarrow> at_creation f) \<and>
         (\<forall>f. for_glory f \<longrightarrow> in_glory f) \<and> \<not> (\<forall>f. proceeds_from_creature f)"
proof -
  have grades: "(\<forall>f. due_now f \<longrightarrow> at_creation f) \<and> \<not> (\<forall>f. for_glory f \<longrightarrow> at_creation f)"
    by (rule present_completeness_for_a_stage_does_not_imply_glorified_completeness[where glory=future])
       (use stage due awaited in auto)
  with confirmed derived show ?thesis by blast
qed

end
