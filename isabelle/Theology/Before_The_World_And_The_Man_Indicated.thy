theory Before_The_World_And_The_Man_Indicated
  imports Concrete_Predication
begin

lemma prior_appointment_of_the_human_mediator_is_compatible_with_one_unchanging_personal_referent:
  assumes "pointed = son" "\<And>t. existsAt son t" "\<not> human son False" "human son True" "appointed son False"
  shows "(appointed son False \<and> \<not> human son False) \<and>
    begins_between (human pointed) \<and> \<not> begins_between (existsAt pointed)"
proof -
  note change = this_man_names_the_person_who_already_existed[where referent=pointed and son=son and exists_at=existsAt and human=human, OF assms(1-4)]
  with assms(3,5) show ?thesis by blast
qed

lemma the_later_affirmation_transfers_to_the_genus_while_its_earlier_negation_can_fail:
  shows "\<exists>narrow broad. (\<forall>t. narrow t \<longrightarrow> broad t) \<and> begins_between narrow \<and> broad True \<and> broad False"
proof -
  from beginning_a_specific_predicate_does_not_begin_its_genus
  obtain narrow broad where sub: "\<forall>t. narrow t \<longrightarrow> broad t"
    and start: "begins_between narrow" and no: "\<not> begins_between broad" by blast
  from sub start no have "broad True \<and> broad False" unfolding begins_between_def by blast
  with sub start show ?thesis by blast
qed

lemma acquiring_the_relation_of_bearing_humanity_does_not_begin_the_existence_of_the_bearer:
  assumes "\<And>t. existsAt t" "begins_between bearsHumanity" "\<not> begins_between existsAt \<Longrightarrow> \<not> utteranceAllowed"
  shows "(bearsHumanity True \<and> existsAt False) \<and> \<not> begins_between existsAt \<and> \<not> utteranceAllowed"
  using assms unfolding begins_between_def by blast

end
