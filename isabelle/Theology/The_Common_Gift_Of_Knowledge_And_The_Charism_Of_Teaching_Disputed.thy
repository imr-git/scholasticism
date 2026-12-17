theory The_Common_Gift_Of_Knowledge_And_The_Charism_Of_Teaching_Disputed
  imports Knowledge_Disputed Lombard_Wisdom_And_Connected_Virtues_Arguments
begin

lemma the_common_gift_can_be_present_without_the_joint_teaching_and_defense_competence_of_the_special_charism:
  fixes believer teacher :: "'person"
    and saint strongFaith discerns teachingScience canInstruct canDefend publicCharism :: "'person \<Rightarrow> bool"
  assumes sanctity: "saint believer" and faith: "strongFaith believer"
    and common: "\<forall>p. saint p \<longrightarrow> discerns p"
    and distribution: "\<not> teachingScience believer"
    and expertise: "\<forall>p. teachingScience p \<longleftrightarrow> canInstruct p \<and> canDefend p"
    and charismsCompetence: "\<forall>p. publicCharism p \<longrightarrow> teachingScience p"
    and entrusted: "publicCharism teacher"
  shows "(discerns believer \<and> \<not> (canInstruct believer \<and> canDefend believer)) \<and>
    \<not> (\<forall>p. saint p \<longrightarrow> publicCharism p) \<and>
    (publicCharism teacher \<and> canInstruct teacher \<and> canDefend teacher)"
proof -
 have discernment: "discerns believer" using sanctity common by blast
 have distinction: "(strongFaith believer \<and> discerns believer \<and> \<not> (canInstruct believer \<and> canDefend believer)) \<and>
   \<not> (\<forall>p. strongFaith p \<and> discerns p \<longrightarrow> teachingScience p)"
   by (rule a_believer_may_know_what_to_believe_without_mastering_its_explanation_and_defense[where believer=believer and strongFaith=strongFaith and discerns=discerns and teachingScience=teachingScience and canInstruct=canInstruct and canDefend=canDefend, OF faith discernment distribution expertise])
 have lacks: "\<not> publicCharism believer" using distinction expertise charismsCompetence by blast
 show ?thesis
 proof (intro conjI)
   show "discerns believer" by (rule discernment)
   show "\<not> (canInstruct believer \<and> canDefend believer)" using distinction by blast
   show "\<not> (\<forall>p. saint p \<longrightarrow> publicCharism p)"
     by (rule a_believer_without_augustines_science_would_refute_a_universal_gift_if_the_senses_coincided[where saint=saint and possessesScience=publicCharism and believer=believer, OF sanctity lacks])
   show "publicCharism teacher" by (rule entrusted)
   show "canInstruct teacher" using expertise charismsCompetence entrusted by blast
   show "canDefend teacher" using expertise charismsCompetence entrusted by blast
 qed
qed
end
