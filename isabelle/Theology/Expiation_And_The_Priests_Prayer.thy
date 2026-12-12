theory Expiation_And_The_Priests_Prayer
  imports The_Priest_And_The_Offering
begin

lemma one_person_can_exercise_a_human_office_with_power_derived_from_the_divinity:
  fixes word priest :: "'person"
    and principalPower humanOffering effective :: "'person \<Rightarrow> bool"
  assumes onePerson: "priest = word"
    and isaiah: "principalPower word"
    and humanity: "humanOffering priest"
    and instrument: "(\<forall> p. humanOffering p \<longrightarrow> principalPower p \<longrightarrow> effective p)"
  shows "(principalPower priest \<and> humanOffering priest) \<and> effective priest"
proof -
  have power: "principalPower priest" using onePerson isaiah by simp
  then show ?thesis using humanity instrument by blast
qed

lemma the_offerers_identity_with_the_victim_leaves_the_beneficiaries_united_in_the_mediator:
  fixes offerer victim recipient disciple :: "'person"
    and oneWith gathers :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes selfGift: "offerer = victim"
    and unity: "oneWith offerer recipient"
    and fruit: "gathers offerer disciple"
    and other: "disciple \<noteq> offerer"
  shows "oneWith victim recipient \<and> gathers victim disciple \<and> disciple \<noteq> victim"
using assms by auto

lemma ongoing_petitions_for_participation_or_return_need_not_imply_an_insufficient_oblation:
  fixes unwilling lapsed :: "'person"
    and participated turnsAway needsPrayer :: "'person \<Rightarrow> bool"
    and sufficient :: "bool"
  assumes power: "sufficient"
    and outside: "\<not> participated unwilling"
    and later: "participated lapsed \<and> turnsAway lapsed"
    and conversion: "(\<forall> p. \<not> participated p \<longrightarrow> needsPrayer p)"
    and returning: "(\<forall> p. participated p \<longrightarrow> turnsAway p \<longrightarrow> needsPrayer p)"
  shows "needsPrayer unwilling \<and> needsPrayer lapsed \<and> \<not> (((\<exists> p. needsPrayer p)) \<longrightarrow> \<not> sufficient)"
using assms by blast

lemma the_daily_lamb_and_the_particular_sin_offerings_have_different_liturgical_scopes:
  fixes morning evening :: "'time"
    and lamb specified :: "'offering"
    and daily :: "'offering \<Rightarrow> 'time \<Rightarrow> bool"
    and forParticular signifiesExpiation :: "'offering \<Rightarrow> bool"
  assumes times: "morning \<noteq> evening"
    and numbers: "daily lamb morning \<and> daily lamb evening"
    and leviticus: "forParticular specified"
    and distinct: "specified \<noteq> lamb"
    and john: "signifiesExpiation lamb"
  shows "((\<exists> x. daily x morning \<and> daily x evening \<and> signifiesExpiation x)) \<and> (morning \<noteq> evening \<and> forParticular specified) \<and> \<not> ((\<forall> x. signifiesExpiation x \<longrightarrow> x = specified))"
proof -
  have witness: "\<exists>x. daily x morning \<and> daily x evening \<and> signifiesExpiation x" using numbers john by blast
  have no: "\<not> (\<forall>x. signifiesExpiation x \<longrightarrow> x = specified)" using john distinct by auto
  from witness times leviticus no show ?thesis by blast
qed

lemma cleansing_from_dead_works_and_satisfaction_for_debt_address_different_elements_of_fault:
  fixes p :: "'person"
    and returned guilt due requiresSatisfaction discharged cleansedOfDeadWorks :: "'person \<Rightarrow> bool"
  assumes grace: "returned p"
    and remission: "(\<forall> x. returned x \<longrightarrow> \<not> guilt x)"
    and debt: "due p"
    and orderRule: "(\<forall> x. due x \<longrightarrow> requiresSatisfaction x)"
    and satisfaction: "(\<forall> x. requiresSatisfaction x \<longrightarrow> discharged x)"
    and hebrews: "cleansedOfDeadWorks p"
  shows "cleansedOfDeadWorks p \<and> \<not> guilt p \<and> discharged p"
proof -
  have both: "\<not> guilt p \<and> discharged p"
    by (rule full_expiation_addresses_both_stain_and_debt[where p=p and returned=returned and guilt=guilt and due=due and requires_satisfaction=requiresSatisfaction and discharged=discharged]; use grace remission debt orderRule satisfaction in blast)
  with hebrews show ?thesis by blast
qed

lemma a_prayer_for_ones_own_deliverance_can_be_priestly_without_being_personal_expiation:
  fixes christ other :: "'person"
    and prays priestly deliverance guilty personalSatisfaction :: "'person \<Rightarrow> bool"
  assumes commonPrayer: "prays other \<and> \<not> priestly other"
    and hebrews: "priestly christ \<and> prays christ \<and> deliverance christ"
    and sinless: "\<not> guilty christ"
    and expiation: "(\<forall> x. personalSatisfaction x \<longrightarrow> guilty x)"
  shows "(\<not> ((\<forall> x. prays x \<longrightarrow> priestly x))) \<and> (priestly christ \<and> prays christ \<and> deliverance christ) \<and> \<not> personalSatisfaction christ"
using assms by blast

lemma the_devotion_of_the_offerer_and_satisfaction_for_personal_fault_have_distinct_conditions:
  fixes christ :: "'person"
    and devout bodilyReward sinful needsExpiation :: "'person \<Rightarrow> bool"
  assumes charity: "devout christ"
    and merit: "(\<forall> p. devout p \<longrightarrow> bodilyReward p)"
    and innocent: "\<not> sinful christ"
    and requiresFault: "(\<forall> p. needsExpiation p \<longrightarrow> sinful p)"
  shows " bodilyReward christ \<and> \<not> needsExpiation christ \<and> \<not> ((\<forall> p. bodilyReward p \<longrightarrow> needsExpiation p))"
using assms by blast

lemma the_priest_prefigured_by_the_legal_offering_can_give_what_he_does_not_himself_need:
  fixes legal christ disciple :: "'person"
    and direct benefits needs :: "'person \<Rightarrow> bool"
    and mediates figures :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes legalNeed: "needs legal"
    and figure: "figures legal christ"
    and access: "direct christ"
    and condition: "(\<forall> p. needs p \<longrightarrow> \<not> direct p)"
    and work: "mediates christ disciple"
    and fruit: "(\<forall> p q. mediates p q \<longrightarrow> benefits q)"
  shows "(\<not> needs christ \<and> benefits disciple) \<and> \<not> ((\<forall> x y. figures x y \<longrightarrow> needs x \<longrightarrow> needs y))"
proof -
  have both: "\<not> needs christ \<and> benefits disciple"
    by (rule mediating_for_another_does_not_imply_needing_a_mediator[where christ=christ and disciple=disciple and direct=direct and benefits=benefits and needs=needs and mediates=mediates]; use access condition work fruit in blast)
  then show ?thesis using legalNeed figure by blast
qed

lemma the_source_of_a_priestly_order_can_be_the_principle_of_other_priests_without_receiving_from_them:
  fixes source legal minister :: "'person"
    and figures inPerson receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes figureGiven: "figures legal source"
    and ministerial: "inPerson minister source"
    and derivation: "(\<forall> p q. inPerson p q \<longrightarrow> receivesFrom p q)"
    and firstInOrder: "(\<forall> p. \<not> receivesFrom source p)"
  shows "figures legal source \<and> receivesFrom minister source \<and> \<not> receivesFrom source minister \<and> minister \<noteq> source"
proof -
  have received: "receivesFrom minister source" using ministerial derivation by blast
  have different: "minister \<noteq> source" using received firstInOrder by auto
  then show ?thesis using figureGiven received firstInOrder by blast
qed

end
