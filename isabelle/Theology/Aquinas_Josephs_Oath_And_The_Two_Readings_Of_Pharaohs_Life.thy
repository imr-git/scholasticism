theory Aquinas_Josephs_Oath_And_The_Two_Readings_Of_Pharaohs_Life
  imports Religious_Honor_And_The_Use_Of_Visible_Signs_Disputed Lombard_Oath_Obligation_And_Grace_Arguments
begin

lemma naming_pharaoh_in_the_attestation_reading_leaves_his_divine_appointment_as_the_ground_of_reverence:
  fixes attestation :: "'reading" and ruler god :: "'reality"
    and names reveres :: "'reading \<Rightarrow> 'reality" and forbidden :: "'reading \<Rightarrow> bool"
  assumes words: "names attestation = ruler" and focus: "reveres attestation = god"
    and creature: "ruler \<noteq> god" and prohibition: "\<forall>r. forbidden r \<longrightarrow> names r = reveres r"
  shows "(names attestation = ruler \<and> reveres attestation = god \<and> \<not> forbidden attestation) \<and>
    \<not> (\<forall>r. names r = ruler \<longrightarrow> forbidden r)"
proof -
  note scope = the_ruler_named_in_josephs_oath_can_differ_from_the_source_of_authority_revered_in_him[where attestation=attestation and ruler=ruler and creator=god and names=names and reveres=reveres, OF words focus creature]
  have distinct: "names attestation \<noteq> reveres attestation" using scope by blast
  note limit = on_aquinass_reading_the_prohibition_turns_on_according_divine_reverence_to_the_creature_itself[where invocation=attestation and namesCreatedSign="\<lambda>r. names r = ruler" and givesSignDivineHonor="\<lambda>r. names r = reveres r" and prohibitedByThisReading=forbidden, OF words distinct prohibition]
  show ?thesis using scope limit words by blast
qed

lemma josephs_one_formula_admits_a_reading_by_the_justice_of_the_office_and_a_reading_by_pledging_the_rulers_welfare:
  fixes attestation execration :: "'reading" and byPharaoh :: "'formula" and wordsOf :: "'reading \<Rightarrow> 'formula"
    and ruler god welfare :: "'reality" and names reveres :: "'reading \<Rightarrow> 'reality"
    and forbidden pledgedToGod :: "'reading \<Rightarrow> bool"
    and witness pledged :: "'reading \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes words: "names attestation = ruler" and focus: "reveres attestation = god"
    and creature: "ruler \<noteq> god" and prohibition: "\<forall>r. forbidden r \<longrightarrow> names r = reveres r"
    and one_formula: "wordsOf attestation = byPharaoh \<and> wordsOf execration = byPharaoh"
    and divine_witness: "witness attestation god" and conditional_pledge: "pledged execration welfare"
    and to_god: "pledgedToGod execration" and created: "\<not> witness execration welfare"
    and simple: "\<not> pledged attestation welfare"
  shows "(wordsOf attestation = wordsOf execration \<and> attestation \<noteq> execration) \<and>
    (reveres attestation = god \<and> \<not> forbidden attestation) \<and>
    (\<exists>r x. pledged r x \<and> pledgedToGod r \<and> \<not> witness r x) \<and>
    (pledged execration welfare \<and> witness attestation god)"
proof -
  note office = naming_pharaoh_in_the_attestation_reading_leaves_his_divine_appointment_as_the_ground_of_reverence[OF words focus creature prohibition]
  note roles = creation_can_be_pledged_to_god_in_an_oath_without_becoming_its_divine_witness[where byGod=attestation and byChild=execration and god=god and child=welfare and witness=witness and pledged=pledged and toGod=pledgedToGod, OF divine_witness conditional_pledge to_god created]
  have different: "attestation \<noteq> execration" using simple conditional_pledge by blast
  have common: "wordsOf attestation = wordsOf execration" using one_formula by simp
  show ?thesis using office roles common different conditional_pledge divine_witness by blast
qed

end
