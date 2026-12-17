theory Aquinas_Assuming_Humanity_And_Qualifying_Creation
  imports The_Authority_For_Calling_Christ_Created Lombard_Creation_And_Impeccability_Arguments
begin

lemma the_word_assumes_something_created_while_the_arguments_from_agency_and_simplicity_exclude_two_other_readings:
  fixes word humanity :: 'b
    and assumesNature constituent makes :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and created composite :: "'b \<Rightarrow> bool"
  assumes uptake: "assumesNature word humanity" and flesh: "created humanity"
    and composition: "\<forall>p x. constituent p x \<longrightarrow> created x \<longrightarrow> composite p"
    and simple: "\<not> composite word" and agency: "\<forall>x. created x \<longrightarrow> makes word x"
    and noSelfProduction: "\<forall>x. \<not> makes x x"
  shows "(\<exists>x. assumesNature word x \<and> created x) \<and> \<not> created word \<and>
    \<not> (\<exists>x. constituent word x \<and> created x) \<and> \<not> (\<forall>x. assumesNature word x \<longrightarrow> constituent word x)"
proof -
  note scope = assuming_a_created_humanity_does_not_place_a_created_component_in_the_simple_divinity
    [where takesHumanity=assumesNature and inDivineNature=constituent and created=created and composite=composite and word=word and humanity=humanity, OF uptake flesh composition simple]
  have mixed: "\<forall>p. (\<exists>x. constituent p x \<and> created x) \<longrightarrow> composite p" using composition by blast
  note exclusions = the_word_through_whom_creatures_are_made_cannot_undergo_his_own_making
    [where creature=created and word=word and composite=composite and makes=makes and includesCreatedElement = "\<lambda>p. \<exists>x. constituent p x \<and> created x",
     OF agency noSelfProduction mixed simple]
  from scope exclusions show ?thesis by blast
qed

lemma recovering_the_preachers_omitted_qualification_preserves_a_true_reading_and_explains_the_risk_of_the_bare_expression:
  fixes human divine :: 'r and created possible intended explicitScope :: "'r \<Rightarrow> bool"
  assumes born: "created human" and eternal: "\<not> created divine" and alternative: "possible divine"
    and qualification: "\<forall>r. explicitScope r \<longleftrightarrow> r = human"
    and ellipsis: "\<forall>r. intended r \<longleftrightarrow> explicitScope r" and distinct: "divine \<noteq> human"
  shows "(\<exists>r. intended r \<and> created r) \<and> (\<forall>r. intended r \<longrightarrow> created r) \<and>
    (possible divine \<and> \<not> intended divine) \<and> \<not> (\<forall>r. possible r \<longrightarrow> created r)"
proof -
  note scope = the_human_qualification_can_be_understood_in_a_shorter_utterance_without_expanding_its_intended_scope
    [where human=human and divine=divine and explicitlyStated=explicitScope and understood=intended, OF qualification ellipsis distinct]
  have implied: "intended human" and scopeLimit: "\<forall>r. intended r \<longrightarrow> r = human" using scope by auto
  note readings = a_preachers_understood_qualification_can_be_true_while_a_second_reading_is_false
    [where human=human and divine=divine and created=created and possible=possible and intended=intended, OF born eternal alternative implied scopeLimit]
  from readings scope alternative show ?thesis by blast
qed

end
