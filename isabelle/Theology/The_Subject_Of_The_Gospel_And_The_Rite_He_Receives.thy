theory The_Subject_Of_The_Gospel_And_The_Rite_He_Receives
  imports Aquinas_TertiaNativity Aquinas_TertiaBaptismAndTemptation Aquinas_TertiaPassion
begin

lemma the_son_acts_and_suffers_in_the_assumed_humanity_without_making_divinity_passible:
  fixes word :: "'person"
    and human divine :: "'nature"
    and suffers :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and impassible :: "'nature \<Rightarrow> bool"
  assumes flesh: "suffers word human"
    and divinity: "impassible divine"
    and condition: "(\<forall> p n. suffers p n \<longrightarrow> \<not> impassible n)"
  shows "((\<exists> n. suffers word n)) \<and> \<not> ((\<forall> p. ((\<exists> n. suffers p n)) \<longrightarrow> suffers p divine))"
proof -
  have a: "(\<exists>n. suffers word n) \<and> \<not> suffers word divine"
    by (rule the_one_person_can_suffer_in_one_nature_while_the_other_is_impassible[where word=word and humanity=human and divinity=divine and suffersIn=suffers and impassible=impassible, OF flesh divinity condition])
  then show ?thesis by blast
qed

lemma the_circumcised_child_can_profess_the_law_without_personal_need_of_its_remedy:
  fixes christ :: "'person"
    and submitsToRite circumcised needsRemission modelsObedience owesWholeLaw :: "'person \<Rightarrow> bool"
  assumes circumcision: "submitsToRite christ"
    and actualRite: "(\<forall> p. submitsToRite p \<longrightarrow> circumcised p)"
    and sinless: "\<not> needsRemission christ"
    and exampleRule: "(\<forall> p. submitsToRite p \<longrightarrow> modelsObedience p)"
    and paul: "(\<forall> p. circumcised p \<longrightarrow> owesWholeLaw p)"
  shows "(modelsObedience christ \<and> owesWholeLaw christ) \<and> \<not> ((\<forall> p. owesWholeLaw p \<longrightarrow> needsRemission p))"
proof -
  have good: "modelsObedience christ \<and> \<not> needsRemission christ"
    by (rule voluntary_observance_can_model_obedience_without_a_personal_need_for_remission[where undergoesRite=submitsToRite and needsRemission=needsRemission and exemplifiesObedience=modelsObedience, OF circumcision sinless exampleRule])
  then show ?thesis using paul actualRite circumcision by blast
qed

lemma the_rite_received_by_christ_cannot_be_identified_from_his_institution_of_another_baptism:
  fixes christ :: "'person"
    and johns christian :: "'rite"
    and receives institutes :: "'person \<Rightarrow> 'rite \<Rightarrow> bool"
  assumes history: "receives christ johns"
    and institution: "institutes christ christian"
    and distinct: "johns \<noteq> christian"
  shows "\<not> ((\<forall> r s. receives christ r \<longrightarrow> institutes christ s \<longrightarrow> r = s))"
proof -
  have witness: "\<exists>r s. receives christ r \<and> institutes christ s \<and> r \<noteq> s"
    by (rule the_rite_christ_receives_can_differ_from_the_one_he_institutes[where receives=receives and institutes=institutes and christ=christ and johnsRite=johns and christianRite=christian, OF history institution distinct])
  then show ?thesis by blast
qed

end
