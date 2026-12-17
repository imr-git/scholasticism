theory The_Readings_Of_Augustine_On_The_Living_Bread
  imports Lombard_Eucharistic_Signs_And_Participation_Arguments
begin

lemma the_two_forms_of_the_bread_clause_leave_the_believer_related_to_the_same_person_in_the_spiritual_reading:
  fixes aquinas lombard :: "'r"
    and christ :: "'p"
    and believes eats :: "'r \<Rightarrow> 'p"
    and namesWine :: "'r \<Rightarrow> bool"
  assumes "believes aquinas = christ"
    "believes lombard = christ"
    "\<forall> r. eats r = believes r"
    "\<not> namesWine aquinas"
    "namesWine lombard"
  shows "(eats aquinas = christ \<and> eats lombard = christ) \<and> \<not> (\<forall> r s. eats r = eats s \<longrightarrow> (namesWine r \<longleftrightarrow> namesWine s))"
proof -
  have readings: "(eats aquinas = christ \<and> eats lombard = christ) \<and> (aquinas \<noteq> lombard \<and> eats aquinas = eats lombard) \<and> \<not> (\<forall> r s. eats r = eats s \<longrightarrow> (namesWine r \<longleftrightarrow> namesWine s))"
    by (rule the_person_named_as_the_one_believed_in_and_eaten_remains_christ_under_both_readings_of_the_bread_clause[where homily=aquinas and master=lombard and christ=christ and believedIn=believes and eatenInwardly=eats and mentionsWine=namesWine, OF assms(1-5)])
  from readings show ?thesis by blast
qed

end
