theory The_Two_Prohibitions_Cited_From_Exodus
  imports Fame_And_Power
begin

lemma agreement_on_the_ruler_in_the_second_clause_does_not_identify_the_referent_of_the_first_clause:
  fixes god ruler :: "'s"
  assumes distinct: "god \<noteq> ruler"
  shows "\<exists>(godReading :: bool \<Rightarrow> 's) (judgesReading :: bool \<Rightarrow> 's).
    godReading False = ruler \<and> judgesReading False = ruler \<and> godReading True = god \<and> judgesReading True = ruler \<and>
    \<not> (\<forall>clause. godReading clause = judgesReading clause)"
  by (rule exI[of _ "\<lambda>first. if first then god else ruler"], rule exI[of _ "\<lambda>_. ruler"]) (auto simp: distinct)

end
