theory The_Further_Obligation_In_Aquinas_Example_Of_Adultery
  imports The_Place_Of_A_Taking_And_Its_Amount
begin

lemma a_breach_of_marital_fidelity_can_add_a_wrong_of_justice_to_an_act_already_classified_by_its_end:
  fixes firstKind :: "'a \<Rightarrow> 'k" and breach :: "'a \<Rightarrow> bool"
  assumes "firstKind adultery = firstKind simple" "breach adultery" "\<not> breach simple"
  shows "(firstKind adultery = firstKind simple \<and> adultery \<noteq> simple) \<and>
    \<not> (\<forall> a b. firstKind a = firstKind b \<longrightarrow> (breach a \<longleftrightarrow> breach b))"
  using what_is_incidental_to_one_description_can_enter_a_more_specific_rational_object[where holy=adultery and ordinary=simple and kindOfTaking=firstKind and violatesPlace=breach] assms by metis

end
