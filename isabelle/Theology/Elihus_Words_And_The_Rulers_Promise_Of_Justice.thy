theory Elihus_Words_And_The_Rulers_Promise_Of_Justice
  imports Persons_Wronged_And_Persons_Responsible
begin

lemma a_rebuke_for_breach_of_office_and_an_injurious_accusation_can_address_the_same_ruler:
  fixes addressed :: "'a \<Rightarrow> 'p" and justified injurious :: "'a \<Rightarrow> bool"
  assumes "addressed publicRebuke = ruler \<and> addressed insult = ruler"
    "justified publicRebuke \<and> injurious insult" "\<forall> a. justified a \<longrightarrow> \<not> injurious a"
  shows "publicRebuke \<noteq> insult \<and> \<not> (\<forall> a. addressed a = ruler \<longrightarrow> injurious a) \<and>
    \<not> (\<forall> a b. addressed a = addressed b \<longrightarrow> (injurious a \<longleftrightarrow> injurious b))" using assms by metis

end
