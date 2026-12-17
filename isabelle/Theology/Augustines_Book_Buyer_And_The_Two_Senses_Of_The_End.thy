theory Augustines_Book_Buyer_And_The_Two_Senses_Of_The_End
  imports Attainment_Of_The_End
begin

lemma the_buyers_election_of_a_just_price_breaks_the_commercial_maxim_while_leaving_the_desire_for_happiness_intact:
  fixes ask pay :: "'p \<Rightarrow> nat" and buyer :: "'p"
  assumes low: "ask buyer < justPrice" and paid: "pay buyer = justPrice" and common: "\<forall>p. seeksHappiness p"
  shows "(\<exists>p. seeksHappiness p \<and> ask p < pay p) \<and> \<not> (\<forall>p. pay p \<le> ask p)"
proof -
  have higher: "ask buyer < pay buyer" using low paid by simp
  from higher common show ?thesis by (meson not_less)
qed

lemma the_animals_sensation_survives_the_exclusion_of_beatitude_through_the_missing_middle_term_of_knowledge:
  fixes animal :: "'a" and rational scientific sentient blessed :: "'a \<Rightarrow> bool"
  assumes sense: "sentient animal" and lacks: "\<not> rational animal"
    and knowledge: "\<forall>x. scientific x \<longrightarrow> rational x" and beatitude: "\<forall>x. blessed x \<longrightarrow> scientific x"
  shows "sentient animal \<and> \<not> scientific animal \<and> \<not> blessed animal \<and> \<not> (\<forall>x. sentient x \<longrightarrow> blessed x)"
  using assms by blast

lemma calling_beatitude_the_attainment_of_the_end_excludes_inference_from_the_shared_object_in_the_printed_reply:
  fixes god :: "'g" and endOf :: "'a \<Rightarrow> 'g" and rational knowsAndLoves blessed :: "'a \<Rightarrow> bool"
  assumes creation: "\<And>x. endOf x = god" and mode: "\<And>x. knowsAndLoves x \<Longrightarrow> rational x"
    and receives: "knowsAndLoves person" and nonrational: "\<not> rational animal"
    and gloss: "\<forall>x. blessed x \<longleftrightarrow> knowsAndLoves x"
  shows "blessed person \<and> (\<exists>x. endOf x = endOf person \<and> \<not> blessed x)"
proof -
  have witnessed: "knowsAndLoves person \<and> (\<exists>x. endOf x = endOf person \<and> \<not> knowsAndLoves x)"
    by (rule sharing_the_object_of_finality_does_not_confer_rational_fruition[where g=god and last_object=endOf and rational=rational and knows_and_loves=knowsAndLoves and human=person and other=animal, OF creation mode receives nonrational])
  from witnessed gloss show ?thesis by blast
qed

end
