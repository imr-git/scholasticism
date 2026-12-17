theory Aquinas_TheTwoTestsOfMeaningInJeromesLetterAndLombardsQuotation
  imports Aquinas_DivinePredicationAndTheVocabularyOfPerson Lombard_Predication_Arguments
begin

lemma the_two_textual_tests_explain_why_the_permission_for_hypostasis_depends_on_its_personal_or_essential_sense:
  fixes greekPerson latinPerson greekEssence :: "'use"
    and word :: "'use \<Rightarrow> 'word"
    and meaning :: "'use \<Rightarrow> 'sense"
    and usesGreek permitted :: "'use \<Rightarrow> bool"
  assumes "word greekPerson \<noteq> word latinPerson"
    "meaning greekPerson = meaning latinPerson"
    "word greekPerson = word greekEssence"
    "meaning greekPerson \<noteq> meaning greekEssence"
    "usesGreek greekPerson"
    "permitted greekPerson"
    "usesGreek greekEssence \<and> \<not> permitted greekEssence"
  shows "(\<not> (\<forall> x y. meaning x = meaning y \<longrightarrow> word x = word y) \<and> \<not> (\<forall> x y. word x = word y \<longrightarrow> meaning x = meaning y)) \<and> (\<not> (\<forall> x. usesGreek x \<longrightarrow> \<not> permitted x) \<and> \<not> (\<forall> x. usesGreek x \<longrightarrow> permitted x))"
  proof -
  note t = the_same_word_with_different_meanings_and_different_words_with_the_same_meaning_are_independent_tests_in_the_dispute_with_jerome[where greekPersonal=greekPerson and latinPersonal=latinPerson and greekEssential=greekEssence and word=word and meaning=meaning, OF assms(1-4)]
  note h = jeromes_acceptance_of_three_subsisting_persons_and_rejection_of_three_essences_distinguish_two_uses[where profession=greekPerson and confusion=greekEssence and usesWord=usesGreek and permitted=permitted, OF assms(5-7)]
  show ?thesis using t h by blast
qed

end
