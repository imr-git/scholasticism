theory One_Speaker_And_Two_Grounds_For_His_Predicates
  imports Concrete_Predication Lombard_Hypostasis_And_Nature_Arguments
begin

lemma affirming_and_denying_change_of_the_same_subject_requires_distinct_respects:
  fixes changes :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes "changes word human" "\<not> changes word divine"
  shows "human \<noteq> divine \<and> (\<exists>n. changes word n) \<and> \<not> (\<forall>n. changes word n)"
  using assms by blast

lemma the_one_called_lord_of_glory_can_suffer_in_the_flesh_without_suffering_in_divinity:
  fixes ground :: "'p \<Rightarrow> 'n \<Rightarrow> 'a \<Rightarrow> bool"
  assumes same: "word = man" and suffers: "ground man human cross" and glory: "ground word divine eternal"
    and impassible: "\<not> ground word divine cross"
  shows "ground word human cross \<and> ground man divine eternal \<and> \<not> ground man divine cross \<and> \<not> (\<forall>n. ground word n cross)"
proof -
  have exchange: "ground word human cross \<and> ground man divine eternal"
    by (rule communication_of_idioms_preserves_the_respect[where ground=ground and word=word and man=man
      and human=human and divine=divine and born=cross and eternal=eternal, OF same suffers glory])
  from exchange impassible same show ?thesis by blast
qed

lemma a_humiliation_freely_chosen_for_salvation_can_be_real_without_injuring_divinity:
  fixes chosenForSalvation belongsToHumanity injuresDeity :: "'a \<Rightarrow> bool"
  assumes "chosenForSalvation passion" "belongsToHumanity passion" "\<And>a. chosenForSalvation a \<Longrightarrow> \<not> injuresDeity a"
  shows "(\<exists>a. chosenForSalvation a \<and> belongsToHumanity a \<and> \<not> injuresDeity a) \<and> \<not> (\<forall>a. belongsToHumanity a \<longrightarrow> injuresDeity a)"
  using assms by blast

lemma bearing_the_assumed_humanity_does_not_make_the_assuming_word_an_assumed_person:
  fixes borneBy :: "'n \<Rightarrow> 'p \<Rightarrow> bool" and assumedNature :: "'n \<Rightarrow> bool" and assumedPerson :: "'p \<Rightarrow> bool"
  assumes assumed: "assumedNature human" and bears: "borneBy human word"
    and unique: "\<forall>p. borneBy human p \<longrightarrow> p = word"
    and other: "\<And>p. assumedPerson p \<Longrightarrow> \<exists>q. q \<noteq> p \<and> borneBy human q"
  shows "(\<exists>n. assumedNature n \<and> borneBy n word) \<and> \<not> assumedPerson word"
proof -
  have one: "(\<exists>n. assumedNature n \<and> borneBy n word) \<and> \<not> (\<exists>p. p \<noteq> word \<and> borneBy human p)"
    by (rule concrete_reference_to_the_assumed_humanity_does_not_supply_a_second_person
      [where borneBy=borneBy and assumed=assumedNature and human=human and word=word, OF assumed bears unique])
  from one other show ?thesis by blast
qed

datatype concrete_designation = CommonChristName | SpecificWordName | SpecificManName
datatype ground_of_saying = DivineGround | HumanGround
fun restricted_usage :: "concrete_designation \<Rightarrow> ground_of_saying \<Rightarrow> bool" where
  "restricted_usage CommonChristName g = True"
| "restricted_usage SpecificWordName g = (g = DivineGround)"
| "restricted_usage SpecificManName g = (g = HumanGround)"

lemma agreement_on_what_is_said_of_christ_does_not_settle_what_may_be_said_of_the_word:
  "restricted_usage CommonChristName g \<and> \<not> restricted_usage SpecificWordName HumanGround \<and>
   \<not> restricted_usage SpecificManName DivineGround \<and> \<not> (\<forall>n g. restricted_usage CommonChristName g \<longrightarrow> restricted_usage n g)"
proof -
  have counter: "restricted_usage CommonChristName HumanGround \<and> \<not> restricted_usage SpecificWordName HumanGround" by simp
  have "\<not> (\<forall>n g. restricted_usage CommonChristName g \<longrightarrow> restricted_usage n g)" using counter by blast
  then show ?thesis by simp
qed

end
