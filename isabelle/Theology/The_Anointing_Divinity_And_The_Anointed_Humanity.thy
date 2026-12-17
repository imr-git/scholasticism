theory The_Anointing_Divinity_And_The_Anointed_Humanity
  imports Concrete_Predication Lombard_Hypostasis_And_Nature_Arguments
begin

lemma the_personal_predicate_of_generation_is_a_counterexample_to_an_unrestricted_transfer_to_nature:
  fixes nature :: "'p \<Rightarrow> 'n" and begotten :: "'p \<Rightarrow> bool" and generates :: "'n \<Rightarrow> 'n \<Rightarrow> bool"
  assumes personal: "begotten son" and one: "nature father = nature son" and noSelf: "\<forall>n. \<not> generates n n"
  shows "begotten son \<and> \<not> (\<forall>p. begotten p \<longrightarrow> generates (nature father) (nature p))"
proof -
  have test: "begotten son \<and> \<not> generates (nature father) (nature son)"
    by (rule the_common_essence_is_not_begotten_even_though_its_possessor_is_begotten
      [where father=father and son=son and nature=nature and begotten=begotten and generates=generates,
       OF personal one noSelf])
  then show ?thesis by blast
qed

lemma the_person_who_suffers_has_a_ground_for_passion_without_making_deity_passible:
  fixes passible :: "'n \<Rightarrow> bool" and ground :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
  assumes suffering: "ground son human" and proper: "\<And>n. passible n \<Longrightarrow> n = human" and distinct: "divine \<noteq> human"
  shows "(\<exists>n. ground son n) \<and> \<not> passible divine \<and> \<not> (\<forall>n. ground son human \<longrightarrow> passible n)"
proof -
  have result: "(\<exists>n. ground son n) \<and> \<not> passible divine"
    by (rule an_exclusive_property_does_not_pass_between_abstract_natures[where grounded=ground and son=son
      and in_nature=passible and divine=divine and human=human, OF suffering proper distinct])
  from result suffering show ?thesis by blast
qed

lemma calling_the_nature_incarnate_because_of_union_does_not_require_its_conversion_into_flesh:
  fixes united :: "'p \<Rightarrow> 'n \<Rightarrow> 'n \<Rightarrow> bool"
  assumes assumed: "united word divine human" and diff: "divine \<noteq> human"
  shows "(\<exists>p. united p divine human) \<and> \<not> (\<forall>p x y. united p x y \<longrightarrow> x = y)"
proof -
  have result: "united word divine human \<and> \<not> (\<forall>p x y. united p x y \<longrightarrow> x = y)"
    by (rule union_of_natures_in_one_person_does_not_require_conversion_of_either_nature
      [where united=united and word=word and divine=divine and human=human, OF assumed diff])
  then show ?thesis by blast
qed

lemma a_participated_saving_power_does_not_confer_the_uncreated_mode_or_reverse_the_direction_of_reception:
  fixes receivedFrom :: "'n \<Rightarrow> 'n \<Rightarrow> 'a \<Rightarrow> bool" and communicable :: "'a \<Rightarrow> bool"
  assumes "receivedFrom human divine saves" "\<And>n m a. receivedFrom n m a \<Longrightarrow> communicable a"
    "\<not> communicable uncreated" "\<And>a. \<not> receivedFrom divine human a"
  shows "(communicable saves \<and> \<not> receivedFrom human divine uncreated) \<and>
    \<not> (\<forall>n m a. receivedFrom n m a \<longrightarrow> receivedFrom m n a) \<and> saves \<noteq> uncreated"
  using assms by blast

datatype three_designations = ChristName | SonOfGodName | JesusName
datatype indicated_nature = BothNatures | OnlyDivine | OnlyHuman
fun nature_signified :: "three_designations \<Rightarrow> indicated_nature" where
  "nature_signified ChristName = BothNatures" | "nature_signified SonOfGodName = OnlyDivine"
| "nature_signified JesusName = OnlyHuman"
lemma the_three_concrete_designations_can_differ_in_meaning_while_denoting_one_whole_person:
  fixes son :: "'p" and n m :: three_designations
  defines "denotes \<equiv> \<lambda>_ :: three_designations. son"
  shows "denotes n = denotes m \<and> nature_signified ChristName \<noteq> nature_signified SonOfGodName \<and>
    nature_signified SonOfGodName \<noteq> nature_signified JesusName"
  by (simp add: denotes_def)

end
