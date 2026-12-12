theory The_Place_Of_A_Taking_And_Its_Amount
  imports Moral_Goodness Lombard_Decalogue_And_Veracity_Arguments
begin

lemma the_place_of_an_ordinary_possession_can_be_what_makes_its_taking_sacrilegious:
  fixes a :: "'taking"
    and sacredObject theft sacrilege :: "'taking \<Rightarrow> bool"
    and whereTaken :: "'taking \<Rightarrow> 'place"
    and sacred :: "'place \<Rightarrow> bool"
    and violates :: "'taking \<Rightarrow> 'place \<Rightarrow> bool"
  assumes theftCase: "theft a"
    and ordinaryObject: "\<not> sacredObject a"
    and holyPlace: "sacred (whereTaken a)"
    and orderOfPlace: "(\<forall> x q. theft x \<longrightarrow> q = whereTaken x \<longrightarrow> sacred q \<longrightarrow> violates x q)"
    and profanation: "(\<forall> x q. sacred q \<longrightarrow> violates x q \<longrightarrow> sacrilege x)"
    and lombard: "(\<forall> x. sacrilege x \<longleftrightarrow> (sacredObject x \<or> sacred (whereTaken x)))"
  shows "(theft a \<and> sacrilege a) \<and> (\<not> sacredObject a \<and> sacred (whereTaken a)) \<and> \<not> ((\<forall> x. sacrilege x \<longrightarrow> sacredObject x))"
proof -
  have taking: "theft a \<and> sacrilege a" by (rule sacred_place_can_specify_theft[where theft=theft and sacrilege=sacrilege and place=whereTaken and sacred=sacred and violates=violates and a=a, OF theftCase holyPlace orderOfPlace profanation])
  have three: "\<forall>x. sacrilege x \<longleftrightarrow> ((sacredObject x \<and> sacred (whereTaken x)) \<or> (\<not> sacredObject x \<and> sacred (whereTaken x)) \<or> (sacredObject x \<and> \<not> sacred (whereTaken x)))"
    by (rule three_cases_of_sacrilege_exhaust_takings_involving_a_sacred_object_or_a_sacred_place[where sacredObject=sacredObject and sacredPlace="\<lambda>x. sacred (whereTaken x)" and sacrilege=sacrilege, OF lombard])
  have middle: "\<not> sacredObject a \<and> sacred (whereTaken a)" using three taking ordinaryObject by blast
  show ?thesis using taking middle by blast
qed

lemma what_is_incidental_to_one_description_can_enter_a_more_specific_rational_object:
  fixes holy ordinary :: "'act"
    and kindOfTaking :: "'act \<Rightarrow> 'kind"
    and violatesPlace :: "'act \<Rightarrow> bool"
  assumes oneTheftKind: "kindOfTaking holy = kindOfTaking ordinary"
    and special: "violatesPlace holy"
    and otherwise: "\<not> violatesPlace ordinary"
  shows "kindOfTaking holy = kindOfTaking ordinary \<and> \<not> ((\<forall> x y. kindOfTaking x = kindOfTaking y \<longrightarrow> (violatesPlace x \<longleftrightarrow> violatesPlace y)))"
using assms by blast

lemma the_number_of_circumstances_is_not_the_number_of_distinct_rational_obligations:
  fixes place incidental :: "'condition"
    and accompanies specialOrder :: "'condition \<Rightarrow> bool"
  assumes whereabouts: "accompanies place \<and> specialOrder place"
    and extra: "accompanies incidental \<and> \<not> specialOrder incidental"
  shows "place \<noteq> incidental \<and> \<not> ((\<forall> c. accompanies c \<longrightarrow> specialOrder c))"
using assms by blast

lemma larger_and_smaller_thefts_can_be_unequal_in_gravity_and_equal_in_kind:
  fixes large small :: "'act"
    and theftKind :: "'kind"
    and takingAnothers :: "'act \<Rightarrow> bool"
    and moralKind :: "'act \<Rightarrow> 'kind"
    and exceeds graver :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes kindRule: "(\<forall> x. takingAnothers x \<longrightarrow> moralKind x = theftKind)"
    and largerTheft: "takingAnothers large"
    and smallerTheft: "takingAnothers small"
    and amount: "exceeds large small"
    and severity: "(\<forall> x y. takingAnothers x \<longrightarrow> takingAnothers y \<longrightarrow> exceeds x y \<longrightarrow> graver x y)"
  shows "(moralKind large = moralKind small \<and> graver large small) \<and> \<not> ((\<forall> x y. graver x y \<longrightarrow> moralKind x \<noteq> moralKind y))"
proof -
  have h: "moralKind large = moralKind small \<and> graver large small" by (rule degree_can_vary_without_change_of_species[where takingAnother=takingAnothers and species=moralKind and theft=theftKind and exceeds=exceeds and graver=graver and large=large and small=small, OF kindRule largerTheft smallerTheft amount severity])
  then show ?thesis by blast
qed

lemma an_aggravation_by_quantity_depends_on_the_prior_wrong_in_the_taking:
  fixes own other :: "'act"
    and amount :: "'act \<Rightarrow> nat"
    and wrongful :: "'act \<Rightarrow> bool"
  assumes equalAmount: "amount own = amount other"
    and permitted: "\<not> wrongful own"
    and unjust: "wrongful other"
  shows "\<not> ((\<forall> a b. amount a = amount b \<longrightarrow> (wrongful a \<longleftrightarrow> wrongful b)))"
using assms by blast

lemma successive_degrees_can_have_different_numbers_and_one_class:
  "\<exists>classOf :: nat \<Rightarrow> unit. \<forall>n. n \<noteq> n+1 \<and> classOf n = classOf (n+1)"
  by (rule exI[of _ "\<lambda>_. ()"]) simp

end
