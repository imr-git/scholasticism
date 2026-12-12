theory Moral_Goodness
  imports Moral_Command
begin

lemma privation_and_goodness_in_a_respect:
  fixes actual goodInBeing whole :: "'act \<Rightarrow> bool"
    and due has :: "'act \<Rightarrow> 'f \<Rightarrow> bool"
    and a :: "'act"
    and feature :: "'f"
  assumes "\<forall> x. actual x \<longrightarrow> goodInBeing x"
    "\<forall> x f. whole x \<longrightarrow> due x f \<longrightarrow> has x f"
    "actual a"
    "due a feature"
    "\<not> has a feature"
  shows "goodInBeing a \<and> \<not> whole a"
  using assms by blast

lemma object_gives_first_moral_determination:
  fixes object :: "'act \<Rightarrow> 'g"
    and fromObject :: "'g \<Rightarrow> 's"
    and species :: "'act \<Rightarrow> 's"
    and suitable :: "'s \<Rightarrow> bool"
    and a :: "'act"
    and ownGood :: "'g"
  assumes "object a = ownGood"
    "\<forall> x. species x = fromObject (object x)"
    "suitable (fromObject ownGood)"
  shows "suitable (species a)"
  using assms by metis

lemma circumstance_can_spoil_an_objectively_fitting_act:
  fixes fittingObject entirelyGood :: "'act \<Rightarrow> bool"
    and required observed :: "'act \<Rightarrow> 'c \<Rightarrow> bool"
    and a :: "'act"
    and missing :: "'c"
  assumes "fittingObject a"
    "required a missing"
    "\<not> observed a missing"
    "\<forall> x c. entirelyGood x \<longrightarrow> required x c \<longrightarrow> observed x c"
  shows "fittingObject a \<and> \<not> entirelyGood a"
  using assms by blast

lemma end_is_a_distinct_source_of_goodness:
  fixes suitableObject dueCircumstances whole :: "'act \<Rightarrow> bool"
    and endOf :: "'act \<Rightarrow> 'g"
    and suitableEnd :: "'g \<Rightarrow> bool"
    and a :: "'act"
    and purpose :: "'g"
  assumes "suitableObject a"
    "dueCircumstances a"
    "\<forall> x. whole x \<longrightarrow> suitableEnd (endOf x)"
    "endOf a = purpose"
    "\<not> suitableEnd purpose"
  shows "suitableObject a \<and> dueCircumstances a \<and> \<not> whole a"
  using assms by metis

lemma rational_difference_distinguishes_moral_species:
  fixes species :: "'act \<Rightarrow> 's"
    and fitsReason :: "'s \<Rightarrow> bool"
    and good evil :: "'act"
  assumes "fitsReason (species good)"
    "\<not> fitsReason (species evil)"
  shows "species good \<noteq> species evil"
  using assms by metis

lemma inner_and_outer_specification:
  fixes object endOf :: "'act \<Rightarrow> 'g"
    and material formal :: "'g \<Rightarrow> 's"
    and x y :: "'act"
  assumes "object x = object y"
    "formal (endOf x) \<noteq> formal (endOf y)"
  shows "material (object x) = material (object y) \<and> formal (endOf x) \<noteq> formal (endOf y)"
  using assms by metis

lemma accidentally_conjoined_species_can_diverge:
  fixes theft adulterousPurpose :: "'act \<Rightarrow> bool"
    and both other :: "'act"
  assumes "theft both \<and> adulterousPurpose both"
    "theft other \<and> \<not> adulterousPurpose other"
  shows "(\<exists> a. theft a \<and> adulterousPurpose a) \<and> \<not> (\<forall> a. theft a \<longrightarrow> adulterousPurpose a)"
  using assms by blast

lemma neutral_in_species:
  fixes containsDue containsDisorder goodInSpecies evilInSpecies :: "'g \<Rightarrow> bool"
    and liftingStraw :: "'g"
  assumes "\<not> containsDue liftingStraw \<and> \<not> containsDisorder liftingStraw"
    "\<forall> g. goodInSpecies g \<longrightarrow> containsDue g"
    "\<forall> g. evilInSpecies g \<longrightarrow> containsDisorder g"
  shows "\<not> goodInSpecies liftingStraw \<and> \<not> evilInSpecies liftingStraw"
  using assms by blast

lemma individual_deliberate_act_is_not_neutral:
  fixes deliberated neutralInKind dueEnd dueCircumstances individuallyGood individuallyEvil :: "'act \<Rightarrow> bool"
    and a :: "'act"
  assumes "deliberated a"
    "neutralInKind a"
    "\<forall> x. neutralInKind x \<longrightarrow> dueCircumstances x \<longrightarrow> dueEnd x \<longrightarrow> individuallyGood x"
    "\<forall> x. deliberated x \<longrightarrow> \<not> dueCircumstances x \<longrightarrow> individuallyEvil x"
    "\<forall> x. deliberated x \<longrightarrow> \<not> dueEnd x \<longrightarrow> individuallyEvil x"
  shows "individuallyGood a \<or> individuallyEvil a"
  using assms by blast

lemma sacred_place_can_specify_theft:
  fixes theft sacrilege :: "'act \<Rightarrow> bool"
    and place :: "'act \<Rightarrow> 'place"
    and sacred :: "'place \<Rightarrow> bool"
    and violates :: "'act \<Rightarrow> 'place \<Rightarrow> bool"
    and a :: "'act"
  assumes "theft a"
    "sacred (place a)"
    "\<forall> x p. theft x \<longrightarrow> p = place x \<longrightarrow> sacred p \<longrightarrow> violates x p"
    "\<forall> x p. sacred p \<longrightarrow> violates x p \<longrightarrow> sacrilege x"
  shows "theft a \<and> sacrilege a"
  using assms by blast

lemma degree_can_vary_without_change_of_species:
  fixes takingAnother :: "'act \<Rightarrow> bool"
    and species :: "'act \<Rightarrow> 's"
    and theft :: "'s"
    and exceeds graver :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
    and large small :: "'act"
  assumes "\<forall> x. takingAnother x \<longrightarrow> species x = theft"
    "takingAnother large"
    "takingAnother small"
    "exceeds large small"
    "\<forall> x y. takingAnother x \<longrightarrow> takingAnother y \<longrightarrow> exceeds x y \<longrightarrow> graver x y"
  shows "species large = species small \<and> graver large small"
  using assms by metis

end
