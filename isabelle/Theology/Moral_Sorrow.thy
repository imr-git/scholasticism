theory Moral_Sorrow
  imports Moral_Delight_Value
begin

lemma pain_requires_apprehended_injury:
  fixes pain perceived presentEvil :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and p :: "'p"
    and e :: "'e"
  assumes "\<forall> x y. pain x y \<longrightarrow> perceived x y \<and> presentEvil x y"
    "\<not> perceived p e"
  shows "\<not> pain p e"
  using assms by blast

lemma sorrow_is_a_species_of_pain:
  fixes pain interior sorrow :: "'a \<Rightarrow> bool"
    and externalSensation :: "'a"
  assumes "\<forall> x. sorrow x \<longrightarrow> pain x \<and> interior x"
    "pain externalSensation"
    "\<not> interior externalSensation"
  shows "(\<forall> x. sorrow x \<longrightarrow> pain x) \<and> \<not> (\<forall> x. pain x \<longrightarrow> sorrow x)"
  using assms by blast

lemma pain_and_delight_have_opposed_termini:
  fixes terminus :: "'a \<Rightarrow> 'g"
    and opposites :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and contrary :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and pain pleasure :: "'a"
    and good evil :: "'g"
  assumes "terminus pain = evil"
    "terminus pleasure = good"
    "opposites evil good"
    "\<forall> x y. opposites (terminus x) (terminus y) \<longrightarrow> contrary x y"
  shows "contrary pain pleasure"
  using assms by metis

lemma sorrow_and_joy_can_agree_in_direction:
  fixes pursues rejects :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and opposed :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and aligned :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and joy grief :: "'a"
    and good evil :: "'g"
  assumes "pursues joy good"
    "rejects grief evil"
    "opposed good evil"
    "\<forall> x y g e. pursues x g \<longrightarrow> rejects y e \<longrightarrow> opposed g e \<longrightarrow> aligned x y"
  shows "aligned joy grief"
  using assms by blast

lemma no_per_se_contrary_to_delight_in_contemplating:
  fixes knowledgeOf :: "'g \<Rightarrow> 'k"
    and contrary :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and x y :: "'g"
  assumes "knowledgeOf x = knowledgeOf y"
    "\<forall> k. \<not> contrary k k"
  shows "\<not> contrary (knowledgeOf x) (knowledgeOf y)"
  using assms by metis

lemma pursuit_of_good_prior_to_avoidance:
  fixes forSakeOf primaryTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and pursuit flight :: "'a"
  assumes "forSakeOf flight pursuit"
    "\<forall> x y. forSakeOf x y \<longrightarrow> primaryTo y x"
    "\<forall> x y. primaryTo x y \<longrightarrow> \<not> primaryTo y x"
  shows "primaryTo pursuit flight \<and> \<not> primaryTo flight pursuit"
  using assms by blast

lemma interior_apprehension_wider_than_touch:
  fixes touch interior :: "'g \<Rightarrow> bool"
    and loss :: "'g"
  assumes "\<forall> x. touch x \<longrightarrow> interior x"
    "interior loss"
    "\<not> touch loss"
  shows "(\<forall> x. touch x \<longrightarrow> interior x) \<and> \<not> (\<forall> x. interior x \<longrightarrow> touch x)"
  using assms by blast

lemma pity_and_envy_apply_sorrow_to_another:
  fixes regardsAsLoss :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and othersEvil othersGood :: "'g \<Rightarrow> bool"
    and pity envy :: "'a"
    and injury benefit :: "'g"
  assumes "regardsAsLoss pity injury \<and> othersEvil injury"
    "regardsAsLoss envy benefit \<and> othersGood benefit"
    "\<forall> g. othersGood g \<longrightarrow> \<not> othersEvil g"
  shows "regardsAsLoss pity injury \<and> regardsAsLoss envy benefit \<and> injury \<noteq> benefit"
  using assms by metis

end
