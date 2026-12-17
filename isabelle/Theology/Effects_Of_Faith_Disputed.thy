theory Effects_Of_Faith_Disputed
  imports Causes_Of_Faith_Disputed Faith_Effects
begin

lemma if_the_same_fear_precedes_faith_it_cannot_also_depend_on_faith_in_the_same_strict_order:
  fixes earlier causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and fear faith :: "'a"
  assumes "earlier fear faith"
    "\<forall> a b. causes a b \<longrightarrow> earlier a b"
    "\<forall> a b. earlier a b \<longrightarrow> \<not> earlier b a"
  shows "\<not> causes faith fear"
  using assms by blast

lemma excluding_a_common_cause_for_all_contrary_effects_would_separate_faith_from_fear:
  fixes contrary causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and faith hope fear :: "'a"
  assumes "contrary hope fear"
    "causes faith hope"
    "\<forall> a b c. contrary b c \<longrightarrow> causes a b \<longrightarrow> \<not> causes a c"
  shows "\<not> causes faith fear"
  using assms by blast

lemma preventing_one_formal_object_from_having_effects_about_a_contrary_object_would_exclude_fear:
  fixes objectOf :: "'a \<Rightarrow> 'o"
    and contrary :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and faith fear :: "'a"
  assumes "contrary (objectOf faith) (objectOf fear)"
    "\<forall> a b. contrary (objectOf a) (objectOf b) \<longrightarrow> \<not> causes a b"
  shows "\<not> causes faith fear"
  using assms by blast

lemma james_links_belief_with_trembling_without_assuming_a_good_disposition:
  fixes affirms trembles :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "affirms witness \<and> trembles witness"
  shows "\<not> (\<forall> p. affirms p \<longrightarrow> \<not> trembles p)"
  using assms by blast

lemma an_initial_belief_can_lead_to_reverence_and_reverence_to_a_further_assent:
  fixes disposesTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and initialBelief reverence furtherBelief :: "'a"
  assumes "disposesTo initialBelief reverence"
    "disposesTo reverence furtherBelief"
    "initialBelief \<noteq> furtherBelief"
  shows "\<exists> a b c. a \<noteq> c \<and> disposesTo a b \<and> disposesTo b c"
  using assms by blast

lemma one_faith_can_generate_hope_and_fear_through_distinct_objects_of_judgment:
  fixes believed groundsHope groundsFear :: "'c \<Rightarrow> bool"
    and reward punishment :: "'c"
  assumes "believed reward \<and> groundsHope reward"
    "believed punishment \<and> groundsFear punishment"
    "reward \<noteq> punishment"
  shows "\<exists> x y. x \<noteq> y \<and> believed x \<and> groundsHope x \<and> believed y \<and> groundsFear y"
  using assms by blast

lemma the_good_formal_ground_of_faith_can_authorize_a_claim_about_a_feared_evil:
  fixes ground :: "'c \<Rightarrow> 'g"
    and concernsEvil canPromptFear :: "'c \<Rightarrow> bool"
    and firstTruth :: "'g"
    and judgmentOnPunishment :: "'c"
  assumes "ground judgmentOnPunishment = firstTruth"
    "concernsEvil judgmentOnPunishment"
    "\<forall> c. concernsEvil c \<longrightarrow> canPromptFear c"
  shows "\<exists> c. ground c = firstTruth \<and> canPromptFear c"
  using assms by blast

lemma subject_confined_causation_would_exclude_direct_intellectual_effects_on_affection:
  fixes subjectOf :: "'a \<Rightarrow> 'f"
    and causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and faith purification :: "'a"
  assumes "subjectOf faith \<noteq> subjectOf purification"
    "\<forall> a b. causes a b \<longrightarrow> subjectOf a = subjectOf b"
  shows "\<not> causes faith purification"
  using assms by blast

lemma unformed_faith_supplies_an_objection_to_the_claim_of_automatic_complete_purity:
  fixes hasFaith impure :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasFaith person"
    "impure person"
  shows "\<not> (\<forall> p. hasFaith p \<longrightarrow> \<not> impure p)"
  using assms by blast

lemma equating_every_intellectual_purification_with_removal_of_obscurity_would_exclude_faiths_purifying_role:
  fixes obscure purifiesIntellect :: "'a \<Rightarrow> bool"
    and faith :: "'a"
  assumes "obscure faith"
    "\<forall> a. purifiesIntellect a \<longrightarrow> \<not> obscure a"
  shows "\<not> purifiesIntellect faith"
  using assms by blast

lemma peters_witness_at_the_council_names_faith_in_the_purification_of_hearts:
  fixes throughFaith purified :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "throughFaith hearer \<and> purified hearer"
  shows "\<exists> p. throughFaith p \<and> purified p"
  using assms by blast

lemma apprehending_a_good_can_move_the_affections_across_a_distinction_of_powers:
  fixes understoodAsGood aptToMoveAffection :: "'o \<Rightarrow> bool"
    and good :: "'o"
  assumes "understoodAsGood good"
    "\<forall> x. understoodAsGood x \<longrightarrow> aptToMoveAffection x"
  shows "\<exists> x. understoodAsGood x \<and> aptToMoveAffection x"
  using assms by blast

lemma removal_of_one_opposed_error_need_not_remove_every_kind_of_impurity:
  fixes hasUnformedFaith opposedErrorCleared completelyPurified :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "hasUnformedFaith believer"
    "\<forall> p. hasUnformedFaith p \<longrightarrow> opposedErrorCleared p"
    "\<not> completelyPurified believer"
  shows "\<exists> p. opposedErrorCleared p \<and> \<not> completelyPurified p"
  using assms by blast

lemma an_obscurity_due_to_the_natural_limits_of_a_knower_need_not_be_moral_impurity:
  fixes naturalObscurity moralImpurity :: "'p \<Rightarrow> bool"
    and wayfarer :: "'p"
  assumes "naturalObscurity wayfarer"
    "\<not> moralImpurity wayfarer"
  shows "\<not> (\<forall> p. naturalObscurity p \<longrightarrow> moralImpurity p)"
  using assms by blast

end
