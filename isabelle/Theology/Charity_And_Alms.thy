theory Charity_And_Alms
  imports Charity_And_Beneficence
begin

lemma mercy_mediates_the_reference_of_almsgiving_to_charity:
  fixes movedBy :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and springsFrom :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and give :: "'a"
    and mercy charity :: "'v"
  assumes "movedBy give mercy"
    "springsFrom mercy charity"
    "\<forall> a v w. movedBy a v \<longrightarrow> springsFrom v w \<longrightarrow> movedBy a w"
  shows "movedBy give charity"
  using assms by blast

lemma different_remedies_are_distinguished_by_the_needs_they_answer:
  fixes principalNeed :: "'w \<Rightarrow> 'n"
    and food instruction :: "'w"
    and hunger ignorance :: "'n"
  assumes "principalNeed food = hunger"
    "principalNeed instruction = ignorance"
    "hunger \<noteq> ignorance"
  shows "food \<noteq> instruction"
  using assms by metis

lemma immediate_need_can_reverse_the_order_of_two_gifts:
  fixes higherInKind neededFirst :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and instruction food :: "'g"
  assumes "higherInKind instruction food"
    "neededFirst food instruction"
    "\<forall> x y. neededFirst x y \<longrightarrow> \<not> neededFirst y x"
  shows "\<not> (\<forall> x y. higherInKind x y \<longrightarrow> neededFirst x y)"
  using assms by blast

lemma a_bodily_gift_can_have_a_spiritual_effect_through_the_recipient:
  fixes receivesBodilyAid praysForBenefactor :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and gift :: "'a"
    and recipient :: "'p"
  assumes "receivesBodilyAid recipient gift"
    "\<forall> p. receivesBodilyAid p gift \<longrightarrow> praysForBenefactor p gift"
  shows "\<exists> p. receivesBodilyAid p gift \<and> praysForBenefactor p gift"
  using assms by blast

lemma an_unmet_extreme_need_can_make_assistance_obligatory:
  fixes urgent lacksOtherAid :: "'p \<Rightarrow> bool"
    and surplus :: "'g \<Rightarrow> bool"
    and dutyToGive :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
    and goods :: "'g"
  assumes "urgent person"
    "lacksOtherAid person"
    "surplus goods"
    "\<forall> g p. surplus g \<longrightarrow> urgent p \<longrightarrow> lacksOtherAid p \<longrightarrow> dutyToGive g p"
  shows "\<exists> g. surplus g \<and> dutyToGive g person"
  using assms by blast

lemma what_is_due_for_dependents_limits_discretionary_distribution:
  fixes neededForDependents disposable ordinaryDiscretionaryAlms :: "'g \<Rightarrow> bool"
    and goods :: "'g"
  assumes "neededForDependents goods"
    "\<forall> g. neededForDependents g \<longrightarrow> \<not> disposable g"
    "\<forall> g. ordinaryDiscretionaryAlms g \<longrightarrow> disposable g"
  shows "\<not> ordinaryDiscretionaryAlms goods"
  using assms by blast

lemma a_prior_claim_of_restitution_excludes_disposal_as_ones_own_alms:
  fixes owedInRestitution disposableAsOwn ownAlms :: "'g \<Rightarrow> bool"
    and goods :: "'g"
  assumes "owedInRestitution goods"
    "\<forall> g. owedInRestitution g \<longrightarrow> \<not> disposableAsOwn g"
    "\<forall> g. ownAlms g \<longrightarrow> disposableAsOwn g"
  shows "\<not> ownAlms goods"
  using assms by blast

lemma authority_over_some_goods_need_not_extend_to_every_good:
  fixes entrusted freelyDisposable mayGive :: "'g \<Rightarrow> bool"
    and managed personal :: "'g"
  assumes "entrusted managed"
    "freelyDisposable personal"
    "\<forall> g. freelyDisposable g \<longrightarrow> mayGive g"
    "\<forall> g. entrusted g \<longrightarrow> \<not> freelyDisposable g"
  shows "managed \<noteq> personal \<and> mayGive personal"
  using assms by metis

lemma priority_in_alms_is_not_exhausted_by_kinship:
  fixes closer helpedFirst :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and relative stranger :: "'p"
  assumes "closer relative stranger"
    "helpedFirst stranger relative"
    "\<forall> x y. helpedFirst x y \<longrightarrow> \<not> helpedFirst y x"
  shows "\<not> (\<forall> x y. closer x y \<longrightarrow> helpedFirst x y)"
  using assms by (rule extreme_need_can_override_the_usual_priority_of_kinship)

record alms_distribution =
  first_portion :: nat
  second_portion :: nat

definition alms_total :: "alms_distribution \<Rightarrow> nat" where
  "alms_total d = first_portion d + second_portion d"

definition meets_both :: "nat \<Rightarrow> nat \<Rightarrow> alms_distribution \<Rightarrow> bool" where
  "meets_both a b d \<longleftrightarrow> a \<le> first_portion d \<and> b \<le> second_portion d"

lemma sharing_after_sufficiency_can_relieve_a_second_need:
  fixes needA needB :: nat
  assumes "0 < needB"
  defines "concentrated \<equiv> \<lparr>first_portion = needA + needB, second_portion = 0\<rparr>"
    and "shared \<equiv> \<lparr>first_portion = needA, second_portion = needB\<rparr>"
  shows "alms_total shared = alms_total concentrated \<and>
    meets_both needA needB shared \<and> \<not> meets_both needA needB concentrated"
  using assms unfolding alms_total_def meets_both_def by simp

end
