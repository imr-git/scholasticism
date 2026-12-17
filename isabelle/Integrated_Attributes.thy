theory Integrated_Attributes
  imports Integrated_World Foundations04 Foundations08 Foundations10
begin

record 'a world_attributes =
  attr_divided :: "'a \<Rightarrow> bool"
  attr_divisible :: "'a \<Rightarrow> bool"
  attr_representable :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  attr_fitting :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  attr_suited :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

definition one_in_act where "one_in_act W A x \<longleftrightarrow> exists_here W x \<and> \<not> attr_divided A x"
definition true_in_act where "true_in_act W A x \<longleftrightarrow> exists_here W x \<and> (\<exists>i. attr_representable A x i)"
definition good_in_act where "good_in_act A x \<longleftrightarrow> (\<exists>p. attr_fitting A x p)"

abbreviation actually_undivided where "actually_undivided W A \<equiv> one_in_act W A"
abbreviation actually_exists_and_is_representable where
  "actually_exists_and_is_representable W A \<equiv> true_in_act W A"
abbreviation has_fitting_feature where "has_fitting_feature A \<equiv> good_in_act A"

locale attribute_laws =
  fixes W :: "'a suarez_world" and A :: "'a world_attributes"
  assumes undivided: "\<And>x. exists_here W x \<Longrightarrow> \<not> attr_divided A x"
      and continuum: "\<exists>x. exists_here W x \<and> attr_divisible A x"
      and knowable: "\<And>x. exists_here W x \<Longrightarrow> \<exists>i. attr_representable A x i"
      and perfection: "\<And>x. exists_here W x \<Longrightarrow> \<exists>p. attr_fitting A x p"
      and bearer: "\<And>x p. attr_fitting A x p \<Longrightarrow> exists_here W x"
      and suitability: "\<And>x. exists_here W x \<Longrightarrow> \<exists>y. attr_suited A x y"
begin

text \<open>IV.4, VIII.7 and X.3. Each of the three predicates applies to exactly the actual things. They
  express different conditions, and each equivalence has its own proof.\<close>
theorem actual_attributes:
  "(actually_undivided W A x \<longleftrightarrow> exists_here W x) \<and> (actually_exists_and_is_representable W A x \<longleftrightarrow> exists_here W x) \<and>
   (has_fitting_feature A x \<longleftrightarrow> exists_here W x)"
proof -
  obtain c where c: "exists_here W c \<and> attr_divisible A c" using continuum by blast
  have unity: "\<forall>x. exists_here W x \<longleftrightarrow> actually_undivided W A x"
    using convertibility_of_unity[where being="exists_here W" and divided="attr_divided A"
      and one="actually_undivided W A" and continuum=c and manyInPotency="attr_divisible A"] c undivided
    unfolding one_in_act_def by blast
  have truth: "\<forall>x. actually_exists_and_is_representable W A x \<longleftrightarrow> exists_here W x"
    using transcendental_truth_of_things[where realBeing="exists_here W" and trueThing="actually_exists_and_is_representable W A"
      and representableAsItIs="attr_representable A"] knowable unfolding true_in_act_def by blast
  have good: "\<forall>x. has_fitting_feature A x \<longleftrightarrow> exists_here W x"
    using convertible_goodness[where being="exists_here W" and good="has_fitting_feature A"
      and hasFittingPerfection="attr_fitting A" and suitedTo="attr_suited A"]
      perfection bearer suitability unfolding good_in_act_def by blast
  from unity truth good show ?thesis by blast
qed
end

text \<open>The four clauses below are necessary and sufficient for equality of the three
  extensions with actuality under the shared definitions.\<close>
theorem actual_attributes_iff:
  "(\<forall>x. (one_in_act W A x \<longleftrightarrow> exists_here W x) \<and>
          (true_in_act W A x \<longleftrightarrow> exists_here W x) \<and>
          (good_in_act A x \<longleftrightarrow> exists_here W x)) \<longleftrightarrow>
   ((\<forall>x. exists_here W x \<longrightarrow> \<not> attr_divided A x) \<and>
    (\<forall>x. exists_here W x \<longrightarrow> (\<exists>i. attr_representable A x i)) \<and>
    (\<forall>x. exists_here W x \<longrightarrow> (\<exists>p. attr_fitting A x p)) \<and>
    (\<forall>x p. attr_fitting A x p \<longrightarrow> exists_here W x))"
  unfolding one_in_act_def true_in_act_def good_in_act_def by blast

text \<open>Keep the world, divisibility and suitability fixed while realizing any truth
  assignment to these clauses. The two witnesses prevent vacuous universal implications.\<close>
theorem attribute_clauses_independent:
  fixes W :: "'a suarez_world" and base :: "'a world_attributes"
  assumes actual: "exists_here W here" and missing: "\<not> exists_here W absent"
  shows "\<exists>A::'a world_attributes. attr_divisible A = attr_divisible base \<and> attr_suited A = attr_suited base \<and>
    ((\<forall>x. exists_here W x \<longrightarrow> \<not> attr_divided A x) \<longleftrightarrow> unity) \<and>
    ((\<forall>x. exists_here W x \<longrightarrow> (\<exists>i. attr_representable A x i)) \<longleftrightarrow> knowledge) \<and>
    ((\<forall>x. exists_here W x \<longrightarrow> (\<exists>p. attr_fitting A x p)) \<longleftrightarrow> perfection) \<and>
    ((\<forall>x p. attr_fitting A x p \<longrightarrow> exists_here W x) \<longleftrightarrow> bearers)"
proof -
  let ?A = "base\<lparr>attr_divided := (\<lambda>_. \<not> unity),
    attr_representable := (\<lambda>_ _. knowledge),
    attr_fitting := (\<lambda>x _. (exists_here W x \<and> perfection) \<or> (\<not> exists_here W x \<and> \<not> bearers))\<rparr>"
  show ?thesis
    apply (rule exI[where x="?A"])
    using actual missing by auto
qed

text \<open>X.3 §26. A merely possible thing can have a feature fitting for its kind if it is realized in an
  admitted circumstance. The realization premise is explicit. The circumstances can represent
  alternatives without any temporal ordering.\<close>
theorem possible_goodness:
  fixes W :: "'s \<Rightarrow> 'a suarez_world" and A :: "'s \<Rightarrow> 'a world_attributes"
  assumes laws: "\<And>t. attribute_laws (W t) (A t)"
      and realizable: "can_exist (W here) x \<longleftrightarrow> (\<exists>t. exists_here (W t) x)"
  shows "merely_possible (W here) x \<longleftrightarrow> (\<exists>t. has_fitting_feature (A t) x) \<and> \<not> has_fitting_feature (A here) x"
  using attribute_laws.actual_attributes[OF laws, where x=x] realizable
  unfolding world_potential_def by blast

definition with_second_tree :: "world_topic suarez_world" where
  "with_second_tree = sample_world\<lparr>
    w_actual := (\<lambda>x. exists_here sample_world x \<or> x = Possible_Tree),
    w_efficient := (\<lambda>x y. produces sample_world x y \<or> (x = First \<and> y = Possible_Tree)),
    w_depends := (\<lambda>y x. depends_on sample_world y x \<or> (x = First \<and> y = Possible_Tree))\<rparr>"

fun circumstance where
  "circumstance False = sample_world" | "circumstance True = with_second_tree"

definition illustration :: "world_topic suarez_world \<Rightarrow> world_topic world_attributes" where
  "illustration W = \<lparr>attr_divided = w_aggregate W, attr_divisible = (\<lambda>x. x = Size),
    attr_representable = (\<lambda>x i. can_exist W x \<and> i = First),
    attr_fitting = (\<lambda>x p. exists_here W x \<and> (p = x \<or> is_borne_by W p x)),
    attr_suited = (\<lambda>x y. exists_here W x \<and> (x = y \<or> depends_on W y x \<or> is_borne_by W x y))\<rparr>"

lemma circumstance_attribute_laws: "attribute_laws (circumstance t) (illustration (circumstance t))"
  by (cases t; unfold_locales; auto simp: illustration_def with_second_tree_def sample_world_def)

lemma sample_realizable: "can_exist sample_world x \<longleftrightarrow> (\<exists>t. exists_here (circumstance t) x)"
  by (cases x; simp add: ex_bool_eq with_second_tree_def sample_world_def)

theorem sample_possible_goodness:
  "merely_possible sample_world x \<longleftrightarrow>
   (\<exists>t. has_fitting_feature (illustration (circumstance t)) x) \<and> \<not> has_fitting_feature (illustration sample_world) x"
  using possible_goodness[where W=circumstance and A="\<lambda>t. illustration (circumstance t)"
    and here=False and x=x, OF circumstance_attribute_laws] sample_realizable by simp

end
