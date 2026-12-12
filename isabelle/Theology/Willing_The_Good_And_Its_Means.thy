theory Willing_The_Good_And_Its_Means
  imports Order_Of_Moral_Inquiry
begin

lemma a_single_power_can_reach_opposites_by_pursuit_and_aversion:
  shows "\<exists>pursues avoids :: bool \<Rightarrow> bool. (\<forall>x. pursues x \<or> avoids x) \<and> pursues True \<and> avoids False \<and> \<not> pursues False \<and> \<not> (\<forall>x. pursues x)"
proof -
  have witness: "(\<forall>x::bool. x = True \<or> x = False) \<and> True = True \<and> False = False \<and> False \<noteq> True \<and> \<not> (\<forall>x::bool. x = True)" by auto
  show ?thesis by (rule exI[where x="\<lambda>x::bool. x = True"], rule exI[where x="\<lambda>x::bool. x = False"], rule witness)
qed

lemma contrary_actions_can_both_be_eligible_while_evil_as_such_is_excluded:
  fixes speech silence evilAsEvil :: "'object"
    and opposes :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
    and appearsGood eligible :: "'object \<Rightarrow> bool"
  assumes opposition: "opposes speech silence"
    and one: "appearsGood speech"
    and other: "appearsGood silence"
    and underEvil: "\<not> appearsGood evilAsEvil"
    and scope: "(\<forall> x. eligible x \<longleftrightarrow> appearsGood x)"
  shows "opposes speech silence \<and> eligible speech \<and> eligible silence \<and> \<not> eligible evilAsEvil \<and> speech \<noteq> evilAsEvil"
using assms by blast

lemma a_mistaken_volition_separates_real_form_from_apprehended_suitability:
  fixes person :: "'subject"
    and choice :: "'object"
    and wills suitable appears :: "'subject \<Rightarrow> 'object \<Rightarrow> bool"
    and realGood naturallySought :: "'object \<Rightarrow> bool"
  assumes inclination: "(\<forall> x y. wills x y \<longrightarrow> suitable x y)"
    and presentation: "(\<forall> x y. suitable x y \<longrightarrow> appears x y)"
    and chosen: "wills person choice"
    and mistake: "\<not> realGood choice"
    and naturalForm: "(\<forall> x. naturallySought x \<longrightarrow> realGood x)"
  shows "appears person choice \<and> \<not> naturallySought choice \<and> \<not> ((\<forall> x y. wills x y \<longrightarrow> realGood y))"
proof -
  have facts: "appears person choice \<and> \<not> realGood choice"
    by (rule apparent_good_as_object[where p=person and g=choice and wills=wills and appearsSuitable=suitable and appearsGood=appears and reallyGood=realGood, OF inclination presentation chosen mistake])
  show ?thesis using facts naturalForm chosen by blast
qed

lemma an_omission_and_a_future_good_can_be_objects_of_present_willing:
  fixes omit future :: "'content"
    and occursNow occursLater inReason apprehendedGood willed :: "'content \<Rightarrow> bool"
  assumes notNow: "\<not> occursNow future"
    and later: "occursLater future"
    and omitted: "\<not> occursLater omit"
    and negative: "willed omit"
    and anticipation: "willed future"
    and presentation: "(\<forall> x. willed x \<longrightarrow> apprehendedGood x)"
    and intentional: "(\<forall> x. apprehendedGood x \<longrightarrow> inReason x)"
  shows "omit \<noteq> future \<and> inReason omit \<and> inReason future \<and> \<not> ((\<forall> x. willed x \<longrightarrow> occursNow x))"
using assms by blast

lemma the_power_can_include_a_means_which_the_simple_act_does_not_take_for_itself:
  fixes last means :: "'good"
    and intrinsic useful good inRange soughtForItself :: "'good \<Rightarrow> bool"
  assumes endGood: "intrinsic last"
    and usable: "useful means"
    and derivativeOnly: "\<not> intrinsic means"
    and own: "(\<forall> x. intrinsic x \<longrightarrow> good x)"
    and derived: "(\<forall> x. useful x \<longrightarrow> good x)"
    and faculty: "(\<forall> x. good x \<longrightarrow> inRange x)"
    and simple: "(\<forall> x. soughtForItself x \<longrightarrow> intrinsic x)"
  shows "inRange last \<and> inRange means \<and> means \<noteq> last \<and> \<not> soughtForItself means \<and> \<not> ((\<forall> x. inRange x \<longrightarrow> soughtForItself x))"
proof -
  have prior: "inRange last \<and> inRange means \<and> means \<noteq> last"
    by (rule the_scope_of_will_extends_to_means_with_only_derivative_goodness[where ultimate=last and means=means and intrinsic=intrinsic and useful=useful and good=good and within_will=inRange, OF endGood usable derivativeOnly own derived faculty])
  with simple derivativeOnly show ?thesis by blast
qed

lemma different_categories_force_a_division_of_powers_only_with_an_independence_premise:
  fixes worthy useful :: "'object"
    and kind :: "'object \<Rightarrow> 'kind"
    and through coordinate commonPower :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes categories: "kind worthy \<noteq> kind useful"
    and order: "through useful worthy"
    and dependent: "(\<forall> x y. through x y \<longrightarrow> \<not> coordinate y x)"
    and rangeRule: "(\<forall> x y. through x y \<longrightarrow> commonPower y x)"
  shows "\<not> coordinate worthy useful \<and> commonPower worthy useful \<and> \<not> ((\<forall> x y. kind x \<noteq> kind y \<longrightarrow> \<not> commonPower x y))"
using assms by blast

lemma command_and_execution_distinguish_the_pilot_and_builder_while_both_consider_the_voyage:
  fixes pilot builder :: "'art"
    and voyage construction :: "'work"
    and executes commands ordersTo considers :: "'art \<Rightarrow> 'work \<Rightarrow> bool"
  assumes steers: "executes pilot voyage"
    and commissions: "commands pilot construction"
    and builds: "executes builder construction"
    and purpose: "ordersTo builder voyage"
    and division: "\<not> executes builder voyage"
    and practical: "(\<forall> a x. executes a x \<or> commands a x \<or> ordersTo a x \<longrightarrow> considers a x)"
  shows "pilot \<noteq> builder \<and> considers pilot voyage \<and> considers pilot construction \<and> considers builder voyage \<and> considers builder construction"
using assms by blast

lemma one_power_can_cover_the_intermediate_and_terminus_without_every_journey_reaching_its_end:
  fixes complete halted :: "'journey"
    and middle terminus :: "'object"
    and reaches :: "'journey \<Rightarrow> 'object \<Rightarrow> bool"
    and withinPower :: "'object \<Rightarrow> bool"
  assumes traverses: "reaches complete middle"
    and arrives: "reaches complete terminus"
    and stops: "reaches halted middle"
    and short: "\<not> reaches halted terminus"
    and scope: "(\<forall> j x. reaches j x \<longrightarrow> withinPower x)"
  shows "withinPower middle \<and> withinPower terminus \<and> complete \<noteq> halted \<and> \<not> ((\<forall> j. reaches j middle \<longrightarrow> reaches j terminus))"
using assms by blast

lemma a_later_choice_and_its_end_can_belong_to_one_act_while_the_prior_desire_stands_alone:
  fixes first later :: "'act"
    and health physician :: "'good"
    and seeks asReason :: "'act \<Rightarrow> 'good \<Rightarrow> bool"
    and time :: "'act \<Rightarrow> nat"
  assumes initial: "seeks first health"
    and undecided: "\<not> seeks first physician"
    and decision: "seeks later physician"
    and medical: "(\<forall> a. seeks a physician \<longrightarrow> asReason a health)"
    and motive: "(\<forall> a g. asReason a g \<longrightarrow> seeks a g)"
    and sequence: "time first < time later"
  shows "first \<noteq> later \<and> time first < time later \<and> (seeks later physician \<and> asReason later health \<and> seeks later health) \<and> \<not> ((\<forall> a. seeks a health \<longrightarrow> seeks a physician))"
proof -
  have prior: "seeks first health \<and> seeks later health \<and> seeks later physician \<and> first \<noteq> later"
    by (rule willing_end_and_willing_means[where seeks=seeks and asReason=asReason and absolute=first and later=later and health=health and hireDoctor=physician, OF initial undecided decision medical motive])
  from prior sequence medical undecided show ?thesis by blast
qed

lemma seeing_a_color_with_light_and_seeing_light_alone_determine_only_one_implication:
  fixes lit bare :: "'act"
    and seesColor seesLight :: "'act \<Rightarrow> bool"
  assumes color: "seesColor lit"
    and condition: "(\<forall> a. seesColor a \<longrightarrow> seesLight a)"
    and light: "seesLight bare"
    and alone: "\<not> seesColor bare"
  shows "(seesColor lit \<and> seesLight lit) \<and> lit \<noteq> bare \<and> \<not> ((\<forall> a. seesLight a \<longrightarrow> seesColor a))"
using assms by blast

lemma the_order_of_intention_and_the_order_of_execution_can_stop_at_different_points:
  fixes undecided attempted :: "'case"
    and wantsEnd selectsMeans doesMeans obtainsEnd :: "'case \<Rightarrow> bool"
  assumes endOnly: "wantsEnd undecided"
    and noChoice: "\<not> selectsMeans undecided"
    and performance: "doesMeans attempted"
    and unfulfilled: "\<not> obtainsEnd attempted"
    and choice: "(\<forall> c. doesMeans c \<longrightarrow> selectsMeans c)"
    and motive: "(\<forall> c. selectsMeans c \<longrightarrow> wantsEnd c)"
  shows "undecided \<noteq> attempted \<and> wantsEnd attempted \<and> \<not> ((\<forall> c. wantsEnd c \<longrightarrow> selectsMeans c)) \<and> \<not> ((\<forall> c. doesMeans c \<longrightarrow> obtainsEnd c))"
using assms by blast

lemma an_assent_to_a_conclusion_can_include_its_principle_although_the_principle_can_be_grasped_alone:
  fixes simple demonstrative :: "'act"
    and principle conclusion :: "'object"
    and grasps :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
    and because :: "'act \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes known: "grasps simple principle"
    and openConclusion: "\<not> grasps simple conclusion"
    and derivation: "because demonstrative conclusion principle"
    and assentRule: "(\<forall> a x y. because a x y \<longrightarrow> grasps a x \<and> grasps a y)"
  shows "principle \<noteq> conclusion \<and> simple \<noteq> demonstrative \<and> grasps demonstrative principle \<and> grasps demonstrative conclusion \<and> \<not> ((\<forall> a. grasps a principle \<longrightarrow> grasps a conclusion))"
using assms by blast

datatype 'a volition = ForItself 'a | ByMeans 'a 'a

fun goal_of :: "'a volition \<Rightarrow> 'a" where
  "goal_of (ForItself g) = g"
| "goal_of (ByMeans g m) = g"

fun selects_for :: "'a volition \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "selects_for (ForItself g) m e = False"
| "selects_for (ByMeans g m) x e = (m = x \<and> g = e)"

lemma a_means_willed_for_an_end_fixes_the_motive_without_exhausting_the_acts_that_seek_that_end:
  fixes g m :: "'a"
  shows "(\<forall>a. selects_for a m g \<longleftrightarrow> a = ByMeans g m) \<and>
    (\<forall>a. selects_for a m g \<longrightarrow> goal_of a = g) \<and>
    (\<exists>a. goal_of a = g \<and> \<not> (\<exists>x. selects_for a x g))"
proof -
  have eq: "selects_for a m g \<longleftrightarrow> a = ByMeans g m" for a by (cases a) auto
  have single: "goal_of (ForItself g) = g \<and> \<not> (\<exists>x. selects_for (ForItself g) x g)" by simp
  have reason: "selects_for a m g \<Longrightarrow> goal_of a = g" for a
    using eq[of a] by simp
  from eq reason single show ?thesis by blast
qed

end
