theory The_Measure_Of_Health_And_The_Stability_Of_Knowledge
  imports Moral_Habit Forms_And_Ends
begin

lemma acquired_shape_and_natural_health_cross_the_proposed_division:
  assumes shaped: "\<not> natural shape \<and> \<not> first shape" and sound: "natural health \<and> first health"
  shows "\<not> (\<forall>q. \<not> natural q \<longrightarrow> first q) \<and> \<not> (\<forall>q. first q \<longrightarrow> \<not> natural q)"
  using assms by blast

lemma ranking_natural_qualities_ahead_of_all_acquired_ones_conflicts_with_putting_an_acquired_kind_first:
  fixes rank :: "'q \<Rightarrow> nat"
  assumes "rank natural < rank acquired"
  shows "\<not> (\<forall>q. rank acquired \<le> rank q)"
  using assms by (meson not_le)

datatype qualitative_respect = RespectNature | CapacityForChange | AffectiveQuality | RespectQuantity
fun considers_change :: "qualitative_respect \<Rightarrow> bool" where
  "considers_change RespectNature = True" | "considers_change CapacityForChange = True"
| "considers_change AffectiveQuality = True" | "considers_change RespectQuantity = False"
fun measures_fitness :: "qualitative_respect \<Rightarrow> bool" where
  "measures_fitness RespectNature = True" | "measures_fitness CapacityForChange = False"
| "measures_fitness AffectiveQuality = False" | "measures_fitness RespectQuantity = False"

lemma ease_of_change_cannot_do_the_work_of_evaluation_by_the_subjects_nature:
  shows "(\<forall>r. measures_fitness r \<longrightarrow> considers_change r) \<and>
    \<not> (\<forall>r. considers_change r \<longrightarrow> measures_fitness r) \<and>
    (\<forall>r. measures_fitness r \<longleftrightarrow> r = RespectNature)"
proof -
  have char: "\<And>r. measures_fitness r \<longleftrightarrow> r = RespectNature"
    by (rename_tac r, case_tac r, simp_all)
  have witness: "considers_change AffectiveQuality \<and> \<not> measures_fitness AffectiveQuality" by simp
  show ?thesis using char witness considers_change.simps(1) by metis
qed

lemma one_bodily_proportion_can_be_suitable_for_one_kind_of_animal_and_unsuitable_for_another:
  fixes due :: "'k \<Rightarrow> nat"
  assumes adequate: "mixture = due lion" and deficient: "mixture < due human"
  shows "lion \<noteq> human \<and> \<not> (\<forall>k. mixture = due k)"
  using the_same_measure_can_be_due_to_one_subject_and_deficient_in_another[where required=due and a=lion and b=human and measure=mixture, OF adequate deficient] by blast

lemma the_presence_of_heat_in_two_subjects_does_not_settle_whether_both_are_well_disposed:
  assumes both: "warm a \<and> warm b" and ha: "habit a" and right: "fits a" and wrong: "\<not> fits b"
    and orientation: "\<forall>s. habit s \<longrightarrow> ordered s" and norm: "\<forall>s. ordered s \<longrightarrow> fits s \<longrightarrow> well s"
    and needed: "\<forall>s. well s \<longrightarrow> fits s"
  shows "warm a \<and> warm b \<and> well a \<and> \<not> well b \<and> \<not> (\<forall>s. warm s \<longrightarrow> well s)"
  using habit_assessed_against_nature[OF orientation norm ha right] both wrong needed by blast

datatype root_of_possession = RootBodilyCondition | RootScience
record qualitative_possession =
  quality_root :: root_of_possession
  firmly_held :: bool

definition rooted_stability :: "qualitative_possession \<Rightarrow> bool" where
  "rooted_stability s \<longleftrightarrow> quality_root s = RootScience"

lemma maturing_a_possession_and_changing_the_usual_name_do_not_change_its_characteristic_cause:
  defines "beginner \<equiv> \<lparr> quality_root = RootScience, firmly_held = False \<rparr>"
    and "expert \<equiv> \<lparr> quality_root = RootScience, firmly_held = True \<rparr>"
    and "chronic \<equiv> \<lparr> quality_root = RootBodilyCondition, firmly_held = True \<rparr>"
  shows "quality_root beginner = quality_root expert \<and> firmly_held beginner \<noteq> firmly_held expert \<and>
    rooted_stability beginner \<and> \<not> firmly_held beginner \<and> \<not> rooted_stability chronic \<and> firmly_held chronic"
  by (simp add: beginner_def expert_def chronic_def rooted_stability_def)

lemma a_sign_can_identify_a_distinction_of_causes_without_being_the_cause_itself:
  assumes sign: "\<forall>q. marked q \<longleftrightarrow> usually_resists q" and explains: "\<forall>q. usually_resists q \<longleftrightarrow> stable_cause q"
    and occasion: "resists_today c \<and> \<not> stable_cause c"
  shows "(\<forall>q. marked q \<longleftrightarrow> stable_cause q) \<and> \<not> (\<forall>q. resists_today q \<longrightarrow> marked q)"
  using assms by blast

lemma reporting_another_solution_does_not_require_adopting_it_as_the_answer:
  shows "let reported = (\<lambda>p::bool. True); adopted = (\<lambda>p::bool. p = True)
    in reported True \<and> reported False \<and> adopted True \<and> \<not> adopted False \<and>
       \<not> (\<forall>p. reported p \<longrightarrow> adopted p)"
  by (simp add: Let_def; rule exI[where x=False]; simp)

end
