theory The_Due_Circumstance_And_The_Intended_End
  imports Moral_Goodness Moral_Objects
begin

lemma an_accident_can_belong_to_the_deed_without_entering_its_essential_description:
  fixes early late :: "'act"
    and kind :: "'act \<Rightarrow> 'kind"
    and atDueTime :: "'act \<Rightarrow> bool"
  assumes oneKind: "kind early = kind late"
    and timely: "atDueTime early"
    and untimely: "\<not> atDueTime late"
  shows "early \<noteq> late \<and> \<not> ((\<forall> a b. kind a = kind b \<longrightarrow> (atDueTime a \<longleftrightarrow> atDueTime b)))"
using assms by metis

lemma a_due_condition_can_belong_to_moral_inquiry_among_the_accidents_of_an_act:
  fixes time :: "'condition"
    and accidentalToSpecies dueForAct studied :: "'condition \<Rightarrow> bool"
  assumes accident: "accidentalToSpecies time"
    and due: "dueForAct time"
    and science: "(\<forall> f. dueForAct f \<longrightarrow> studied f)"
  shows "studied time \<and> \<not> ((\<forall> f. accidentalToSpecies f \<longrightarrow> \<not> studied f))"
using assms by metis

lemma an_untimely_act_can_lack_integral_goodness_while_keeping_its_fitting_species:
  fixes a :: "'act"
    and time :: "'circ"
    and fitting whole virtuous :: "'act \<Rightarrow> bool"
    and required observed :: "'act \<Rightarrow> 'circ \<Rightarrow> bool"
  assumes objectFit: "fitting a"
    and due: "required a time"
    and missing: "\<not> observed a time"
    and fullness: "(\<forall> x c. whole x \<longrightarrow> required x c \<longrightarrow> observed x c)"
    and virtue: "(\<forall> x. virtuous x \<longrightarrow> whole x)"
  shows "fitting a \<and> \<not> whole a \<and> \<not> virtuous a"
proof -
  have prior: "fitting a \<and> \<not> whole a" by (rule circumstance_can_spoil_an_objectively_fitting_act[where a=a and fittingObject=fitting and entirelyGood=whole and required=required and observed=observed and missing=time, OF objectFit due missing fullness])
  show ?thesis using prior virtue by blast
qed

lemma vainglory_can_supply_the_appearance_that_makes_a_bad_end_eligible:
  fixes giver :: "'person"
    and glory :: "'goal"
    and wills appearsSuitable appearsGood :: "'person \<Rightarrow> 'goal \<Rightarrow> bool"
    and realGood :: "'goal \<Rightarrow> bool"
  assumes appetite: "(\<forall> x y. wills x y \<longrightarrow> appearsSuitable x y)"
    and apprehension: "(\<forall> x y. appearsSuitable x y \<longrightarrow> appearsGood x y)"
    and pursuit: "wills giver glory"
    and vain: "\<not> realGood glory"
  shows "appearsGood giver glory \<and> \<not> ((\<forall> x y. wills x y \<longrightarrow> realGood y))"
proof -
  have prior: "appearsGood giver glory \<and> \<not> realGood glory" by (rule apparent_good_as_object[where p=giver and g=glory and wills=wills and appearsSuitable=appearsSuitable and appearsGood=appearsGood and reallyGood=realGood, OF appetite apprehension pursuit vain])
  show ?thesis using prior pursuit by blast
qed

lemma a_deed_can_bear_its_own_relation_to_an_end_outside_it:
  fixes first second :: "'act"
    and kind :: "'act \<Rightarrow> 'kind"
    and aim :: "'act \<Rightarrow> 'goal"
    and fits :: "'goal \<Rightarrow> bool"
  assumes kindEq: "kind first = kind second"
    and right: "fits (aim first)"
    and wrong: "\<not> fits (aim second)"
  shows "aim first \<noteq> aim second \<and> \<not> ((\<forall> a b. kind a = kind b \<longrightarrow> (fits (aim a) \<longleftrightarrow> fits (aim b))))"
using assms by metis

lemma a_good_purpose_does_not_repair_theft_and_fitting_alms_can_be_spoiled_by_vainglory:
  fixes alms theft :: "'act"
    and vainglory aid :: "'goal"
    and suitableObject dueConditions integral goodAsBeing :: "'act \<Rightarrow> bool"
    and purpose :: "'act \<Rightarrow> 'goal"
    and suitable :: "'goal \<Rightarrow> bool"
  assumes gift: "suitableObject alms"
    and circumstances: "dueConditions alms"
    and pride: "purpose alms = vainglory"
    and defect: "\<not> suitable vainglory"
    and relief: "purpose theft = aid"
    and charitable: "suitable aid"
    and takesAnothers: "\<not> suitableObject theft"
    and dependence: "(\<forall> x. integral x \<longrightarrow> suitable (purpose x))"
    and objectRule: "(\<forall> x. integral x \<longrightarrow> suitableObject x)"
    and actuality: "goodAsBeing alms \<and> goodAsBeing theft"
  shows "(goodAsBeing alms \<and> suitableObject alms \<and> dueConditions alms \<and> \<not> integral alms) \<and> (goodAsBeing theft \<and> suitable (purpose theft) \<and> \<not> integral theft)"
proof -
  have prior: "suitableObject alms \<and> dueConditions alms \<and> \<not> integral alms"
    by (rule end_is_a_distinct_source_of_goodness[where a=alms and purpose=vainglory and suitableObject=suitableObject and dueCircumstances=dueConditions and whole=integral and suitableEnd=suitable and endOf=purpose, OF gift circumstances dependence pride defect])
  show ?thesis using prior actuality relief charitable objectRule takesAnothers by metis
qed

lemma boethiuss_example_tracks_the_proper_end_of_justice:
  fixes justice means :: "'practice"
    and happiness relief :: "'goal"
    and properGoal :: "'practice \<Rightarrow> 'goal"
    and ulterior :: "'practice \<Rightarrow> 'goal \<Rightarrow> bool"
    and goodGoal :: "'goal \<Rightarrow> bool"
    and goodPractice :: "'practice \<Rightarrow> bool"
  assumes endOfJustice: "properGoal justice = happiness"
    and blessed: "goodGoal happiness"
    and maxim: "(\<forall> x. goodGoal (properGoal x) \<longrightarrow> goodPractice x)"
    and further: "ulterior means relief"
    and goodRelief: "goodGoal relief"
    and badMeans: "\<not> goodPractice means"
  shows "goodPractice justice \<and> \<not> ((\<forall> x e. ulterior x e \<longrightarrow> goodGoal e \<longrightarrow> goodPractice x))"
using assms by metis

lemma the_divine_goodness_limits_the_claim_about_derivation_from_an_external_end:
  fixes divine :: "'subject"
    and good :: "'subject \<Rightarrow> bool"
    and dependsForGood :: "'subject \<Rightarrow> 'goal \<Rightarrow> bool"
  assumes divineGood: "good divine"
    and fromNoOther: "(\<forall> e. \<not> dependsForGood divine e)"
  shows "\<not> ((\<forall> x. good x \<longrightarrow> ((\<exists> e. dependsForGood x e))))"
using assms by metis

end
