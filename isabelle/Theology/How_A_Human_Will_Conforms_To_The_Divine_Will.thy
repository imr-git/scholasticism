theory How_A_Human_Will_Conforms_To_The_Divine_Will
  imports Lombard_Providence Lombard_Two_Wills_And_Merit_Arguments Moral_Good_Will
begin

lemma the_supreme_good_measures_right_willing_through_its_final_end:
  fixes person :: "'agent"
    and supreme :: "'good"
    and right imitates :: "'agent \<Rightarrow> bool"
    and ordered measured :: "'agent \<Rightarrow> 'good \<Rightarrow> bool"
    and properObject :: "'good \<Rightarrow> bool"
  assumes rectitude: "right person"
    and lastEnd: "(\<forall> a. right a \<longrightarrow> ordered a supreme)"
    and divineObject: "properObject supreme"
    and primacy: "(\<forall> a e. ordered a e \<longrightarrow> properObject e \<longrightarrow> measured a e)"
    and likeness: "(\<forall> a. measured a supreme \<longrightarrow> imitates a)"
  shows "ordered person supreme \<and> measured person supreme \<and> imitates person"
proof -
  have m: "\<forall>a. ordered a supreme \<longrightarrow> measured a supreme" using divineObject primacy by blast
  have im: "imitates person" by (rule divine_will_measures_good_will[where right=right and conforms=imitates and ordered=ordered and measures=measured and supreme=supreme and p=person, OF lastEnd m likeness rectitude])
  show ?thesis using im m lastEnd rectitude by blast
qed

lemma sharing_truth_with_the_exemplar_allows_an_unequal_range_of_knowledge:
 "\<exists>human divine actual :: bool \<Rightarrow> bool. (\<forall>x. human x \<longrightarrow> actual x) \<and> (\<forall>x. divine x \<longleftrightarrow> actual x) \<and>
   (\<exists>x. human x \<and> divine x) \<and> (\<exists>x. divine x \<and> \<not> human x)"
 by (rule exI[of _ "\<lambda>b. b"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"]) auto

lemma the_two_petitions_of_gethsemane_instruct_a_person_whose_natural_wish_is_unfulfilled:
  fixes cup :: "'prayer"
    and recoils accepts rebels granted teaches fulfills :: "'prayer \<Rightarrow> bool"
  assumes naturalWish: "recoils cup"
    and consent: "accepts cup"
    and opposition: "(\<forall> r. rebels r \<longrightarrow> \<not> accepts r)"
    and notGranted: "\<not> granted cup"
    and instruction: "teaches cup"
    and purpose: "(\<forall> r. teaches r \<longrightarrow> fulfills r)"
  shows "(recoils cup \<and> \<not> rebels cup) \<and> fulfills cup \<and> \<not> granted cup"
proof -
  have p: "(recoils cup \<and> \<not> rebels cup) \<and> \<not> (\<forall>r. recoils r \<longrightarrow> rebels r)" by (rule the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will[where passion=cup and recoils=recoils and accepts=accepts and rebels=rebels, OF naturalWish consent opposition])
  have q: "fulfills cup \<and> \<not> (\<forall>r. fulfills r \<longrightarrow> granted r)" by (rule a_request_that_is_not_granted_can_fulfill_the_intended_work_of_instruction[where cup=cup and granted=granted and teaches=teaches and fulfillsPurpose=fulfills, OF notGranted instruction purpose])
  show ?thesis using p q notGranted by blast
qed

lemma two_sons_show_that_agreeing_upon_the_event_is_neither_necessary_nor_sufficient_for_rectitude:
  fixes dutiful impious :: "'agent"
    and outcome :: "'agent \<Rightarrow> 'event"
    and ordained :: "'event"
    and upright :: "'agent \<Rightarrow> bool"
  assumes piety: "upright dutiful"
    and life: "outcome dutiful \<noteq> ordained"
    and greed: "\<not> upright impious"
    and death: "outcome impious = ordained"
  shows "(\<not> ((\<forall> a. outcome a = ordained \<longrightarrow> upright a)) \<and> \<not> ((\<forall> a. upright a \<longrightarrow> outcome a = ordained))) \<and> dutiful \<noteq> impious"
proof -
  have h: "(\<not> (\<forall>a. outcome a = ordained \<longrightarrow> upright a)) \<and> \<not> (\<forall>a. upright a \<longrightarrow> outcome a = ordained)" by (rule agreement_on_outcome_does_not_measure_good_will[where dutiful=dutiful and impious=impious and outcome=outcome and ordained=ordained and good=upright, OF piety life greed death])
  show ?thesis using h piety greed by blast
qed

lemma the_judge_and_the_family_member_can_will_opposite_events_in_their_respective_offices:
  fixes judge family :: "'agent"
    and sentence preservation :: "'object"
    and intends suited ordered :: "'agent \<Rightarrow> 'object \<Rightarrow> bool"
    and upright :: "'agent \<Rightarrow> bool"
  assumes civic: "intends judge sentence \<and> suited judge sentence \<and> ordered judge sentence"
    and domestic: "intends family preservation \<and> suited family preservation \<and> ordered family preservation"
    and norm: "(\<forall> a g. intends a g \<longrightarrow> suited a g \<longrightarrow> ordered a g \<longrightarrow> upright a)"
    and opposed: "sentence \<noteq> preservation"
  shows "(upright judge \<and> upright family) \<and> \<not> ((\<forall> a b x y. upright a \<longrightarrow> upright b \<longrightarrow> intends a x \<longrightarrow> intends b y \<longrightarrow> x = y))"
proof -
  have both: "upright judge \<and> upright family \<and> sentence \<noteq> preservation" by (rule opposite_material_objects_and_right_wills[where intends=intends and suitableToOffice=suited and orderedToCommon=ordered and upright=upright and judge=judge and family=family and sentence=sentence and preservation=preservation, OF civic domestic norm opposed])
  show ?thesis using both civic domestic by blast
qed

lemma an_unknown_particular_cannot_be_required_by_a_rule_that_presupposes_apprehension:
  fixes wayfarer blessed :: "'agent"
    and particular :: "'event"
    and knows oughtToMatch seesOrder wills conformsHere :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
  assumes unknown: "\<not> knows wayfarer particular"
    and apprehension: "(\<forall> a e. oughtToMatch a e \<longrightarrow> knows a e)"
    and glory: "(\<forall> e. wills blessed e \<longrightarrow> seesOrder blessed e)"
    and vision: "(\<forall> e. seesOrder blessed e \<longrightarrow> conformsHere blessed e)"
  shows "\<not> oughtToMatch wayfarer particular \<and> ((\<forall> e. wills blessed e \<longrightarrow> conformsHere blessed e))"
using assms by blast

lemma willing_justice_and_the_preservation_of_order_does_not_require_wishing_for_death_as_death:
  fixes person :: "'agent"
    and approvesJustice approvesOrder desiresDeath fulfills :: "'agent \<Rightarrow> bool"
  assumes rightEnd: "approvesJustice person \<and> approvesOrder person"
    and pious: "\<not> desiresDeath person"
    and sufficientOrder: "(\<forall> a. approvesJustice a \<longrightarrow> approvesOrder a \<longrightarrow> fulfills a)"
  shows "fulfills person \<and> \<not> ((\<forall> a. fulfills a \<longrightarrow> desiresDeath a))"
using assms by blast

lemma the_inclination_received_from_god_and_the_common_end_explain_two_kinds_of_conformity:
  fixes wish :: "'act"
    and received forCommon loves fromCharity efficientConformity finalConformity :: "'act \<Rightarrow> bool"
  assumes inclination: "received wish"
    and aim: "forCommon wish"
    and source: "(\<forall> a. received a \<longrightarrow> efficientConformity a)"
    and endOfChoice: "(\<forall> a. forCommon a \<longrightarrow> finalConformity a)"
    and charitable: "fromCharity wish"
    and form: "(\<forall> a. fromCharity a \<longrightarrow> loves a \<and> forCommon a)"
  shows "(efficientConformity wish \<and> finalConformity wish) \<and> (loves wish \<and> finalConformity wish)"
using assms by blast

lemma opposite_attitudes_under_distinct_aspects_do_not_imply_a_shared_aspect_of_conflict:
 "\<exists>approves refuses :: bool \<Rightarrow> bool. (\<exists>a. approves a) \<and> (\<exists>a. refuses a) \<and> \<not> (\<exists>a. approves a \<and> refuses a)"
 by (rule exI[of _ "\<lambda>b. b"], rule exI[of _ "\<lambda>b. \<not> b"]) auto

end
