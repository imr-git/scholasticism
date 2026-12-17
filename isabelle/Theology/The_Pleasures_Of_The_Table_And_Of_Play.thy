theory The_Pleasures_Of_The_Table_And_Of_Play
  imports Moral_Virtue_Species Aquinas_TheGoodAgentTheDefectiveActAndTheIncidentalEffect The_Titles_Under_Which_Something_Is_Owed
begin

datatype listed_virtue = VCourage | VTemperance | VLiberality | VMagnificence | VMagnanimity | VLoveOfHonor | VMeekness | VFriendliness | VTruthfulness | VWit | VJustice
datatype practical_case = CDanger | CFood | CSex | CWealth | CGreatOutlay | CHonor | CGreatHonor | CInjury | CPleasantCompany | CSelfDisclosure | CPlay | CExchange | CGentleSensation
fun virtue_for_case :: "practical_case \<Rightarrow> listed_virtue option" where
  "virtue_for_case CDanger = Some VCourage"
| "virtue_for_case CFood = Some VTemperance"
| "virtue_for_case CSex = Some VTemperance"
| "virtue_for_case CWealth = Some VLiberality"
| "virtue_for_case CGreatOutlay = Some VMagnificence"
| "virtue_for_case CHonor = Some VLoveOfHonor"
| "virtue_for_case CGreatHonor = Some VMagnanimity"
| "virtue_for_case CInjury = Some VMeekness"
| "virtue_for_case CPleasantCompany = Some VFriendliness"
| "virtue_for_case CSelfDisclosure = Some VTruthfulness"
| "virtue_for_case CPlay = Some VWit"
| "virtue_for_case CExchange = Some VJustice"
| "virtue_for_case CGentleSensation = None"
definition virtue_list :: "listed_virtue list" where "virtue_list = [VCourage, VTemperance, VLiberality, VMagnificence, VMagnanimity, VLoveOfHonor, VMeekness, VFriendliness, VTruthfulness, VWit]"

lemma one_passion_can_receive_different_measures_while_different_goods_share_an_exchange_title:
  fixes passion :: "'a \<Rightarrow> 'f" and measure :: "'a \<Rightarrow> 't" and virtue :: "'a \<Rightarrow> 'v"
    and goods :: "'x \<Rightarrow> 'g" and title :: "'x \<Rightarrow> 'd"
  assumes pleasure: "passion food = passion play" and diff: "measure food \<noteq> measure play"
    and specifies: "\<forall>a b. virtue a = virtue b \<longrightarrow> measure a = measure b" and material: "goods house \<noteq> goods horse"
    and first: "title house = equivalent" and second: "title horse = equivalent"
  shows "(passion food = passion play \<and> virtue food \<noteq> virtue play) \<and> (house \<noteq> horse \<and> title house = title horse)"
proof -
  have p: "passion food = passion play \<and> virtue food \<noteq> virtue play"
    by (rule one_kind_of_passion_can_fall_under_several_virtues[where passionKind=passion and rationalRelation=measure and virtueKind=virtue and x=food and y=play, OF pleasure diff specifies])
  have e: "(house \<noteq> horse \<and> title house = title horse) \<and> \<not> (\<forall>x y. title x = title y \<longrightarrow> goods x = goods y)"
    by (rule different_goods_can_be_exchanged_under_one_title_of_equivalent_restitution[where goods=goods and title=title and first=house and second=horse and equivalent=equivalent, OF material first second])
  show ?thesis using p e by blast
qed

lemma food_and_sex_share_temperance_while_play_has_another_measure_and_a_mild_sensation_no_separate_one:
  "(CFood \<noteq> CSex \<and> virtue_for_case CFood = Some VTemperance \<and> virtue_for_case CSex = Some VTemperance) \<and>
   (virtue_for_case CPlay = Some VWit \<and> virtue_for_case CGentleSensation = None)" by simp

lemma an_increase_preserving_the_rational_aspect_can_leave_the_virtue_fixed_while_arduousness_changes_it:
  "(\<forall>n m::nat. n < m \<longrightarrow> (\<lambda>_::nat. virtue_for_case CWealth) n = (\<lambda>_::nat. virtue_for_case CWealth) m) \<and>
   (virtue_for_case CWealth = Some VLiberality \<and> virtue_for_case CGreatOutlay = Some VMagnificence) \<and>
   (virtue_for_case CHonor = Some VLoveOfHonor \<and> virtue_for_case CGreatHonor = Some VMagnanimity)" by simp

lemma social_pleasure_manifestation_and_recreation_have_three_distinct_practical_offices:
  "(virtue_for_case CPleasantCompany = Some VFriendliness \<and> virtue_for_case CSelfDisclosure = Some VTruthfulness \<and> virtue_for_case CPlay = Some VWit) \<and>
   (virtue_for_case CPleasantCompany \<noteq> virtue_for_case CSelfDisclosure \<and> virtue_for_case CSelfDisclosure \<noteq> virtue_for_case CPlay \<and> virtue_for_case CPleasantCompany \<noteq> virtue_for_case CPlay)" by simp

lemma the_uniqueness_of_a_demanding_evil_within_one_passion_does_not_transfer_to_eligible_goods:
  fixes adverse attractive demanding :: "'o \<Rightarrow> bool" and governor :: "'o \<Rightarrow> 'v"
  assumes one: "\<forall>x y. adverse x \<longrightarrow> demanding x \<longrightarrow> adverse y \<longrightarrow> demanding y \<longrightarrow> governor x = governor y"
    and a: "attractive first \<and> demanding first" and b: "attractive second \<and> demanding second" and diff: "governor first \<noteq> governor second"
  shows "(\<forall>x y. adverse x \<longrightarrow> demanding x \<longrightarrow> adverse y \<longrightarrow> demanding y \<longrightarrow> governor x = governor y) \<and>
    \<not> (\<forall>x y. attractive x \<longrightarrow> demanding x \<longrightarrow> attractive y \<longrightarrow> demanding y \<longrightarrow> governor x = governor y)"
  using assms by blast

lemma ten_virtues_about_passions_and_justice_exhaust_the_eleven_names_in_this_division:
  "(distinct virtue_list \<and> length virtue_list = 10) \<and> (VJustice \<notin> set virtue_list \<and> length (virtue_list @ [VJustice]) = 11) \<and>
   (\<forall>v. v \<in> set virtue_list \<or> v = VJustice)"
proof -
  have all: "\<And>v. v \<in> set virtue_list \<or> v = VJustice" by (case_tac v) (simp_all add: virtue_list_def)
  show ?thesis using all by (simp add: virtue_list_def)
qed

lemma an_effect_indexed_by_a_loss_cannot_exclude_all_goodness_from_what_causes_it:
  fixes loss :: "'o \<Rightarrow> bool" and causes :: "'o \<Rightarrow> 'o \<Rightarrow> bool" and being actual perfect desirable good :: "'o \<Rightarrow> bool"
  assumes displacement: "\<forall>y. loss y \<longrightarrow> (\<exists>x. causes x y)" and efficacy: "\<forall>x y. causes x y \<longrightarrow> being x"
    and esse: "\<forall>x. being x = actual x" and act: "\<forall>x. actual x = perfect x"
    and appetite: "\<forall>x. perfect x = desirable x" and account: "\<forall>x. desirable x = good x" and adverse: "loss y"
  shows "(\<exists>x. causes x y \<and> being x \<and> good x) \<and> \<not> (\<forall>x. causes x y \<longrightarrow> \<not> good x)"
proof -
  have supported: "\<forall>y. loss y \<longrightarrow> (\<exists>x. causes x y \<and> (being x \<and> good x))"
    by (rule the_cause_that_displaces_a_thing_from_its_due_condition_must_have_actuality_and_hence_some_goodness[where loss=loss and causes=causes and being=being and actual=actual and perfect=perfect and desirable=desirable and good=good, OF displacement efficacy esse act appetite account])
  show ?thesis using supported adverse by blast
qed

end
