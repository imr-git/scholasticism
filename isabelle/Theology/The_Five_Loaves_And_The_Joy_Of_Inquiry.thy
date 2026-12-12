theory The_Five_Loaves_And_The_Joy_Of_Inquiry
  imports Moral_Delight_Causes Passions_In_Christ
begin

lemma hope_can_make_the_inquirers_lack_of_an_explanation_an_occasion_of_joy:
  fixes observes knows asks hopes glad :: "'p \<Rightarrow> bool"
  assumes effect: "observes p" and unknown: "\<not> knows p"
    and wonder: "\<forall>x. observes x \<longrightarrow> \<not> knows x \<longrightarrow> asks x" and hope: "hopes p"
    and expectation: "\<forall>x. asks x \<longrightarrow> hopes x \<longrightarrow> glad x"
  shows "(asks p \<and> glad p) \<and> (\<exists>(ignorant::bool \<Rightarrow> bool) seeks expects delights.
    (ignorant False \<and> \<not> seeks False \<and> \<not> delights False) \<and>
    (ignorant True \<and> seeks True \<and> expects True \<and> delights True))"
proof
  have joy: "glad p" by (rule wonder_pleases_through_hope_of_understanding[where p=p and seesEffect=observes and knowsCause=knows and inquires=asks and hopes=hopes and delights=glad, OF effect unknown wonder hope expectation])
  with effect unknown wonder show "asks p \<and> glad p" by blast
  show "\<exists>(ignorant::bool \<Rightarrow> bool) seeks expects delights.
    (ignorant False \<and> \<not> seeks False \<and> \<not> delights False) \<and>
    (ignorant True \<and> seeks True \<and> expects True \<and> delights True)"
    by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ id], rule exI[of _ id]) simp
qed

lemma discovering_that_an_effect_differs_from_ones_estimate_need_not_uncover_its_cause:
  "\<exists>(foresees::bool \<Rightarrow> bool) effectObserved recognizesDifference knowsCause.
    (\<not> foresees True \<and> effectObserved True \<and> recognizesDifference True \<and> \<not> knowsCause True) \<and>
    \<not> (\<forall>a. recognizesDifference a \<longrightarrow> knowsCause a)"
  by (rule exI[of _ "\<lambda>_. False"], rule exI[of _ id], rule exI[of _ id], rule exI[of _ "\<lambda>_. False"]) (simp add: all_bool_eq ex_bool_eq)

lemma contemplating_a_known_truth_can_afford_more_rest_while_discovery_is_more_keenly_felt:
  "\<exists>(rest::bool \<Rightarrow> nat) (desire::bool \<Rightarrow> nat) (felt::bool \<Rightarrow> nat).
    (rest False < rest True \<and> desire True < desire False \<and> felt True < felt False) \<and>
    \<not> (\<forall>a b. rest a < rest b \<longrightarrow> felt a \<le> felt b)"
  by (rule exI[of _ "\<lambda>p. if p then 2 else 1"], rule exI[of _ "\<lambda>p. if p then (1::nat) else 3"], rule exI[of _ "\<lambda>p. if p then (1::nat) else 3"]) (simp add: all_bool_eq ex_bool_eq)

lemma augustines_grain_and_five_loaves_can_have_one_agent_and_differ_in_the_notice_they_receive:
  "\<exists>(source::bool \<Rightarrow> unit) (familiar::bool \<Rightarrow> bool) arrestsAttention.
    source False = source True \<and> familiar False \<and> \<not> familiar True \<and> \<not> arrestsAttention False \<and> arrestsAttention True \<and>
    \<not> (\<forall>a b. source a = source b \<longrightarrow> (arrestsAttention a = arrestsAttention b))"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ Not], rule exI[of _ id]) (simp add: all_bool_eq ex_bool_eq)

lemma the_pleasure_of_recognizing_an_image_does_not_require_pleasure_in_seeing_the_original:
  assumes "\<not> pleasantToSee orig" "represents image orig" "recognizes image orig"
    "\<And>x y. represents x y \<Longrightarrow> recognizes x y \<Longrightarrow> pleasantToSee x"
  shows "(pleasantToSee image \<and> \<not> pleasantToSee orig) \<and>
    \<not> (\<forall>x y. represents x y \<longrightarrow> pleasantToSee x \<longrightarrow> pleasantToSee y)"
  using assms by blast

lemma the_delight_of_an_unexpected_escape_can_be_added_to_the_joy_of_recognizing_safety:
  assumes past: "remembers e" and safe: "escaped e" and surprise: "unexpected e" and painful: "\<not> enjoyedDanger e"
    and recall: "\<forall>x. remembers x \<longrightarrow> escaped x \<longrightarrow> recognizes x" and rest: "\<forall>x. recognizes x \<longrightarrow> glad x"
    and wonder: "\<And>x. unexpected x \<Longrightarrow> glad x \<Longrightarrow> intensifies x"
  shows "glad e \<and> intensifies e \<and> \<not> (\<forall>x. intensifies x \<longrightarrow> enjoyedDanger x)"
proof -
  have joy: "glad e" by (rule remembered_sorrow_can_cause_present_delight[where e=e and remembers=remembers and escaped=escaped and awareOfSafety=recognizes and rejoices=glad, OF past safe recall rest])
  from joy surprise painful wonder show ?thesis by blast
qed

lemma a_new_experience_can_leave_every_item_of_infused_knowledge_without_a_new_acquisition:
  "\<exists>(acquired::bool \<Rightarrow> bool \<Rightarrow> bool) infused x.
    (acquired True x \<and> \<not> acquired False x) \<and> (\<forall>y::bool. infused True y \<longrightarrow> infused False y)"
  using novelty_can_be_confined_to_experience by blast

end
