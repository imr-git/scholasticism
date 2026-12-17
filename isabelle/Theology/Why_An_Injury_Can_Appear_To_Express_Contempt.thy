theory Why_An_Injury_Can_Appear_To_Express_Contempt
  imports Moral_Anger_Causes Judging_Commanding_And_Moving_To_Act
begin

lemma a_just_judgment_about_one_persons_treatment_does_not_settle_anothers_anger:
  fixes anger redress thinksUnjust :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes aim: "\<forall>x i. anger x i \<longrightarrow> redress x i" and due: "\<forall>x i. redress x i \<longrightarrow> thinksUnjust x i"
    and accepts: "\<not> thinksUnjust self e" and resents: "anger other e"
  shows "\<not> anger self e \<and> thinksUnjust other e \<and> self \<noteq> other"
proof -
  have calm: "\<not> anger self e" by (rule anger_tracks_apparent_injustice[OF aim due accepts])
  then show ?thesis using resents aim due by blast
qed

lemma injury_ascribed_to_ignorance_or_passion_can_leave_less_anger_than_a_deliberate_slight:
  shows "let degree = (\<lambda>i p. if i then 0::nat else if p then 1 else 2);
    mitigated = (\<lambda>i p. i \<or> p) in degree True False = 0 \<and>
    0 < degree False True \<and> degree False True < degree False False \<and>
    mitigated True False \<and> mitigated False True \<and> \<not> mitigated False False"
  by (simp add: Let_def)

lemma an_apparent_loss_of_excellence_can_connect_each_of_the_three_forms_of_slighting_to_anger:
  fixes contempt spite insolence slighted ground :: "'e \<Rightarrow> bool"
    and threatens :: "'e \<Rightarrow> 'g \<Rightarrow> bool" and valued :: "'g \<Rightarrow> bool"
  assumes forms: "\<forall>e. slighted e \<longleftrightarrow> contempt e \<or> spite e \<or> insolence e"
    and regard: "\<forall>e g. threatens e g \<longrightarrow> valued g \<longrightarrow> slighted e"
    and provokes: "\<forall>e. slighted e \<longrightarrow> ground e"
  shows "(\<forall>e. (contempt e \<or> spite e \<or> insolence e) \<longrightarrow> ground e) \<and>
    (\<forall>e g. threatens e g \<longrightarrow> valued g \<longrightarrow> (contempt e \<or> spite e \<or> insolence e) \<and> ground e)"
  using assms by blast

lemma sorrow_and_the_desire_for_redress_can_follow_an_estimated_injury_even_when_no_slight_occurred:
  fixes wrong believes grieves redress actualContempt :: "'e \<Rightarrow> bool"
  assumes account: "\<forall>e. (wrong e \<or> believes e) \<longrightarrow> grieves e"
    and movement: "\<forall>e. grieves e \<longrightarrow> believes e \<longrightarrow> redress e"
    and error_case: "believes e \<and> \<not> wrong e \<and> \<not> actualContempt e"
  shows "grieves e \<and> redress e \<and> \<not> (\<forall>x. redress x \<longrightarrow> wrong x) \<and> \<not> (\<forall>x. redress x \<longrightarrow> actualContempt x)"
  using assms by blast

lemma the_wounded_animal_can_defend_a_natural_excellence_without_a_conception_of_honor:
  fixes impulse natural selfOrders commands seeksExcellence wounded fights knowsHonor :: "'a \<Rightarrow> bool"
  assumes instinct: "natural animal \<and> impulse animal \<and> \<not> selfOrders animal"
    and human: "impulse person \<and> selfOrders person \<and> commands person" and proper: "\<forall>x. commands x \<longrightarrow> selfOrders x"
    and aim: "seeksExcellence animal" and wound: "wounded animal"
    and defense: "\<forall>x. seeksExcellence x \<longrightarrow> wounded x \<longrightarrow> fights x" and honor_fact: "\<not> knowsHonor animal"
  shows "fights animal \<and> \<not> knowsHonor animal \<and> \<not> commands animal \<and> \<not> (\<forall>x. fights x \<longrightarrow> knowsHonor x)"
  using impulse_to_action_can_follow_natural_instinct_or_a_rational_order[where impulse=impulse and natural=natural and selfOrders=selfOrders and commands=commands and animal=animal and person=person, OF instinct human proper]
    aim wound defense honor_fact by blast

lemma four_outward_occasions_can_signify_disregard_under_different_conditions:
  fixes forgets heedlessNews rejoices blocks gains looksLikeDisregard :: "'e \<Rightarrow> bool"
  assumes memory: "\<forall>e. forgets e \<longrightarrow> looksLikeDisregard e"
    and tidings: "\<forall>e. heedlessNews e \<longrightarrow> looksLikeDisregard e"
    and misfortune: "\<forall>e. rejoices e \<longrightarrow> looksLikeDisregard e"
    and friendship: "\<forall>e. blocks e \<longrightarrow> \<not> gains e \<longrightarrow> looksLikeDisregard e"
    and business: "blocks rival \<and> gains rival \<and> \<not> looksLikeDisregard rival"
  shows "(\<forall>e. (forgets e \<or> heedlessNews e \<or> rejoices e \<or> (blocks e \<and> \<not> gains e)) \<longrightarrow> looksLikeDisregard e) \<and>
    \<not> (\<forall>e. blocks e \<longrightarrow> looksLikeDisregard e)"
  using assms by blast

lemma an_equal_material_loss_can_be_judged_more_grievous_when_it_is_ascribed_to_contempt:
  fixes loss :: "'e \<Rightarrow> 'g" and grievance :: "'e \<Rightarrow> nat" and deliberate mitigated :: "'e \<Rightarrow> bool"
  assumes estimate: "\<forall>a b. loss a = loss b \<longrightarrow> deliberate a \<longrightarrow> mitigated b \<longrightarrow> grievance b < grievance a"
    and same: "loss slight = loss mistake" and intent: "deliberate slight" and excuse: "mitigated mistake"
  shows "grievance mistake < grievance slight \<and> \<not> (\<forall>a b. loss a = loss b \<longrightarrow> grievance a = grievance b)"
  using assms by (metis less_irrefl)

lemma revising_an_attribution_of_deliberate_contempt_can_reduce_anger_and_supply_a_reason_for_pardon:
  fixes loss :: "'e \<Rightarrow> 'g" and grievance :: "'e \<Rightarrow> nat"
    and judgesChosen seesContempt excuses hasGroundToPardon :: "'e \<Rightarrow> bool"
  assumes readsMotive: "\<forall>e. judgesChosen e \<longrightarrow> seesContempt e"
    and mercy: "\<forall>e. excuses e \<longrightarrow> hasGroundToPardon e"
    and estimate: "\<forall>a b. loss a = loss b \<longrightarrow> seesContempt a \<longrightarrow> excuses b \<longrightarrow> grievance b < grievance a"
    and same: "loss first = loss revised" and choice: "judgesChosen first" and excuse: "excuses revised"
  shows "seesContempt first \<and> hasGroundToPardon revised \<and> grievance revised < grievance first \<and>
    \<not> (\<forall>a b. loss a = loss b \<longrightarrow> grievance a = grievance b)"
proof -
  have slight: "seesContempt first" using readsMotive choice by blast
  have difference: "grievance revised < grievance first \<and> \<not> (\<forall>a b. loss a = loss b \<longrightarrow> grievance a = grievance b)"
    by (rule an_equal_material_loss_can_be_judged_more_grievous_when_it_is_ascribed_to_contempt[where loss=loss and grievance=grievance and deliberate=seesContempt and mitigated=excuses and slight=first and mistake=revised, OF estimate same slight excuse])
  then show ?thesis using slight mercy excuse by blast
qed

end
