theory Fearing_The_Occasion_Of_A_Fault
  imports Moral_Fear_Objects Hope_And_Fear
begin

lemma an_occasion_of_seduction_can_be_feared_while_fault_under_the_description_of_consent_is_within_ones_power:
  fixes voluntary easy feared influences :: "'e \<Rightarrow> bool"
  assumes will: "voluntary consent" and control: "\<forall>x. voluntary x \<longrightarrow> easy x" and hard: "\<forall>x. feared x \<longrightarrow> \<not> easy x"
    and company: "influences occasion" and danger: "\<forall>x. influences x \<longrightarrow> feared x"
  shows "(feared occasion \<and> \<not> feared consent) \<and> occasion \<noteq> consent \<and> \<not> (\<forall>x. influences x \<longrightarrow> voluntary x)"
  using fault_as_voluntary_is_not_feared_as_external[where entirelyVoluntary=voluntary and easilyAvoided=easy and feared=feared, OF will control hard] company danger control hard by auto

lemma fearing_separation_as_a_penalty_does_not_transfer_fear_to_its_voluntary_cause:
  fixes valued :: "'g \<Rightarrow> bool" and loses :: "'e \<Rightarrow> 'g \<Rightarrow> bool" and feared penal whollyVoluntary :: "'e \<Rightarrow> bool"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes grace: "valued divineGood" and loss: "loses separation divineGood" and chaste: "\<forall>e g. loses e g \<longrightarrow> valued g \<longrightarrow> feared e"
    and isaiah: "causes fault separation" and reply: "penal separation" and proper: "whollyVoluntary fault"
    and control: "\<forall>e. whollyVoluntary e \<longrightarrow> \<not> feared e"
  shows "(causes fault separation \<and> penal separation \<and> feared separation) \<and> \<not> feared fault \<and> \<not> (\<forall>a b. causes a b \<longrightarrow> feared b \<longrightarrow> feared a)"
  using fearing_separation_can_presuppose_loving_the_good[where valued=valued and loses=loses and fearedAsLoss=feared, OF grace loss chaste] isaiah reply proper control by blast

lemma changing_the_time_of_a_sorrowful_evil_does_not_by_itself_supply_the_difficulty_needed_for_fear:
  fixes grievedWhenPresent arduous fearedInProspect :: "'e \<Rightarrow> bool"
  assumes "grievedWhenPresent minor \<and> grievedWhenPresent grave" "\<not> arduous minor \<and> arduous grave"
    "\<forall>e. fearedInProspect e \<longrightarrow> arduous e" "fearedInProspect grave"
  shows "(grievedWhenPresent minor \<and> \<not> fearedInProspect minor) \<and> (grievedWhenPresent grave \<and> fearedInProspect grave) \<and> \<not> (\<forall>e. grievedWhenPresent e \<longrightarrow> fearedInProspect e)"
  using assms by blast

lemma hope_for_a_virtuous_act_can_admit_an_internal_route_even_when_the_feared_evil_requires_an_external_one:
  fixes bySelf throughAnother attainable desiredArduousGood hoped external feared :: "'o \<Rightarrow> bool"
  assumes "bySelf own \<and> \<not> external own" "throughAnother other" "\<forall>x. (bySelf x \<or> throughAnother x) \<longrightarrow> attainable x"
    "desiredArduousGood own \<and> desiredArduousGood other" "\<forall>x. desiredArduousGood x \<longrightarrow> attainable x \<longrightarrow> hoped x"
    "\<forall>x. feared x \<longrightarrow> external x"
  shows "(hoped own \<and> \<not> feared own) \<and> (throughAnother other \<and> hoped other) \<and> \<not> (\<forall>x. hoped x \<longrightarrow> external x)"
  using assms by blast

lemma future_disgrace_can_be_the_object_of_shame_after_a_freely_chosen_deed:
  fixes past future voluntary external feared :: "'e \<Rightarrow> bool" and follows :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "past deed \<and> voluntary deed" "future disgrace \<and> external disgrace \<and> follows disgrace deed"
    "\<forall>x y. future x \<longrightarrow> external x \<longrightarrow> follows x y \<longrightarrow> feared x" "\<forall>x. future x \<longrightarrow> \<not> past x" "\<forall>x. voluntary x \<longrightarrow> \<not> feared x"
  shows "(past deed \<and> \<not> feared deed) \<and> (future disgrace \<and> feared disgrace) \<and> deed \<noteq> disgrace"
  using assms by auto

lemma the_two_kinds_of_shame_allow_the_fear_after_a_deed_to_take_a_reproach_from_others_as_its_object:
  fixes before after blush shame :: "'a \<Rightarrow> bool" and fearedByReasonOf :: "'a \<Rightarrow> 'e \<Rightarrow> bool" and external :: "'e \<Rightarrow> bool"
  assumes n: "before proposed" and d: "after past" and pr: "\<forall>a. before a \<longrightarrow> blush a" and mem: "\<forall>a. after a \<longrightarrow> shame a"
    and times: "\<forall>a. after a \<longrightarrow> \<not> before a" and others: "external reproach"
    and risk: "\<forall>a. after a \<longrightarrow> shame a \<longrightarrow> fearedByReasonOf a reproach"
  shows "(blush proposed \<and> shame past \<and> proposed \<noteq> past) \<and> (\<exists>e. external e \<and> fearedByReasonOf past e)"
  using shame_at_what_is_done_and_fear_of_disgrace[where prospectiveDisgrace=before and performedDisgrace=after and blush=blush and shame=shame, OF n d pr mem times] d others risk by blast

lemma a_strong_external_inclination_can_be_common_to_two_possible_responses_with_different_consents:
  shows "\<exists>pressure consent :: bool \<Rightarrow> bool.
    (\<forall>r. pressure r) \<and> consent True \<and> \<not> consent False \<and> \<not> (\<forall>r. pressure r \<longrightarrow> consent r)"
  by (rule exI[of _ "\<lambda>r. True"], rule exI[of _ "\<lambda>r. r"], auto)

end
