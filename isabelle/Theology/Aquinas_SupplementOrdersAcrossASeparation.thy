theory Aquinas_SupplementOrdersAcrossASeparation
  imports Aquinas_SupplementEpiscopalCommission Lombard_Grades_Of_Ministry_And_Simony_Arguments
begin

lemma the_loss_of_absolving_jurisdiction_excludes_ordination_only_if_the_greater_power_presupposes_this_lesser_power:
  fixes bishop :: "'e"
    and canAbsolve canOrdain :: "'e \<Rightarrow> bool"
  assumes "\<not> canAbsolve bishop"
      "(\<forall> x. canOrdain x \<longrightarrow> canAbsolve x)"
  shows "\<not> canOrdain bishop"
  using assms by blast

lemma absence_of_a_further_character_excludes_persistence_only_if_no_other_consecrated_power_can_persist:
  fixes episcopacy :: "'e"
    and furtherCharacter persists :: "'e \<Rightarrow> bool"
  assumes "\<not> furtherCharacter episcopacy"
      "(\<forall> x. persists x \<longrightarrow> furtherCharacter x)"
  shows "\<not> persists episcopacy"
  using assms by blast

lemma the_civil_rule_for_expelled_members_excludes_conferral_only_if_valid_conferral_equals_authorized_allocation_of_office:
  fixes minister :: "'e"
    and expelled allocatesOffice canConfer :: "'e \<Rightarrow> bool"
  assumes "expelled minister"
      "(\<forall> x. expelled x \<longrightarrow> \<not> allocatesOffice x)"
      "(\<forall> x. canConfer x \<longrightarrow> allocatesOffice x)"
  shows "\<not> canConfer minister"
  using assms by blast

lemma failure_of_two_supposed_connections_to_the_passion_excludes_efficacy_only_if_they_exhaust_the_possible_connections:
  fixes minister :: "'e"
    and byPersonalFaith byChurchFaith linkedToPassion effective :: "'e \<Rightarrow> bool"
  assumes "\<not> byPersonalFaith minister \<and> \<not> byChurchFaith minister"
      "(\<forall> x. linkedToPassion x \<longrightarrow> byPersonalFaith x \<or> byChurchFaith x)"
      "(\<forall> x. effective x \<longrightarrow> linkedToPassion x)"
  shows "\<not> effective minister"
  using assms by blast

lemma the_claim_that_a_blessing_becomes_a_curse_would_exclude_valid_orders_if_it_negated_the_first_effect:
  fixes rite :: "'e"
    and givesValidBlessing confersOrders :: "'e \<Rightarrow> bool"
  assumes "\<not> givesValidBlessing rite"
      "(\<forall> x. confersOrders x \<longrightarrow> givesValidBlessing x)"
  shows "\<not> confersOrders rite"
  using assms by blast

lemma a_reconciled_bishop_who_is_not_consecrated_again_supports_the_persistence_of_his_power:
  fixes bishop :: "'e"
    and reconsecrated lostOrdainingPower :: "'e \<Rightarrow> bool"
  assumes "\<not> reconsecrated bishop"
      "(\<forall> x. lostOrdainingPower x \<longrightarrow> reconsecrated x)"
  shows "\<not> lostOrdainingPower bishop"
  using assms by blast

lemma persistence_of_orders_counting_against_loss_of_the_greater_power_needs_a_monotonicity_premise:
  fixes ordainingPower powerOfOrder :: "'e"
    and higher :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and lostBySeparation :: "'e \<Rightarrow> bool"
  assumes "higher ordainingPower powerOfOrder"
      "\<not> lostBySeparation powerOfOrder"
      "(\<forall> x y. higher x y \<longrightarrow> lostBySeparation x \<longrightarrow> lostBySeparation y)"
  shows "\<not> lostBySeparation ordainingPower"
  using assms by blast

lemma the_retained_external_ministry_of_baptism_supports_ordination_under_a_shared_account_of_divine_interior_action:
  fixes baptism orders :: "'e"
    and externalService remainsAvailable :: "'e \<Rightarrow> bool"
  assumes "externalService baptism \<and> externalService orders"
      "remainsAvailable baptism"
      "(\<forall> x y. externalService x \<longrightarrow> externalService y \<longrightarrow> remainsAvailable x \<longrightarrow> remainsAvailable y)"
  shows "remainsAvailable orders"
  using assms by blast

datatype view_of_separated_conferral = FirstLoss | SecondFullEffects | ThirdRecipientObstacle | FourthFirstGenerationOnly
fun separated_conferral_answers :: "view_of_separated_conferral \<Rightarrow> bool \<times> bool \<times> bool option" where
  "separated_conferral_answers FirstLoss = (False, False, None)" |
  "separated_conferral_answers SecondFullEffects = (True, True, Some True)" |
  "separated_conferral_answers ThirdRecipientObstacle = (True, True, Some False)" |
  "separated_conferral_answers FourthFirstGenerationOnly = (True, False, None)"

lemma only_the_third_of_the_four_reported_views_affirms_transmission_while_excluding_fruit_in_the_prohibited_case:
  "(separated_conferral_answers view = (True, True, Some False) \<longleftrightarrow> view = ThirdRecipientObstacle) \<and>
   ((fst (separated_conferral_answers view) \<and> \<not> fst (snd (separated_conferral_answers view))) \<longleftrightarrow> view = FourthFirstGenerationOnly)"
  by (cases view) simp_all

lemma a_genuine_consecration_transmits_the_power_that_accompanies_it_even_across_two_generations:
  fixes first second third :: "'e"
    and hasPower :: "'e \<Rightarrow> bool"
    and confersAccordingToRite genuineConsecration :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "hasPower first"
      "confersAccordingToRite first second \<and> confersAccordingToRite second third"
      "(\<forall> x y. hasPower x \<longrightarrow> confersAccordingToRite x y \<longrightarrow> genuineConsecration x y)"
      "(\<forall> x y. genuineConsecration x y \<longrightarrow> hasPower y)"
  shows "hasPower second \<and> hasPower third"
  using assms by blast

lemma absolution_can_fail_for_want_of_jurisdiction_even_where_a_power_of_orders_remains:
  fixes minister :: "'e"
    and jurisdiction canAbsolve hasOrders :: "'e \<Rightarrow> bool"
  assumes "\<not> jurisdiction minister"
      "(\<forall> x. canAbsolve x \<longrightarrow> jurisdiction x)"
      "hasOrders minister"
  shows "hasOrders minister \<and> \<not> canAbsolve minister"
  using assms by blast

lemma a_power_conferred_by_consecration_can_persist_without_being_named_a_character:
  fixes episcopacy :: "'e"
    and conferredByConsecration enduring calledCharacter :: "'e \<Rightarrow> bool"
  assumes "conferredByConsecration episcopacy"
      "(\<forall> x. conferredByConsecration x \<longrightarrow> enduring x)"
      "\<not> calledCharacter episcopacy"
  shows "enduring episcopacy \<and> \<not> calledCharacter episcopacy"
  using assms by blast

lemma a_recipient_can_hold_the_grade_without_receiving_licence_to_exercise_it:
  fixes recipient :: "'e"
    and receivesOrder licitExercise :: "'e \<Rightarrow> bool"
  assumes "receivesOrder recipient"
      "\<not> licitExercise recipient"
  shows "\<not> ((\<forall> x. receivesOrder x \<longrightarrow> licitExercise x))"
  using assms by blast

lemma ecclesial_form_can_supply_the_relevant_connection_even_when_personal_communion_is_absent:
  fixes minister :: "'e"
    and personallyInCommunion keepsChurchForm linkedToPassion :: "'e \<Rightarrow> bool"
  assumes "\<not> personallyInCommunion minister"
      "keepsChurchForm minister"
      "(\<forall> x. keepsChurchForm x \<longrightarrow> linkedToPassion x)"
  shows "\<not> personallyInCommunion minister \<and> linkedToPassion minister"
  using assms by blast

lemma reference_to_the_ultimate_effect_leaves_valid_conferral_compatible_with_the_recipients_obstacle:
  fixes act :: "'e"
    and validRite prohibitedReceipt obstacle receivesGrace :: "'e \<Rightarrow> bool"
  assumes "validRite act"
      "prohibitedReceipt act"
      "(\<forall> x. prohibitedReceipt x \<longrightarrow> obstacle x)"
      "(\<forall> x. receivesGrace x \<longrightarrow> \<not> obstacle x)"
  shows "validRite act \<and> \<not> receivesGrace act"
  using assms valid_reception_and_fruit_can_be_separated_by_an_obstacle by metis

lemma the_fourth_report_and_the_commentarys_reply_give_opposite_judgments_about_the_power_of_the_same_successor:
  fixes first successor nextBishop :: "'minister"
    and ordainedInUnity outside fourthPower givesGrace commentaryPower :: "'minister \<Rightarrow> bool"
    and promotion genuine :: "'minister \<Rightarrow> 'minister \<Rightarrow> bool"
  assumes insideFirst: "ordainedInUnity first" and separatedFirst: "outside first"
    and outsideOrigin: "\<not> ordainedInUnity successor" and separatedSuccessor: "outside successor"
    and retention: "\<forall>x. ordainedInUnity x \<longrightarrow> outside x \<longrightarrow> fourthPower x"
    and denial: "\<forall>x. \<not> ordainedInUnity x \<longrightarrow> outside x \<longrightarrow> \<not> fourthPower x"
    and grace: "\<forall>x. givesGrace x \<longrightarrow> fourthPower x"
    and sharedFirst: "fourthPower first \<longrightarrow> commentaryPower first"
    and succession: "promotion first successor \<and> promotion successor nextBishop"
    and efficacy: "\<forall>x y. commentaryPower x \<longrightarrow> promotion x y \<longrightarrow> genuine x y"
    and transmission: "\<forall>x y. genuine x y \<longrightarrow> commentaryPower y"
  shows "(fourthPower first \<and> commentaryPower first) \<and>
    (\<not> fourthPower successor \<and> \<not> givesGrace successor \<and> commentaryPower successor) \<and>
    commentaryPower nextBishop \<and> \<not> (\<forall>p. fourthPower p \<longleftrightarrow> commentaryPower p)"
proof -
  note reported = the_fourth_schools_first_bishop_and_his_successor_disagree_with_unrestricted_transmission_of_the_power
    [where first=first and successor=successor and ordainedInUnity=ordainedInUnity and outside=outside
     and canOrdain=fourthPower and givesGrace=givesGrace and promotes=promotion,
     OF insideFirst separatedFirst outsideOrigin separatedSuccessor retention denial grace succession[THEN conjunct1]]
  have initial: "commentaryPower first" using reported sharedFirst by blast
  note transmitted = a_genuine_consecration_transmits_the_power_that_accompanies_it_even_across_two_generations
    [where first=first and second=successor and third=nextBishop and hasPower=commentaryPower
      and confersAccordingToRite=promotion and genuineConsecration=genuine,
      OF initial succession efficacy transmission]
  show ?thesis using reported initial transmitted by blast
qed

end
