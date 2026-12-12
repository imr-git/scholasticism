theory Objects_And_Directions_Of_Fear_Disputed
  imports Hope_And_The_State_Of_Its_Bearer_Disputed Hope_And_Fear
begin

datatype godward_motive = TowardFromPenalty | TowardFromOffense | TowardFromBoth
datatype fear_orientation = PriorToChoice | AwayThroughFear | TowardThroughFear godward_motive

lemma the_future_evil_aspect_of_fear_excludes_identifying_its_evil_with_god:
  fixes fearedAsEvil evil :: "'o \<Rightarrow> bool"
    and god :: "'o"
  assumes "\<forall> x. fearedAsEvil x \<longrightarrow> evil x"
    "\<not> evil god"
  shows "\<not> fearedAsEvil god"
  using assms by blast

lemma the_incompatibility_of_hope_and_fear_applies_directly_only_under_a_common_description:
  fixes hoped feared :: "'o \<Rightarrow> bool"
    and god :: "'o"
  assumes "hoped god"
    "\<forall> x. hoped x \<longrightarrow> \<not> feared x"
  shows "\<not> feared god"
  using assms by blast

lemma the_objection_from_hosea_requires_identifying_every_feared_evil_with_the_ruin_attributed_to_the_agent:
  fixes sourceOfRuin toBeFeared :: "'p \<Rightarrow> bool"
    and god :: "'p"
  assumes "\<not> sourceOfRuin god"
    "\<forall> p. toBeFeared p \<longrightarrow> sourceOfRuin p"
  shows "\<not> toBeFeared god"
  using assms by blast

lemma the_prophets_address_the_same_divine_addressee_under_kingship_and_lordship:
  fixes calledKing calledLord fittingFear :: "'p \<Rightarrow> bool"
    and god :: "'p"
  assumes "calledKing god"
    "calledLord god"
    "\<forall> p. calledKing p \<longrightarrow> calledLord p \<longrightarrow> fittingFear p"
  shows "fittingFear god"
  using assms by blast

lemma a_good_one_fears_to_lose_can_be_distinct_from_the_evil_of_losing_it:
  fixes valued :: "'g \<Rightarrow> bool"
    and loses :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and fearedAsLoss :: "'e \<Rightarrow> bool"
    and separation :: "'e"
    and divineGood :: "'g"
  assumes "valued divineGood"
    "loses separation divineGood"
    "\<forall> e g. loses e g \<longrightarrow> valued g \<longrightarrow> fearedAsLoss e"
  shows "fearedAsLoss separation"
  using assms by (rule fearing_separation_can_presuppose_loving_the_good)

lemma justice_and_mercy_yield_different_respects_in_which_the_same_god_is_feared_and_hoped_in:
  fixes fearUnder hopeUnder :: "'o \<Rightarrow> 'r \<Rightarrow> bool"
    and god :: "'o"
    and justice mercy :: "'r"
  assumes "fearUnder god justice"
    "hopeUnder god mercy"
    "justice \<noteq> mercy"
  shows "\<exists> x r s. fearUnder x r \<and> hopeUnder x s \<and> r \<noteq> s"
  using assms by blast

lemma inflicting_a_just_penalty_does_not_make_the_judge_author_of_the_fault:
  fixes justPenalty fault divineAuthorship :: "'e \<Rightarrow> bool"
    and penalty offense :: "'e"
  assumes "justPenalty penalty"
    "fault offense"
    "\<forall> x. justPenalty x \<longrightarrow> divineAuthorship x"
    "\<forall> x. fault x \<longrightarrow> \<not> divineAuthorship x"
  shows "penalty \<noteq> offense"
  using assms by metis

lemma a_division_by_passions_would_challenge_the_fourfold_list_if_every_division_had_to_list_the_same_items:
  fixes namedByDamascene listedInFour :: "'k \<Rightarrow> bool"
    and shame :: "'k"
  assumes "namedByDamascene shame"
    "\<not> listedInFour shame"
  shows "\<not> (\<forall> k. namedByDamascene k \<longrightarrow> listedInFour k)"
  using assms by blast

lemma a_natural_fear_neutral_in_itself_would_escape_a_division_restricted_to_moral_good_and_evil:
  fixes morallyGood morallyBad coveredByMoralDivision :: "'a \<Rightarrow> bool"
    and naturalFear :: "'a"
  assumes "\<not> morallyGood naturalFear \<and> \<not> morallyBad naturalFear"
    "\<forall> a. coveredByMoralDivision a \<longrightarrow> morallyGood a \<or> morallyBad a"
  shows "\<not> coveredByMoralDivision naturalFear"
  using assms by blast

lemma distinguishing_every_kind_of_fear_by_its_familial_image_would_add_a_spousal_kind:
  fixes fearKind :: "'r \<Rightarrow> 'k"
    and filial spousal :: "'r"
  assumes "filial \<noteq> spousal"
    "\<forall> x y. fearKind x = fearKind y \<longrightarrow> x = y"
  shows "fearKind filial \<noteq> fearKind spousal"
  using assms by blast

lemma one_coarse_object_test_would_identify_the_kinds_that_all_fear_a_penalty:
  fixes fearsPenalty :: "'f \<Rightarrow> bool"
    and kind :: "'f \<Rightarrow> 'k"
    and servile initial :: "'f"
  assumes "fearsPenalty servile \<and> fearsPenalty initial"
    "\<forall> x y. fearsPenalty x \<longrightarrow> fearsPenalty y \<longrightarrow> kind x = kind y"
  shows "kind servile = kind initial"
  using assms by blast

lemma different_temporal_losses_would_split_human_and_worldly_fear_if_only_the_material_loss_counted:
  fixes lossFeared :: "'f \<Rightarrow> 'g"
    and humanFear worldlyFear :: "'f"
    and bodilyHarm lossOfGoods :: "'g"
  assumes "lossFeared humanFear = bodilyHarm"
    "lossFeared worldlyFear = lossOfGoods"
    "bodilyHarm \<noteq> lossOfGoods"
  shows "humanFear \<noteq> worldlyFear"
  using assms by metis

lemma lombards_fourfold_division_exhausts_specified_orientations_of_fear:
  assumes "f \<noteq> PriorToChoice"
  shows "f = AwayThroughFear \<or> f = TowardThroughFear TowardFromPenalty \<or>
         f = TowardThroughFear TowardFromOffense \<or> f = TowardThroughFear TowardFromBoth"
  using assms by (cases f; auto; rename_tac m; case_tac m; auto)

lemma the_same_kind_of_passion_can_be_specified_by_different_relations_to_god:
  fixes passionKind :: "'a \<Rightarrow> 'k"
    and direction :: "'a \<Rightarrow> 'r"
    and first second :: "'a"
  assumes "passionKind first = passionKind second"
    "direction first \<noteq> direction second"
  shows "\<not> (\<forall> x y. passionKind x = passionKind y \<longrightarrow> direction x = direction y)"
  using assms by blast

lemma natural_fear_considered_before_moral_choice_precedes_the_fourfold_division:
  "PriorToChoice \<noteq> AwayThroughFear \<and> PriorToChoice \<noteq> TowardThroughFear motive"
  by simp

lemma filial_and_spousal_images_can_share_the_same_formal_principle_of_loving_union:
  fixes motive :: "'r \<Rightarrow> 'm"
    and filial spousal :: "'r"
    and charity :: "'m"
  assumes "motive filial = charity"
    "motive spousal = charity"
  shows "motive filial = motive spousal"
  using assms by metis

lemma worldly_servile_and_initial_fear_can_all_regard_penalty_without_one_orientation:
  "AwayThroughFear \<noteq> TowardThroughFear TowardFromPenalty \<and>
   AwayThroughFear \<noteq> TowardThroughFear TowardFromBoth \<and>
   TowardThroughFear TowardFromPenalty \<noteq> TowardThroughFear TowardFromBoth"
  by simp

lemma different_temporal_losses_can_have_the_same_moral_orientation:
  fixes materialLoss :: "'f \<Rightarrow> 'g"
    and direction :: "'f \<Rightarrow> 'd"
    and first second :: "'f"
    and withdrawal :: "'d"
  assumes "materialLoss first \<noteq> materialLoss second"
    "direction first = withdrawal"
    "direction second = withdrawal"
  shows "\<exists> x y. materialLoss x \<noteq> materialLoss y \<and> direction x = direction y"
  using assms by metis

lemma the_unjust_judge_in_luke_makes_failure_of_human_regard_an_object_of_reproach:
  fixes lacksRegard censuredForDisregard :: "'p \<Rightarrow> bool"
    and judge :: "'p"
  assumes "lacksRegard judge"
    "censuredForDisregard judge"
  shows "\<exists> p. lacksRegard p \<and> censuredForDisregard p"
  using assms by blast

lemma the_example_of_civic_authority_supplies_an_instance_in_which_fear_can_encourage_good_action:
  fixes fearsCivilPenalty refrainsFromWrong :: "'p \<Rightarrow> bool"
    and citizen :: "'p"
  assumes "fearsCivilPenalty citizen"
    "\<forall> p. fearsCivilPenalty p \<longrightarrow> refrainsFromWrong p"
  shows "\<exists> p. fearsCivilPenalty p \<and> refrainsFromWrong p"
  using assms by blast

lemma natural_concern_for_bodily_harm_refutes_counting_every_concern_for_temporal_goods_as_already_wrong:
  fixes fearsTemporalLoss naturalAsSuch wrongAsSuch :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "fearsTemporalLoss response \<and> naturalAsSuch response"
    "\<forall> a. naturalAsSuch a \<longrightarrow> \<not> wrongAsSuch a"
  shows "\<not> (\<forall> a. fearsTemporalLoss a \<longrightarrow> wrongAsSuch a)"
  using assms by blast

lemma the_judgment_on_worldly_fear_uses_the_interpretation_of_the_prohibition_in_matthew:
  fixes namedByProhibition morallyWrong :: "'a \<Rightarrow> bool"
    and worldly :: "'a"
  assumes "namedByProhibition worldly"
    "\<forall> a. namedByProhibition a \<longrightarrow> morallyWrong a"
  shows "morallyWrong worldly"
  using assms by blast

lemma respect_for_a_person_under_the_image_of_god_differs_from_deference_to_opposition_against_god:
  fixes reasonFor :: "'a \<Rightarrow> 'r"
    and regard deference :: "'a"
    and divineImage opposition :: "'r"
  assumes "reasonFor regard = divineImage"
    "reasonFor deference = opposition"
    "divineImage \<noteq> opposition"
  shows "regard \<noteq> deference"
  using assms by metis

lemma a_secular_penalty_can_prompt_avoidance_of_fault_without_becoming_an_occasion_of_withdrawal:
  fixes fearsCivicPenalty turnsFromWrong withdrawsFromJustice :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "fearsCivicPenalty response"
    "turnsFromWrong response"
    "\<forall> a. turnsFromWrong a \<longrightarrow> \<not> withdrawsFromJustice a"
  shows "\<not> (\<forall> a. fearsCivicPenalty a \<longrightarrow> withdrawsFromJustice a)"
  using assms by blast

lemma the_natural_desire_to_avoid_bodily_loss_can_be_distinguished_from_a_choice_to_abandon_justice:
  fixes avoidsBodilyHarm adheresToJustice :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "avoidsBodilyHarm response"
    "adheresToJustice response"
  shows "\<not> (\<forall> a. avoidsBodilyHarm a \<longrightarrow> \<not> adheresToJustice a)"
  using assms by blast

lemma a_bad_use_would_disqualify_all_such_fear_only_if_the_features_of_that_use_were_essential:
  fixes fearsPenalty badlyMotivated goodUse :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fearsPenalty a \<longrightarrow> badlyMotivated a"
    "\<forall> a. badlyMotivated a \<longrightarrow> \<not> goodUse a"
  shows "\<forall> a. fearsPenalty a \<longrightarrow> \<not> goodUse a"
  using assms by blast

lemma gregorys_example_conjoins_fear_of_penalty_with_failure_to_love_the_divine_good:
  fixes fearsPenalty lovesDivineGood arisesFromPride :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "fearsPenalty act \<and> \<not> lovesDivineGood act"
    "\<forall> a. fearsPenalty a \<longrightarrow> \<not> lovesDivineGood a \<longrightarrow> arisesFromPride a"
  shows "\<exists> a. fearsPenalty a \<and> arisesFromPride a"
  using assms by blast

lemma transferring_the_judgment_about_mercenary_love_requires_an_analogy_of_formal_opposition:
  fixes opposedAsSuch disordered :: "'k \<Rightarrow> bool"
    and servile mercenary :: "'k"
  assumes "opposedAsSuch mercenary"
    "opposedAsSuch mercenary \<longrightarrow> opposedAsSuch servile"
    "\<forall> k. opposedAsSuch k \<longrightarrow> disordered k"
  shows "disordered servile"
  using assms by blast

lemma the_glosses_common_attribution_to_the_spirit_rules_out_an_intrinsic_evil_of_the_attributed_fear:
  fixes fromSpirit intrinsicallyEvil :: "'f \<Rightarrow> bool"
    and servile chaste :: "'f"
  assumes "fromSpirit servile \<and> fromSpirit chaste"
    "\<forall> f. fromSpirit f \<longrightarrow> \<not> intrinsicallyEvil f"
  shows "\<not> intrinsicallyEvil servile \<and> \<not> intrinsicallyEvil chaste"
  using assms by blast

lemma acting_only_to_avoid_a_penalty_is_a_restriction_on_the_agent_described_by_the_gloss:
  fixes fearsPenalty lovesJustice actedFromFearAlone :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "fearsPenalty act"
    "lovesJustice act"
    "\<forall> a. actedFromFearAlone a \<longrightarrow> \<not> lovesJustice a"
  shows "\<not> (\<forall> a. fearsPenalty a \<longrightarrow> actedFromFearAlone a)"
  using assms by blast

lemma pride_explains_the_refusal_of_justice_without_becoming_the_necessary_origin_of_fearing_penalty:
  fixes fearsPenalty acceptsJusticeByLove refusesJustice :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "fearsPenalty person"
    "acceptsJusticeByLove person"
    "\<forall> p. acceptsJusticeByLove p \<longrightarrow> \<not> refusesJustice p"
  shows "\<not> (\<forall> p. fearsPenalty p \<longrightarrow> refusesJustice p)"
  using assms by blast

lemma penalty_can_be_feared_without_its_being_the_chief_evil_as_mercenary_love_makes_a_temporal_good_its_end:
  fixes fearsPenalty makesPenaltyChief :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "fearsPenalty person"
    "\<not> makesPenaltyChief person"
  shows "\<not> (\<forall> p. fearsPenalty p \<longrightarrow> makesPenaltyChief p)"
  using assms by (rule one_can_avoid_a_penalty_without_treating_it_as_the_chief_evil)

end
