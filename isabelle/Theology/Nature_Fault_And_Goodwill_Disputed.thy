theory Nature_Fault_And_Goodwill_Disputed
  imports Shared_Goods_And_Recipients_Disputed
begin

lemma pauls_words_would_exclude_love_of_the_body_if_they_rejected_its_nature_rather_than_its_present_condition:
  fixes refusesBodilyNature lovesBody :: "'b \<Rightarrow> bool"
    and ownBody :: "'b"
  assumes "refusesBodilyNature ownBody"
    "\<forall> b. refusesBodilyNature b \<longrightarrow> \<not> lovesBody b"
  shows "\<not> lovesBody ownBody"
  using assms by blast

lemma the_inability_of_a_body_itself_to_know_and_love_god_excludes_it_only_under_a_direct_participation_test:
  fixes directDivineEnjoyment charitablyLoved :: "'b \<Rightarrow> bool"
    and body :: "'b"
  assumes "\<not> directDivineEnjoyment body"
    "\<forall> b. charitablyLoved b \<longrightarrow> directDivineEnjoyment b"
  shows "\<not> charitablyLoved body"
  using assms by blast

lemma the_reciprocity_objection_would_apply_to_love_of_the_body_only_if_the_body_were_a_second_person:
  fixes returnsCharity charitablyLoved :: "'b \<Rightarrow> bool"
    and body :: "'b"
  assumes "\<not> returnsCharity body"
    "\<forall> b. charitablyLoved b \<longrightarrow> returnsCharity b"
  shows "\<not> charitablyLoved body"
  using assms by blast

lemma augustines_fourfold_enumeration_places_ones_own_body_among_what_should_be_loved:
  fixes onAugustinianList dueLove :: "'o \<Rightarrow> bool"
    and body :: "'o"
  assumes "onAugustinianList body"
    "\<forall> x. onAugustinianList x \<longrightarrow> dueLove x"
  shows "dueLove body"
  using assms by blast

lemma wishing_the_body_free_of_corruption_can_express_love_of_its_nature:
  fixes createdForGood obstructed seeksHealing lovesCreatedBody :: "'b \<Rightarrow> bool"
    and body :: "'b"
  assumes "createdForGood body"
    "obstructed body"
    "\<forall> b. createdForGood b \<longrightarrow> lovesCreatedBody b"
    "\<forall> b. lovesCreatedBody b \<longrightarrow> obstructed b \<longrightarrow> seeksHealing b"
  shows "lovesCreatedBody body \<and> seeksHealing body"
  using assms by (rule loving_the_body_can_include_willing_its_healing)

lemma bodily_participation_in_beatitude_can_be_consequent_on_the_souls_fruition:
  fixes enjoysGod :: "'p \<Rightarrow> bool"
    and bodyOf :: "'p \<Rightarrow> 'b"
    and sharesInIncorruption directlyKnowsGod :: "'b \<Rightarrow> bool"
    and person :: "'p"
  assumes "enjoysGod person"
    "\<forall> p. enjoysGod p \<longrightarrow> sharesInIncorruption (bodyOf p)"
    "\<not> directlyKnowsGod (bodyOf person)"
  shows "\<exists> b. sharesInIncorruption b \<and> \<not> directlyKnowsGod b"
  using assms by blast

lemma one_persons_concern_for_their_body_is_distinct_from_two_persons_reciprocating_goodwill:
  fixes caresFor :: "'p \<Rightarrow> 'b \<Rightarrow> bool"
    and bodyOf :: "'p \<Rightarrow> 'b"
    and person :: "'p"
    and reciprocatesAsPerson :: "'b \<Rightarrow> bool"
  assumes "caresFor person (bodyOf person)"
    "\<not> reciprocatesAsPerson (bodyOf person)"
  shows "\<not> (\<forall> p b. caresFor p b \<longrightarrow> reciprocatesAsPerson b)"
  using assms by blast

lemma the_objection_from_the_psalm_requires_reading_disapproval_of_wickedness_as_unqualified_hatred_of_the_person:
  fixes hasCharity censuresWicked describedAsHatingPersons :: "'p \<Rightarrow> bool"
    and david :: "'p"
  assumes "hasCharity david"
    "censuresWicked david"
    "\<forall> p. censuresWicked p \<longrightarrow> describedAsHatingPersons p"
  shows "\<exists> p. hasCharity p \<and> describedAsHatingPersons p"
  using assms by blast

lemma the_inference_from_a_penal_action_to_absence_of_love_needs_a_rule_about_what_that_action_expresses:
  fixes appearsHostile manifestsAbsenceOfLove :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "appearsHostile act"
    "\<forall> a. appearsHostile a \<longrightarrow> manifestsAbsenceOfLove a"
  shows "manifestsAbsenceOfLove act"
  using assms by blast

lemma the_imprecatory_objection_requires_the_psalm_to_express_a_wish_for_the_persons_evil:
  fixes wishesEvil expressesFriendship :: "'u \<Rightarrow> bool"
    and utterance :: "'u"
  assumes "wishesEvil utterance"
    "\<forall> u. expressesFriendship u \<longrightarrow> \<not> wishesEvil u"
  shows "\<not> expressesFriendship utterance"
  using assms by blast

lemma requiring_agreement_with_every_present_wish_would_exclude_love_of_someone_whose_wish_is_wrong:
  fixes lovesPerson :: "'p \<Rightarrow> bool"
    and consentsTo :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
    and wrongAim :: "'g"
  assumes "\<not> consentsTo person wrongAim"
    "\<forall> p. lovesPerson p \<longrightarrow> consentsTo p wrongAim"
  shows "\<not> lovesPerson person"
  using assms by blast

lemma the_objection_from_separation_requires_unrestricted_company_as_a_necessary_condition_of_love:
  fixes loved maintainsCompany :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> maintainsCompany person"
    "\<forall> p. loved p \<longrightarrow> maintainsCompany p"
  shows "\<not> loved person"
  using assms by blast

lemma augustines_universal_neighbor_rule_includes_a_person_whose_wrongdoing_does_not_remove_their_human_nature:
  fixes human neighbor owedCharitableLove :: "'p \<Rightarrow> bool"
    and wrongdoer :: "'p"
  assumes "human wrongdoer"
    "\<forall> p. human p \<longrightarrow> neighbor p"
    "\<forall> p. neighbor p \<longrightarrow> owedCharitableLove p"
  shows "owedCharitableLove wrongdoer"
  using assms by blast

lemma opposing_a_fault_that_harms_someone_can_follow_from_willing_that_persons_good:
  fixes capable willsBeatitude :: "'p \<Rightarrow> bool"
    and impedes opposes :: "'f \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
    and fault :: "'f"
  assumes "capable person"
    "impedes fault person"
    "\<forall> p. capable p \<longrightarrow> willsBeatitude p"
    "\<forall> f p. impedes f p \<longrightarrow> willsBeatitude p \<longrightarrow> opposes f p"
  shows "willsBeatitude person \<and> opposes fault person"
  using assms by (rule a_persons_capacity_for_beatitude_and_the_fault_have_distinct_objects)

lemma the_hoped_for_recovery_of_a_friend_gives_a_reason_to_offer_help_toward_virtue:
  fixes friend mayRecoverVirtue owedRestorativeHelp :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "friend person"
    "mayRecoverVirtue person"
    "\<forall> p. friend p \<longrightarrow> mayRecoverVirtue p \<longrightarrow> owedRestorativeHelp p"
  shows "owedRestorativeHelp person"
  using assms by blast

lemma prediction_and_wishing_to_remove_a_fault_are_readings_distinct_from_wishing_to_harm_the_person:
  fixes imprecatoryText predictsOutcome willsPersonalHarm :: "'u \<Rightarrow> bool"
    and saying :: "'u"
  assumes "imprecatoryText saying"
    "predictsOutcome saying"
    "\<not> willsPersonalHarm saying"
  shows "predictsOutcome saying \<and> \<not> (\<forall> u. imprecatoryText u \<longrightarrow> willsPersonalHarm u)"
  using assms by blast

lemma love_can_seek_a_change_in_a_friends_aim_instead_of_endorsing_its_present_object:
  fixes seeksFriendsReform endorsesCurrentWish :: "'p \<Rightarrow> bool"
    and friend :: "'p"
  assumes "seeksFriendsReform friend"
    "\<not> endorsesCurrentWish friend"
  shows "\<not> (\<forall> p. seeksFriendsReform p \<longrightarrow> endorsesCurrentWish p)"
  using assms by blast

lemma the_meal_in_matthew_can_be_shared_without_consent_to_the_wrong_in_question:
  fixes sharesMeal consentsToFault :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and host guest :: "'p"
  assumes "sharesMeal host guest"
    "\<not> consentsToFault host guest"
  shows "\<not> (\<forall> p q. sharesMeal p q \<longrightarrow> consentsToFault p q)"
  using assms by blast

lemma augustines_account_of_babylon_concerns_a_form_of_self_love_capable_of_motivating_fault:
  fixes selfPreferred contemptForGod :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "contemptForGod person"
    "\<forall> p. contemptForGod p \<longrightarrow> selfPreferred p"
  shows "\<exists> p. selfPreferred p \<and> contemptForGod p"
  using assms by blast

lemma retention_of_nature_preserves_the_natural_desire_for_ones_own_good:
  fixes human naturallySeeksPreservation :: "'p \<Rightarrow> bool"
    and wrongdoer :: "'p"
  assumes "human wrongdoer"
    "\<forall> p. human p \<longrightarrow> naturallySeeksPreservation p"
  shows "naturallySeeksPreservation wrongdoer"
  using assms by blast

lemma the_mistaken_appraisal_of_oneself_as_good_can_motivate_an_apparent_self_love:
  fixes takesSelfAsGood lovesApparentGood :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "takesSelfAsGood person"
    "\<forall> p. takesSelfAsGood p \<longrightarrow> lovesApparentGood p"
  shows "lovesApparentGood person"
  using assms by blast

lemma the_psalm_connects_love_of_iniquity_with_opposition_to_the_good_of_ones_soul:
  fixes delightsInIniquity actsAgainstOwnSoul :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "delightsInIniquity person"
    "\<forall> p. delightsInIniquity p \<longrightarrow> actsAgainstOwnSoul p"
  shows "actsAgainstOwnSoul person"
  using assms by blast

lemma preferring_an_exterior_good_to_divine_good_specifies_the_self_love_censured_in_the_city_of_god:
  fixes choosesExteriorOverDivine censuredSelfLove :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "choosesExteriorOverDivine person"
    "\<forall> p. choosesExteriorOverDivine p \<longrightarrow> censuredSelfLove p"
  shows "\<exists> p. choosesExteriorOverDivine p \<and> censuredSelfLove p"
  using assms by blast

lemma the_survival_of_a_natural_appetite_is_compatible_with_disorder_in_its_exercise:
  fixes seeksPreservation ordersDesireWell :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "seeksPreservation person"
    "\<not> ordersDesireWell person"
  shows "\<not> (\<forall> p. seeksPreservation p \<longrightarrow> ordersDesireWell p)"
  using assms by blast

lemma a_favorable_appraisal_of_oneself_does_not_establish_genuine_self_love_if_ones_inward_good_is_damaged:
  fixes seeksApparentGood damagesInnerGood trulyLovesSelf :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "seeksApparentGood person"
    "damagesInnerGood person"
    "\<forall> p. trulyLovesSelf p \<longrightarrow> \<not> damagesInnerGood p"
  shows "seeksApparentGood person \<and> \<not> trulyLovesSelf person"
  using assms by (rule misidentifying_ones_chief_good_can_undermine_true_self_love)

lemma augustines_rarity_observation_would_exclude_a_universal_duty_only_if_it_concerned_the_same_form_of_enemy_love:
  fixes pardoned hasCharity showsExtraordinaryEnemyLove :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "pardoned person"
    "\<forall> p. pardoned p \<longrightarrow> hasCharity p"
    "\<not> showsExtraordinaryEnemyLove person"
  shows "\<not> (\<forall> p. hasCharity p \<longrightarrow> showsExtraordinaryEnemyLove p)"
  using assms by blast

lemma natural_aversion_to_a_contrary_excludes_enemy_love_only_if_hostility_exhausts_the_persons_relevant_description:
  fixes hostile avoidedAsHostile whollyUnlovable :: "'p \<Rightarrow> bool"
    and enemy :: "'p"
  assumes "hostile enemy"
    "\<forall> p. hostile p \<longrightarrow> avoidedAsHostile p"
    "\<forall> p. avoidedAsHostile p \<longrightarrow> whollyUnlovable p"
  shows "whollyUnlovable enemy"
  using assms by blast

lemma joabs_reproach_concerns_a_reading_of_loving_enemies_that_treats_enmity_itself_as_a_good:
  fixes lovesEnmity wrong :: "'a \<Rightarrow> bool"
    and reproachedAct :: "'a"
  assumes "lovesEnmity reproachedAct"
    "\<forall> a. lovesEnmity a \<longrightarrow> wrong a"
  shows "wrong reproachedAct"
  using assms by blast

lemma matthews_command_includes_a_person_who_remains_an_enemy_in_the_group_to_be_loved:
  fixes enemy owedLove :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "enemy person"
    "\<forall> p. enemy p \<longrightarrow> owedLove p"
  shows "\<exists> p. enemy p \<and> owedLove p"
  using assms by blast

lemma the_collective_scope_of_neighbor_love_can_include_an_enemy_before_any_exceptional_personal_favor:
  fixes neighbor enemy lovesUnderGeneralCharity :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "enemy person"
    "neighbor person"
    "\<forall> p. neighbor p \<longrightarrow> lovesUnderGeneralCharity p"
  shows "\<exists> p. enemy p \<and> lovesUnderGeneralCharity p"
  using assms by (rule an_enemy_still_falls_under_general_neighbor_love)

lemma a_person_can_be_a_natural_neighbor_and_an_enemy_under_distinct_descriptions:
  fixes hostile capableOfBeatitude owedLove :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hostile person"
    "capableOfBeatitude person"
    "\<forall> p. capableOfBeatitude p \<longrightarrow> owedLove p"
  shows "\<exists> p. hostile p \<and> owedLove p"
  using assms by blast

lemma loving_someone_who_is_an_enemy_does_not_require_loving_the_enmity:
  fixes lovesPerson approvesHostility :: "'p \<Rightarrow> bool"
    and enemy :: "'p"
  assumes "lovesPerson enemy"
    "\<not> approvesHostility enemy"
  shows "\<not> (\<forall> p. lovesPerson p \<longrightarrow> approvesHostility p)"
  using assms by blast

end
