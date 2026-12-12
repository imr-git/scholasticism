theory The_Gift_Written_On_The_Heart_And_The_Letter_Of_The_Gospel
  imports Moral_New_Law Lombard_Oath_Obligation_And_Grace_Arguments The_Household_Release_And_The_Preservation_Of_A_Name
begin

lemma johns_purpose_for_committing_the_signs_to_writing_establishes_a_written_gospel_witness_that_can_serve_faith:
  fixes signs :: "'t"
    and written chosenForFaith belongsToGospel :: "'t \<Rightarrow> bool"
  assumes "written signs \<and> chosenForFaith signs"
    "\<forall> t. chosenForFaith t \<longrightarrow> belongsToGospel t"
  shows "(written signs \<and> belongsToGospel signs) \<and> (\<exists> t. belongsToGospel t \<and> written t)"
  using assms by blast

lemma written_witness_to_christ_prepares_faith_and_the_exhortation_to_virtue_directs_the_use_of_grace:
  fixes testimony precept :: "'t"
    and pointsToChrist callsToVirtue preparesFaith directsUse :: "'t \<Rightarrow> bool"
  assumes "pointsToChrist testimony \<and> callsToVirtue precept"
    "\<forall> t. pointsToChrist t \<longrightarrow> preparesFaith t"
    "\<forall> t. callsToVirtue t \<longrightarrow> directsUse t"
  shows "preparesFaith testimony \<and> directsUse precept"
  using assms by blast

lemma the_inscription_of_natural_law_in_romans_does_not_identify_every_inward_law_with_it_without_a_converse:
  fixes natural gospel :: "'l"
    and inward byNature :: "'l \<Rightarrow> bool"
  assumes "inward natural \<and> byNature natural"
    "inward gospel"
    "\<forall> l. inward l \<longrightarrow> byNature l"
  shows "byNature gospel \<and> byNature natural"
  using assms by blast

lemma inward_instruction_by_nature_and_inward_assistance_by_gift_need_not_be_one_source_of_knowledge_and_power:
  fixes natural gift :: "'l"
    and inherent added guides assists inward :: "'l \<Rightarrow> bool"
  assumes "inherent natural \<and> added gift"
    "\<forall> l. inherent l \<or> added l \<longrightarrow> inward l"
    "\<forall> l. inherent l \<longrightarrow> guides l \<and> \<not> added l"
    "\<forall> l. added l \<longrightarrow> guides l \<and> assists l"
  shows "(inward natural \<and> guides natural) \<and> (inward gift \<and> guides gift \<and> assists gift) \<and> natural \<noteq> gift"
  using assms by metis

lemma the_prophets_made_friends_of_god_in_wisdom_would_defeat_a_definition_of_inward_grace_exclusive_to_a_later_historical_period:
  fixes prophet :: "'p"
    and earlier wisdomIndwells laterPeriod :: "'p \<Rightarrow> bool"
  assumes "earlier prophet \<and> wisdomIndwells prophet"
    "\<forall> p. earlier p \<longrightarrow> \<not> laterPeriod p"
  shows "(wisdomIndwells prophet \<and> \<not> laterPeriod prophet) \<and> \<not> (\<forall> p. wisdomIndwells p \<longrightarrow> laterPeriod p)"
  using assms by blast

lemma an_earlier_recipient_of_grace_can_belong_to_the_new_covenant_through_implicit_faith_before_its_historical_promulgation:
  fixes earlierBeliever :: "'p"
    and prior receivesSpirit explicitFaith implicitFaith member :: "'p \<Rightarrow> bool"
  assumes "prior earlierBeliever"
    "receivesSpirit earlierBeliever"
    "\<forall> p. receivesSpirit p \<longrightarrow> explicitFaith p \<or> implicitFaith p"
    "\<forall> p. explicitFaith p \<or> implicitFaith p \<longrightarrow> member p"
    "\<not> explicitFaith earlierBeliever"
  shows "(prior earlierBeliever \<and> implicitFaith earlierBeliever \<and> member earlierBeliever) \<and> \<not> (\<forall> p. member p \<longrightarrow> \<not> prior p)"
  using assms by blast

lemma hebrews_identifies_jeremiahs_promised_covenant_and_its_inward_inscription_in_the_same_addressees:
  fixes promised evangelical :: "'c"
    and israel :: "'p"
    and addressed mind heart :: "'c \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "promised = evangelical"
    "addressed promised israel"
    "\<forall> c p. addressed c p \<longrightarrow> mind c p \<and> heart c p"
  shows "mind evangelical israel \<and> heart evangelical israel"
  using assms by metis

lemma one_law_can_contain_both_an_inward_principle_and_a_written_instruction_without_giving_the_writing_primacy:
  fixes grace teaching :: "'e"
    and confersLife preparesUse principal secondary written inward belongs :: "'e \<Rightarrow> bool"
  assumes "confersLife grace"
    "preparesUse teaching"
    "\<forall> e. confersLife e \<longrightarrow> principal e"
    "\<forall> e. preparesUse e \<longrightarrow> secondary e"
    "inward grace \<and> written teaching"
    "belongs grace \<and> belongs teaching"
    "\<forall> e. secondary e \<longrightarrow> \<not> principal e"
  shows "(belongs grace \<and> inward grace \<and> principal grace) \<and> (belongs teaching \<and> written teaching \<and> \<not> principal teaching) \<and> grace \<noteq> teaching"
proof -
  note roles = the_principal_element_of_the_new_law_is_inward[where confersLife=confersLife and preparesUse=preparesUse and principal=principal and secondary=secondary and grace=grace and teaching=teaching, OF assms(1-4)]
  from roles assms(5-7) show ?thesis by metis
qed

lemma a_hearer_who_does_not_obey_the_gospel_falsifies_universal_obedience_after_hearing_without_settling_the_power_of_inward_grace:
  fixes hearer :: "'p"
    and hears obeys justified :: "'p \<Rightarrow> bool"
  assumes "hears hearer \<and> \<not> obeys hearer"
    "\<forall> p. justified p \<longrightarrow> obeys p"
  shows "(hears hearer \<and> \<not> justified hearer) \<and> \<not> (\<forall> p. hears p \<longrightarrow> justified p)"
  using assms by blast

lemma the_disobedient_hearers_case_limits_the_sufficiency_of_outward_instruction_but_cannot_by_itself_test_the_effect_of_a_gift_he_lacks:
  fixes hearer :: "'p"
    and heard receivedGift justified :: "'p \<Rightarrow> bool"
  assumes "heard hearer \<and> \<not> receivedGift hearer"
    "\<not> justified hearer"
  shows "\<not> (\<forall> p. heard p \<longrightarrow> justified p) \<and> (receivedGift hearer \<longrightarrow> justified hearer)"
  using assms by blast

lemma greater_liability_for_despite_after_a_greater_gift_does_not_itself_establish_absence_of_that_gift:
  fixes former later :: "'c"
    and greaterLiability :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and helps :: "'c \<Rightarrow> bool"
  assumes "greaterLiability later former"
    "\<forall> c d. greaterLiability c d \<longrightarrow> \<not> helps c"
  shows "\<not> helps later"
  using assms by blast

lemma sufficient_aid_against_falling_and_confirmation_that_makes_a_fall_impossible_are_different_conditions:
  fixes wayfarer :: "'p"
    and receivesAid falls confirmed hasReasonForGratitude :: "'p \<Rightarrow> bool"
  assumes "receivesAid wayfarer \<and> falls wayfarer"
    "\<forall> p. confirmed p \<longrightarrow> \<not> falls p"
    "\<forall> p. receivesAid p \<longrightarrow> hasReasonForGratitude p"
  shows "(receivesAid wayfarer \<and> \<not> confirmed wayfarer \<and> hasReasonForGratitude wayfarer) \<and> \<not> (\<forall> p. receivesAid p \<longrightarrow> \<not> falls p)"
  using assms by blast

lemma one_divine_giver_entails_identical_justifying_effects_for_two_laws_only_if_the_mode_of_giving_is_irrelevant:
  fixes old newLaw :: "'l"
    and god :: "'d"
    and giver :: "'l \<Rightarrow> 'd"
    and justifies :: "'l \<Rightarrow> bool"
  assumes "giver old = god \<and> giver newLaw = god"
    "\<forall> x y. giver x = giver y \<longrightarrow> (justifies x \<longleftrightarrow> justifies y)"
  shows "justifies old \<longleftrightarrow> justifies newLaw"
  using assms by metis

lemma the_same_god_can_give_an_outward_ministry_and_an_inward_ministry_with_different_effects:
  fixes letter gift :: "'l"
    and god :: "'d"
    and giver :: "'l \<Rightarrow> 'd"
    and writtenOnStone givesSpirit worksJustice :: "'l \<Rightarrow> bool"
  assumes "giver letter = god \<and> giver gift = god"
    "writtenOnStone letter \<and> \<not> givesSpirit letter"
    "givesSpirit gift"
    "\<forall> l. givesSpirit l \<longrightarrow> worksJustice l"
  shows "(giver letter = giver gift \<and> writtenOnStone letter) \<and> (worksJustice gift \<and> \<not> givesSpirit letter) \<and> letter \<noteq> gift"
  using assms by metis

lemma pauls_claim_about_the_gospel_as_divine_power_for_salvation_reaches_justification_through_the_order_of_salvation:
  fixes believer :: "'p"
    and hasFaith reachedBySavingPower justified :: "'p \<Rightarrow> bool"
  assumes "hasFaith believer"
    "\<forall> p. hasFaith p \<longrightarrow> reachedBySavingPower p"
    "\<forall> p. reachedBySavingPower p \<longrightarrow> justified p"
  shows "reachedBySavingPower believer \<and> justified believer"
  using assms by blast

lemma the_good_moral_prohibition_of_coveting_can_accuse_even_as_gospel_instruction_when_healing_grace_is_absent:
  fixes hearer believer :: "'p"
    and coveting :: "'r"
    and bound fulfills violates :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and grace justified :: "'p \<Rightarrow> bool"
    and good moral ceremonial evangelicalTeaching :: "'r \<Rightarrow> bool"
  assumes "good coveting"
    "bound hearer coveting"
    "\<not> grace hearer"
    "\<forall> p. fulfills p coveting \<longrightarrow> grace p"
    "\<forall> p. bound p coveting \<longrightarrow> \<not> fulfills p coveting \<longrightarrow> violates p coveting"
    "moral coveting"
    "\<forall> r. moral r \<longrightarrow> \<not> ceremonial r"
    "evangelicalTeaching coveting"
    "grace believer"
    "\<forall> p. grace p \<longrightarrow> justified p"
  shows "(evangelicalTeaching coveting \<and> good coveting \<and> violates hearer coveting \<and> \<not> ceremonial coveting) \<and> (grace believer \<and> justified believer) \<and> \<not> (\<forall> p r. bound p r \<longrightarrow> evangelicalTeaching r \<longrightarrow> grace p)"
proof -
  note letter = the_law_against_coveting_is_a_moral_instance_of_the_killing_letter_even_without_a_ceremonial_command[where hearer=hearer and coveting=coveting and bound=bound and fulfills=fulfills and violates=violates and grace=grace and good=good and moral=moral and ceremonial=ceremonial, OF assms(1-7)]
  from letter assms(2,3,7-10) show ?thesis by blast
qed

end
