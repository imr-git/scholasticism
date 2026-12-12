theory The_Good_Of_The_Precept_Its_Ministers_And_The_People_Of_The_Promise
  imports Lombard_Oath_Obligation_And_Grace_Arguments Moses_David_Samuel_And_The_Stages_Of_Revelation_Disputed Public_Obligation_The_Conscience_Of_The_Ruler_And_Equitable_Judgment The_Promise_To_Abraham_The_Scope_Of_The_Law_And_Its_Time
begin

lemma a_rite_showing_an_existing_fault_need_not_cause_that_fault_or_itself_confer_the_cleanliness_that_it_signifies:
  fixes worshipper :: "'p"
    and alreadyAtFault offering reveals firstCausedByRite cleansed :: "'p \<Rightarrow> bool"
  assumes "alreadyAtFault worshipper"
    "offering worshipper"
    "\<forall> p. alreadyAtFault p \<longrightarrow> offering p \<longrightarrow> reveals p"
    "\<forall> p. alreadyAtFault p \<longrightarrow> \<not> firstCausedByRite p"
    "\<not> cleansed worshipper"
  shows "(reveals worshipper \<and> \<not> firstCausedByRite worshipper \<and> \<not> cleansed worshipper) \<and> \<not> (\<forall> p. reveals p \<longrightarrow> cleansed p)"
  using assms by blast

lemma pauls_prohibition_of_coveting_gives_an_instance_of_a_good_moral_command_taken_as_an_occasion_of_transgression_without_the_command_being_the_efficient_cause:
  fixes hearer :: "'p"
    and coveting :: "'c"
    and bound fulfills violates :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and grace :: "'p \<Rightarrow> bool"
    and good moral ceremonial occasion efficient :: "'c \<Rightarrow> bool"
  assumes "good coveting"
    "bound hearer coveting"
    "\<not> grace hearer"
    "\<forall> p. fulfills p coveting \<longrightarrow> grace p"
    "\<forall> p. bound p coveting \<longrightarrow> \<not> fulfills p coveting \<longrightarrow> violates p coveting"
    "moral coveting"
    "\<forall> c. moral c \<longrightarrow> \<not> ceremonial c"
    "\<forall> c. violates hearer c \<longrightarrow> occasion c"
    "\<not> efficient coveting"
  shows "(good coveting \<and> moral coveting \<and> occasion coveting \<and> \<not> efficient coveting) \<and> \<not> (\<forall> c. good c \<longrightarrow> violates hearer c \<longrightarrow> ceremonial c) \<and> \<not> (\<forall> c. occasion c \<longrightarrow> efficient c)"
proof -
 note h = the_law_against_coveting_is_a_moral_instance_of_the_killing_letter_even_without_a_ceremonial_command[where hearer=hearer and coveting=coveting and bound=bound and fulfills=fulfills and violates=violates and grace=grace and good=good and moral=moral and ceremonial=ceremonial, OF assms(1-7)]
 from h assms(8-9) show ?thesis by blast
qed

lemma a_remedy_that_helps_the_sick_person_toward_recovery_can_be_good_in_its_contribution_before_it_is_sufficient_to_cure:
  fixes supportive curative :: "'r"
    and helps sufficient good :: "'r \<Rightarrow> bool"
  assumes "helps supportive \<and> helps curative"
    "\<not> sufficient supportive \<and> sufficient curative"
    "\<forall> r. helps r \<longrightarrow> good r"
  shows "(good supportive \<and> \<not> sufficient supportive \<and> good curative \<and> sufficient curative) \<and> \<not> (\<forall> r. good r \<longrightarrow> sufficient r)"
  using assms by blast

lemma peters_shared_reliance_on_grace_in_acts_does_not_require_putting_the_same_legal_yoke_on_the_gentile_disciples:
  fixes hearers gentiles :: "'g"
    and receivesGrace saved bearsYoke :: "'g \<Rightarrow> bool"
  assumes "receivesGrace hearers \<and> receivesGrace gentiles"
    "\<forall> g. receivesGrace g \<longrightarrow> saved g"
    "\<not> bearsYoke gentiles"
  shows "(saved hearers \<and> saved gentiles \<and> \<not> bearsYoke gentiles) \<and> \<not> (\<forall> g. saved g \<longrightarrow> bearsYoke g)"
  using assms by blast

lemma the_tradition_excusing_the_withholding_of_parental_support_cannot_displace_the_precept_jesus_identifies_as_divine_in_the_mosaic_law:
  fixes speaker :: "'p"
    and precept :: "'r"
    and invokesGift supportsParent honorsParent followsTradition :: "'p \<Rightarrow> bool"
    and inMosaic calledDivine fromGod :: "'r \<Rightarrow> bool"
  assumes "invokesGift speaker \<and> followsTradition speaker"
    "\<forall> p. invokesGift p \<longrightarrow> followsTradition p \<longrightarrow> \<not> supportsParent p"
    "\<forall> p. honorsParent p \<longrightarrow> supportsParent p"
    "inMosaic precept"
    "calledDivine precept"
    "\<forall> r. calledDivine r \<longrightarrow> fromGod r"
  shows "(followsTradition speaker \<and> \<not> honorsParent speaker) \<and> (\<exists> r. inMosaic r \<and> fromGod r) \<and> \<not> (\<forall> r. inMosaic r \<longrightarrow> \<not> fromGod r)"
proof -
 note h = the_tradition_in_matthew_cannot_release_the_speaker_from_honoring_a_parent_if_its_proclaimed_gift_blocks_the_support_owed[where speaker=speaker and invokesGift=invokesGift and supportsParent=supportsParent and honorsParent=honorsParent and followsTradition=followsTradition, OF assms(1-3)]
 note d = christs_identification_of_honoring_ones_parents_as_gods_command_supplies_an_instance_of_divine_legislation_in_the_mosaic_text[where honor=precept and mosaic=inMosaic and calledDivine=calledDivine and fromGod=fromGod, OF assms(4-6)]
 from h d show ?thesis by blast
qed

lemma testimony_about_the_coming_christ_and_instruction_in_the_worship_of_one_god_are_distinct_ways_a_law_can_prepare_its_hearers:
  fixes law practice :: "'i"
    and bearsWitness formsWorship prepares :: "'i \<Rightarrow> bool"
  assumes "bearsWitness law \<and> formsWorship law"
    "formsWorship practice \<and> \<not> bearsWitness practice"
    "\<forall> i. bearsWitness i \<or> formsWorship i \<longrightarrow> prepares i"
  shows "(bearsWitness law \<and> formsWorship law \<and> prepares law) \<and> (prepares practice \<and> \<not> bearsWitness practice) \<and> \<not> (\<forall> i. prepares i \<longrightarrow> bearsWitness i)"
  using assms by blast

lemma the_better_hope_in_hebrews_can_replace_an_earlier_priestly_order_without_making_its_preparatory_work_bad_at_the_earlier_time:
  fixes early late :: "'t"
    and appointed prepares stillNeeded :: "'t \<Rightarrow> bool"
  assumes "appointed early \<and> prepares early"
    "stillNeeded early \<and> \<not> stillNeeded late"
    "\<forall> t. appointed t \<longrightarrow> stillNeeded t"
  shows "(appointed early \<and> prepares early \<and> \<not> appointed late) \<and> \<not> (\<forall> t u. appointed t \<longrightarrow> appointed u)"
  using assms by blast

lemma the_shipbuilders_assembly_and_the_helpers_preparation_can_be_distinct_acts_ordered_to_a_single_finished_ship:
  fixes builder assistant :: "'a"
    and preparation assembly :: "'w"
    and performs :: "'a \<Rightarrow> 'w \<Rightarrow> bool"
    and contributes :: "'w \<Rightarrow> bool"
  assumes "performs builder assembly \<and> performs assistant preparation"
    "\<not> performs assistant assembly"
    "contributes assembly \<and> contributes preparation"
  shows "(contributes preparation \<and> contributes assembly \<and> builder \<noteq> assistant) \<and> preparation \<noteq> assembly \<and> \<not> (\<forall> a w. performs a w \<longrightarrow> contributes w \<longrightarrow> performs a assembly)"
  using assms by blast

lemma mosess_request_to_see_the_glory_at_one_encounter_is_consistent_with_an_exceptional_vision_on_another_occasion:
  fixes sees desires :: "'t \<Rightarrow> bool"
    and permanent :: "bool"
    and exceptional conversation :: "'t"
  assumes "sees exceptional"
    "desires conversation \<and> \<not> sees conversation"
    "permanent \<longrightarrow> (\<forall> t. sees t)"
  shows "(desires conversation \<and> \<not> sees conversation \<and> (\<exists> t. sees t)) \<and> \<not> permanent \<and> conversation \<noteq> exceptional"
proof -
 have no: "\<not> sees conversation" using assms(2) by blast
 note h = an_episode_of_vision_in_moses_does_not_establish_his_permanent_enjoyment_of_it[where sees=sees and permanent=permanent and mountain=exceptional and later=conversation, OF assms(1) no assms(3)]
 from h assms(1-2) show ?thesis by metis
qed

lemma three_wordings_for_the_restoration_of_israel_in_isaiah_preserve_the_promise_of_light_to_the_nations_without_stating_identical_legal_observances:
  fixes latin variant greek :: "'w"
    and israel other :: "'p"
    and promisesLight :: "'w \<Rightarrow> 'p \<Rightarrow> bool"
    and receivesObservance :: "'p \<Rightarrow> bool"
  assumes "\<forall> w p. promisesLight w p"
    "receivesObservance israel \<and> \<not> receivesObservance other"
  shows "(promisesLight latin other \<and> promisesLight variant other \<and> promisesLight greek other) \<and> \<not> (\<forall> w p. promisesLight w p \<longrightarrow> receivesObservance p) \<and> israel \<noteq> other"
  using assms by blast

lemma fulfillment_of_an_earlier_promise_and_the_gift_of_land_can_agree_with_the_explicit_denial_that_the_recipients_righteousness_earned_that_gift:
  fixes israel :: "'p"
    and sworn granted earned faithful :: "'p \<Rightarrow> bool"
  assumes "sworn israel"
    "\<forall> p. sworn p \<longrightarrow> granted p"
    "\<not> earned israel"
    "\<not> faithful israel"
  shows "(granted israel \<and> \<not> earned israel \<and> \<not> faithful israel) \<and> \<not> (\<forall> p. granted p \<longrightarrow> earned p \<or> faithful p)"
  using assms by blast

lemma augustines_only_teacher_of_letters_can_teach_every_actual_pupil_in_a_city_without_teaching_every_resident_of_that_city:
  fixes pupil nonlearner :: "'p"
    and learns taughtHere resident :: "'p \<Rightarrow> bool"
  assumes "resident pupil \<and> resident nonlearner"
    "learns pupil \<and> \<not> learns nonlearner"
    "\<forall> p. resident p \<longrightarrow> (taughtHere p \<longleftrightarrow> learns p)"
  shows "(taughtHere pupil \<and> \<not> taughtHere nonlearner) \<and> (\<forall> p. resident p \<longrightarrow> learns p \<longrightarrow> taughtHere p) \<and> \<not> (\<forall> p. resident p \<longrightarrow> taughtHere p)"
  using assms by blast

lemma the_rule_for_native_and_admitted_resident_at_passover_gives_equal_conditions_after_admission_without_making_admission_unconditional:
  fixes native admitted outsider :: "'p"
    and inside eligible celebrates :: "'p \<Rightarrow> bool"
  assumes "inside native \<and> inside admitted \<and> \<not> inside outsider"
    "\<forall> p. inside p \<longrightarrow> (celebrates p \<longleftrightarrow> eligible p)"
    "eligible native \<and> eligible admitted"
    "\<forall> p. celebrates p \<longrightarrow> inside p"
  shows "(celebrates native \<and> celebrates admitted \<and> \<not> celebrates outsider) \<and> \<not> (\<forall> p. celebrates p)"
  using assms by blast

lemma melchizedeks_priesthood_and_his_leading_others_to_god_distinguish_personal_conversion_from_angelic_guidance_exclusive_to_israel:
  fixes priest :: "'p"
    and worships servesAsPriest guides belongsToIsrael :: "'p \<Rightarrow> bool"
  assumes "worships priest"
    "servesAsPriest priest"
    "\<forall> p. servesAsPriest p \<longrightarrow> guides p"
    "\<not> belongsToIsrael priest"
  shows "(worships priest \<and> guides priest \<and> \<not> belongsToIsrael priest) \<and> \<not> (\<forall> p. guides p \<longrightarrow> belongsToIsrael p)"
  using assms by blast

lemma the_first_fruits_profession_confesses_entry_into_a_promised_land_and_need_not_be_required_of_every_person_bound_by_natural_law:
  fixes offerer other :: "'p"
    and natural owesProfession entersLand presentsFirstFruits :: "'p \<Rightarrow> bool"
  assumes "natural offerer \<and> natural other"
    "entersLand offerer \<and> presentsFirstFruits offerer"
    "\<not> entersLand other"
    "\<forall> p. owesProfession p \<longleftrightarrow> entersLand p \<and> presentsFirstFruits p"
  shows "(owesProfession offerer \<and> natural other \<and> \<not> owesProfession other) \<and> \<not> (\<forall> p. natural p \<longrightarrow> owesProfession p)"
  using assms by blast

lemma the_later_giving_of_the_law_does_not_cancel_the_earlier_promise_it_is_ordered_to_serve_in_galatians:
  fixes experience law seed :: "'t"
    and precedes :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and promiseYear lawYear :: "nat"
    and confirmed abrogated :: "bool"
  assumes "precedes experience law"
    "precedes law seed"
    "\<forall> x y z. precedes x y \<longrightarrow> precedes y z \<longrightarrow> precedes x z"
    "\<forall> x. \<not> precedes x x"
    "lawYear = promiseYear + 430"
    "confirmed"
    "confirmed \<longrightarrow> \<not> abrogated"
  shows "(precedes experience seed \<and> law \<noteq> seed) \<and> (promiseYear < lawYear \<and> \<not> abrogated)"
proof -
 note h = the_gloss_on_galatians_places_the_written_law_after_the_experience_of_natural_weakness_and_before_the_promised_seed[where experience=experience and law=law and seed=seed and precedes=precedes, OF assms(1-4)]
 have t: "promiseYear < lawYear" using assms(5) by arith
 from h t assms(6-7) show ?thesis by blast
qed

lemma establishing_that_a_written_law_should_come_between_nature_and_grace_leaves_the_exact_time_of_moses_to_an_additional_premise:
  fixes one another :: "'t"
    and between freePeople :: "'t \<Rightarrow> bool"
  assumes "between one \<and> between another"
    "freePeople one \<and> \<not> freePeople another"
  shows "((between one \<and> freePeople one) \<and> between another \<and> \<not> freePeople another) \<and> one \<noteq> another \<and> \<not> (\<forall> t. between t \<longrightarrow> freePeople t)"
  using assms by blast

lemma a_covenantal_sign_of_prior_faith_can_mark_a_people_more_widely_than_the_familial_line_in_which_christ_is_to_be_born:
  fixes ancestor kinsman :: "'p"
    and marked inLine receivesLaw :: "'p \<Rightarrow> bool"
  assumes "marked ancestor \<and> marked kinsman"
    "inLine ancestor \<and> \<not> inLine kinsman"
    "\<forall> p. marked p \<longrightarrow> receivesLaw p"
  shows "(receivesLaw ancestor \<and> receivesLaw kinsman \<and> \<not> inLine kinsman) \<and> \<not> (\<forall> p. receivesLaw p \<longrightarrow> inLine p)"
  using assms by blast

lemma a_prohibition_can_add_a_ground_of_guilt_even_when_the_strength_of_the_desire_remains_the_same_on_the_two_occasions:
  fixes priorGravity increase desireEarly desireLate :: "nat"
  assumes "0 < increase"
    "desireEarly = desireLate"
  shows "(priorGravity < priorGravity + increase \<and> desireEarly = desireLate) \<and> \<not> (priorGravity < priorGravity + increase \<longrightarrow> desireEarly < desireLate)"
  using assms by arith

lemma the_psalms_joint_reference_to_humans_and_animals_supplies_a_common_bodily_benefit_without_assigning_both_the_special_observances_of_the_law:
  fixes human animal :: "'b"
    and bodilyAid chargedWithRites :: "'b \<Rightarrow> bool"
  assumes "bodilyAid human \<and> bodilyAid animal"
    "chargedWithRites human \<and> \<not> chargedWithRites animal"
  shows "(bodilyAid human \<and> bodilyAid animal \<and> \<not> chargedWithRites animal) \<and> \<not> (\<forall> b. bodilyAid b \<longrightarrow> chargedWithRites b) \<and> human \<noteq> animal"
  using assms by blast

lemma davids_own_anointing_and_the_promise_of_an_anointed_descendant_are_distinct_referents_in_the_witnesses_to_the_last_words_of_david:
  fixes david descendant other :: "'p"
    and anointed promised receivesLaw inDavidicLine :: "'p \<Rightarrow> bool"
  assumes "anointed david"
    "promised descendant \<and> inDavidicLine descendant"
    "receivesLaw other \<and> \<not> inDavidicLine other"
  shows "(anointed david \<and> promised descendant \<and> receivesLaw other) \<and> \<not> (\<forall> p. receivesLaw p \<longrightarrow> inDavidicLine p) \<and> descendant \<noteq> other"
  using assms by blast

end
