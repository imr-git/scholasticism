theory Lombard_Two_Wills_And_Merit_Arguments
  imports Lombard_Passibility_And_Four_States_Arguments
begin

lemma the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will:
  fixes passion :: "'event"
    and recoils accepts rebels :: "'event \<Rightarrow> bool"
  assumes affect: "recoils passion"
    and reason: "accepts passion"
    and opposition: "\<forall>e. rebels e \<longrightarrow> \<not> accepts e"
  shows "(recoils passion \<and> \<not> rebels passion) \<and> \<not> (\<forall>e. recoils e \<longrightarrow> rebels e)"
  using assms by metis

lemma a_request_that_is_not_granted_can_fulfill_the_intended_work_of_instruction:
  fixes cup :: "'prayer"
    and granted teaches fulfillsPurpose :: "'prayer \<Rightarrow> bool"
  assumes unchanged: "\<not> granted cup"
    and model: "teaches cup"
    and endOfExample: "\<forall>p. teaches p \<longrightarrow> fulfillsPurpose p"
  shows "fulfillsPurpose cup \<and> \<not> (\<forall>p. fulfillsPurpose p \<longrightarrow> granted p)"
  using assms by metis

lemma a_greater_number_of_meritorious_acts_does_not_require_a_greater_degree_of_charity:
  fixes conception passion :: "'stage"
    and number degree :: "'stage \<Rightarrow> nat"
  assumes more: "number conception < number passion"
    and full: "degree conception = degree passion"
  shows "number conception < number passion \<and> \<not> (\<forall>a b. number a < number b \<longrightarrow> degree a < degree b)"
  using assms by (metis less_irrefl)

lemma public_manifestation_of_the_divine_name_can_be_merited_without_meriting_filiation:
  fixes before after :: "'time"
    and isSon publiclyKnown :: "'time \<Rightarrow> bool"
  assumes eternal: "\<forall>t. isSon t"
    and hidden: "\<not> publiclyKnown before"
    and revealed: "publiclyKnown after"
  shows "(isSon before \<and> \<not> publiclyKnown before) \<and> (isSon after \<and> publiclyKnown after) \<and> \<not> (\<forall>t. isSon t \<longrightarrow> publiclyKnown t)"
  using assms by metis

lemma the_unique_sufficient_offering_within_a_decree_is_not_an_absolute_limit_on_salvation:
  fixes cross other :: "'way"
    and offering sufficient possibleSaving :: "'way \<Rightarrow> bool"
  assumes passion: "offering cross \<and> sufficient cross"
    and unique: "\<forall>w. offering w \<longrightarrow> sufficient w \<longrightarrow> w = cross"
    and alternative: "possibleSaving other"
    and otherMode: "\<not> offering other"
  shows "(\<forall>w. offering w \<longrightarrow> sufficient w \<longrightarrow> w = cross) \<and> (\<exists>w. possibleSaving w \<and> w \<noteq> cross)"
  using assms by metis

lemma speech_that_appears_to_express_doubt_need_not_signify_actual_doubt:
  fixes christ :: "'speaker"
    and appearsToDoubt trulyDoubts :: "'speaker \<Rightarrow> bool"
  assumes manner: "appearsToDoubt christ"
    and certainty: "\<not> trulyDoubts christ"
  shows "\<not> (\<forall>p. appearsToDoubt p \<longrightarrow> trulyDoubts p)"
  using assms by metis

lemma uncertainty_about_the_instant_of_impassibility_preserves_the_bound_at_resurrection:
  fixes separation resurrection onset :: "nat"
  assumes dates: "separation < resurrection"
    and candidates: "onset = separation \<or> onset = resurrection"
  shows "onset \<le> resurrection \<and> (onset < resurrection \<longleftrightarrow> onset = separation)"
  using assms by linarith

lemma the_merit_of_the_passion_can_have_both_the_mediators_exaltation_and_his_members_release_as_its_effects:
  fixes christ member :: "'person"
    and impassibility redemption :: "'good"
    and obtainsByPassion :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
  assumes humility: "obtainsByPassion christ impassibility"
    and release: "obtainsByPassion member redemption"
    and distinct: "impassibility \<noteq> redemption"
  shows "(\<exists>p q x y. obtainsByPassion p x \<and> obtainsByPassion q y \<and> x \<noteq> y) \<and> \<not> (\<forall>p q x y. obtainsByPassion p x \<longrightarrow> obtainsByPassion q y \<longrightarrow> x = y)"
  using assms by metis

lemma hilarys_reading_of_the_cup_requires_the_passion_as_a_condition_of_the_disciples_release:
  fixes petitionFulfilled deliverance drankCup :: "bool"
  assumes objectOfPetition: "petitionFulfilled \<longrightarrow> deliverance"
    and condition: "deliverance \<longrightarrow> drankCup"
  shows "(petitionFulfilled \<longrightarrow> drankCup) \<and> \<not> (deliverance \<and> \<not> drankCup)"
  using assms by metis

lemma eternal_communication_of_a_natural_name_excludes_its_first_acquisition_as_a_reward_in_time:
  fixes before reward :: "'time"
    and hasNaturalName knownUnderName :: "'time \<Rightarrow> bool"
  assumes generation: "\<forall>t. hasNaturalName t"
    and hidden: "\<not> knownUnderName before"
    and publicReward: "knownUnderName reward"
  shows "(hasNaturalName before \<and> \<not> knownUnderName before) \<and> (knownUnderName reward \<and> \<not> (\<not> hasNaturalName before \<and> hasNaturalName reward))"
  using assms by metis

lemma peters_martyrdom_and_christs_passion_exemplify_distinct_natural_and_rational_affects:
  fixes petersDeath passion :: "'event"
    and recoils accepts rebels :: "'event \<Rightarrow> bool"
  assumes peter: "recoils petersDeath \<and> accepts petersDeath"
    and christ: "recoils passion \<and> accepts passion"
    and conflict: "\<forall>e. rebels e \<longrightarrow> \<not> accepts e"
  shows "(recoils petersDeath \<and> accepts petersDeath \<and> \<not> rebels petersDeath) \<and> (recoils passion \<and> accepts passion \<and> \<not> rebels passion)"
proof -
  have p: "(recoils petersDeath \<and> \<not> rebels petersDeath) \<and> \<not> (\<forall>e. recoils e \<longrightarrow> rebels e)"
    by (rule the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will[where passion=petersDeath and recoils=recoils and accepts=accepts and rebels=rebels, OF conjunct1[OF peter] conjunct2[OF peter] conflict])
  have c: "(recoils passion \<and> \<not> rebels passion) \<and> \<not> (\<forall>e. recoils e \<longrightarrow> rebels e)"
    by (rule the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will[where passion=passion and recoils=recoils and accepts=accepts and rebels=rebels, OF conjunct1[OF christ] conjunct2[OF christ] conflict])
  show ?thesis using p c peter christ by blast
qed

lemma the_form_in_which_christ_suffers_is_the_form_in_which_he_receives_the_glory_of_resurrection:
  fixes christ :: "'person"
    and human divine :: "'nature"
    and before after :: "'time"
    and suffersIn diedIn risenIn :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and impassible :: "'nature \<Rightarrow> bool"
    and glory :: "'nature \<Rightarrow> 'time \<Rightarrow> bool"
  assumes passion: "suffersIn christ human"
    and divinity: "impassible divine"
    and integrity: "\<forall>p n. impassible n \<longrightarrow> \<not> suffersIn p n"
    and mortality: "\<forall>p n. diedIn p n \<longrightarrow> suffersIn p n"
    and restoration: "\<forall>p n. risenIn p n \<longrightarrow> diedIn p n"
    and resurrection: "risenIn christ human \<or> risenIn christ divine"
    and reward: "\<forall>n. risenIn christ n \<longrightarrow> glory n after"
    and humbled: "\<not> glory human before"
    and eternal: "\<forall>t. glory divine t"
  shows "(\<not> glory human before \<and> glory human after) \<and> (glory divine before \<and> glory divine after) \<and> (diedIn christ human \<and> \<not> risenIn christ divine) \<and> \<not> (\<forall>n. glory n after \<longrightarrow> \<not> glory n before)"
proof -
 have earlier: "(suffersIn christ human \<and> \<not> suffersIn christ divine) \<and> (risenIn christ human \<and> diedIn christ human) \<and> \<not> risenIn christ divine"
   by (rule the_human_nature_in_which_christ_dies_and_rises_is_distinguished_from_the_impassible_divinity[where christ=christ and human=human and divine=divine and suffersIn=suffersIn and diedIn=diedIn and risenIn=risenIn and impassible=impassible, OF passion divinity integrity mortality restoration resurrection])
 show ?thesis using earlier reward humbled eternal by blast
qed

lemma the_reward_of_humility_exhibits_the_natural_name_which_was_already_the_sons_before_the_passion:
  fixes before reward :: "'time"
    and hasNaturalName knownUnderName humbled exalted :: "'time \<Rightarrow> bool"
  assumes generation: "\<forall>t. hasNaturalName t"
    and hidden: "\<not> knownUnderName before"
    and obedience: "humbled before"
    and rewardRule: "humbled before \<longrightarrow> exalted reward"
    and display: "\<forall>t. exalted t \<longrightarrow> knownUnderName t"
  shows "(humbled before \<and> exalted reward) \<and> (hasNaturalName before \<and> \<not> knownUnderName before) \<and> (knownUnderName reward \<and> \<not> (\<not> hasNaturalName before \<and> hasNaturalName reward))"
proof -
 have elevated: "exalted reward" using obedience rewardRule by blast
 have public: "knownUnderName reward" using display elevated by blast
 have reading: "(hasNaturalName before \<and> \<not> knownUnderName before) \<and> (knownUnderName reward \<and> \<not> (\<not> hasNaturalName before \<and> hasNaturalName reward))"
   by (rule eternal_communication_of_a_natural_name_excludes_its_first_acquisition_as_a_reward_in_time[where before=before and reward=reward and hasNaturalName=hasNaturalName and knownUnderName=knownUnderName, OF generation hidden public])
 show ?thesis using reading obedience elevated by blast
qed

lemma the_hammered_lampstand_allows_bodily_and_ecclesial_progress_while_the_virtue_of_christs_soul_is_already_full:
  fixes first later :: "'stage"
    and bodilyGlory memberGrowth soulVirtue :: "'stage \<Rightarrow> nat"
    and fullness :: "nat"
  assumes body: "bodilyGlory first < bodilyGlory later"
    and member: "memberGrowth first < memberGrowth later"
    and perfect: "soulVirtue first = fullness"
    and bound: "\<forall>t. soulVirtue t \<le> fullness"
    and noLoss: "soulVirtue first \<le> soulVirtue later"
  shows "(bodilyGlory first < bodilyGlory later \<and> memberGrowth first < memberGrowth later) \<and> soulVirtue first = soulVirtue later \<and> \<not> (\<forall>s t. memberGrowth s < memberGrowth t \<longrightarrow> soulVirtue s < soulVirtue t)"
  using assms by (metis le_antisym less_imp_neq)

lemma a_new_meritorious_act_at_the_passion_need_not_first_establish_a_reward_already_merited_from_conception:
  fixes conception passion :: "'stage"
    and number degree :: "'stage \<Rightarrow> nat"
    and desertsAt :: "'stage \<Rightarrow> 'reward \<Rightarrow> bool"
    and groundedIn :: "nat \<Rightarrow> 'reward \<Rightarrow> bool"
  assumes increase: "number conception < number passion"
    and full: "degree conception = degree passion"
    and measure: "\<forall>t r. desertsAt t r \<longleftrightarrow> groundedIn (degree t) r"
  shows "(number conception < number passion \<and> \<not> (\<forall>a b. number a < number b \<longrightarrow> degree a < degree b)) \<and> (\<forall>r. desertsAt passion r \<longleftrightarrow> desertsAt conception r) \<and> \<not> (\<exists>r. desertsAt passion r \<and> \<not> desertsAt conception r)"
proof -
 note counts = a_greater_number_of_meritorious_acts_does_not_require_a_greater_degree_of_charity[where conception=conception and passion=passion and number=number and degree=degree, OF increase full]
 have rewards: "\<forall>r. desertsAt passion r \<longleftrightarrow> desertsAt conception r" using measure full by simp
 show ?thesis using counts rewards by blast
qed

lemma a_reward_of_bodily_glory_for_the_mediator_rules_out_the_claim_that_he_merited_only_for_his_members:
  fixes christ member :: "'person"
    and impassibility redemption :: "'good"
    and obtainsByPassion :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and memberAsBeneficiary :: "'person \<Rightarrow> bool"
  assumes humility: "obtainsByPassion christ impassibility"
    and release: "obtainsByPassion member redemption"
    and different: "impassibility \<noteq> redemption"
    and roles: "\<not> memberAsBeneficiary christ \<and> memberAsBeneficiary member"
  shows "(\<exists>p q x y. obtainsByPassion p x \<and> obtainsByPassion q y \<and> x \<noteq> y) \<and> \<not> (\<forall>p x. obtainsByPassion p x \<longrightarrow> memberAsBeneficiary p) \<and> (christ \<noteq> member \<and> impassibility \<noteq> redemption)"
proof -
 note ends = the_merit_of_the_passion_can_have_both_the_mediators_exaltation_and_his_members_release_as_its_effects[where christ=christ and member=member and impassibility=impassibility and redemption=redemption and obtainsByPassion=obtainsByPassion, OF humility release different]
 show ?thesis using ends humility roles different by blast
qed

lemma bedes_distinction_of_what_flesh_declines_and_what_the_divine_will_purposes_is_compatible_with_rational_consent:
  fixes humanAffect divinePurpose :: "'respect"
    and passion :: "'event"
    and willsIn :: "'respect \<Rightarrow> 'event \<Rightarrow> bool"
    and recoils accepts rebels :: "'event \<Rightarrow> bool"
  assumes avoidance: "\<not> willsIn humanAffect passion"
    and economy: "willsIn divinePurpose passion"
    and sensible: "recoils passion"
    and rational: "accepts passion"
    and opposition: "\<forall>e. rebels e \<longrightarrow> \<not> accepts e"
  shows "(humanAffect \<noteq> divinePurpose \<and> \<not> (\<forall>e. willsIn humanAffect e \<longleftrightarrow> willsIn divinePurpose e)) \<and> (recoils passion \<and> accepts passion \<and> \<not> rebels passion)"
proof -
 note peace = the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will[where passion=passion and recoils=recoils and accepts=accepts and rebels=rebels, OF sensible rational opposition]
 show ?thesis using peace avoidance economy rational by metis
qed

lemma the_will_by_which_the_leper_is_cleansed_can_be_the_one_divine_will_of_the_father_and_the_son:
  fixes father son :: "'person"
    and paternal assumed :: "'will"
    and cleansing :: "'event"
    and divineWill :: "'person \<Rightarrow> 'will"
    and hasInDeity :: "'person \<Rightarrow> 'will \<Rightarrow> bool"
    and effective :: "'will \<Rightarrow> 'event \<Rightarrow> bool"
  assumes paternalWill: "divineWill father = paternal"
    and owns: "hasInDeity father paternal"
    and shared: "\<forall>w. hasInDeity father w \<longrightarrow> hasInDeity son w"
    and unique: "\<forall>w. hasInDeity son w \<longrightarrow> divineWill son = w"
    and heals: "effective (divineWill son) cleansing"
    and human: "assumed \<noteq> divineWill father"
  shows "(divineWill father = divineWill son \<and> effective (divineWill father) cleansing) \<and> (assumed \<noteq> divineWill son \<and> hasInDeity son paternal)"
  using assms by metis

lemma the_two_natural_wills_and_operations_confessed_against_macarius_can_belong_to_one_and_the_same_acting_person:
  fixes christ :: "'person"
    and divine human :: "'nature"
    and purpose :: "'end"
    and will :: "'nature \<Rightarrow> 'will"
    and operation :: "'nature \<Rightarrow> 'operation"
    and natureOfWill :: "'will \<Rightarrow> 'nature"
    and natureOfOperation :: "'operation \<Rightarrow> 'nature"
    and agent :: "'operation \<Rightarrow> 'person"
    and wills :: "'will \<Rightarrow> 'end \<Rightarrow> bool"
  assumes natures: "human \<noteq> divine"
    and properWill: "\<forall>n. natureOfWill (will n) = n"
    and properAct: "\<forall>n. natureOfOperation (operation n) = n"
    and oneSubject: "agent (operation human) = christ \<and> agent (operation divine) = christ"
    and concord: "wills (will human) purpose \<and> wills (will divine) purpose"
  shows "(will human \<noteq> will divine \<and> operation human \<noteq> operation divine) \<and> (agent (operation human) = agent (operation divine) \<and> wills (will human) purpose \<and> wills (will divine) purpose) \<and> \<not> (\<forall>n m. agent (operation n) = agent (operation m) \<longrightarrow> operation n = operation m)"
  using assms by metis

lemma assuming_a_glorious_humanity_at_the_outset_and_reaching_glory_from_a_passible_life_are_distinct_possibilities:
  fixes originallyGlorious mortalWithoutPassion :: "'history"
    and possible passible initialGlory reachesGlory human fullness meritsGlory passion :: "'history \<Rightarrow> bool"
  assumes fromOutset: "possible originallyGlorious \<and> human originallyGlorious \<and> initialGlory originallyGlorious"
    and alternative: "possible mortalWithoutPassion \<and> human mortalWithoutPassion \<and> passible mortalWithoutPassion \<and> reachesGlory mortalWithoutPassion \<and> \<not> passion mortalWithoutPassion"
    and gift: "\<forall>h. human h \<longrightarrow> fullness h"
    and virtue: "\<forall>h. passible h \<longrightarrow> fullness h \<longrightarrow> meritsGlory h"
    and impassible: "\<forall>h. initialGlory h \<longrightarrow> \<not> passible h"
  shows "(possible originallyGlorious \<and> initialGlory originallyGlorious \<and> \<not> passible originallyGlorious) \<and> (possible mortalWithoutPassion \<and> reachesGlory mortalWithoutPassion \<and> meritsGlory mortalWithoutPassion \<and> \<not> passion mortalWithoutPassion) \<and> (originallyGlorious \<noteq> mortalWithoutPassion \<and> \<not> (\<exists>h. human h \<and> passible h \<and> reachesGlory h \<and> \<not> meritsGlory h))"
  using assms by metis

lemma what_the_mediator_previously_merited_for_himself_does_not_exhaust_what_his_passion_merited_for_his_members:
  fixes conception passion :: "'stage"
    and christ disciple :: "'person"
    and entry :: "'good"
    and number degree :: "'stage \<Rightarrow> nat"
    and merited :: "'stage \<Rightarrow> 'person \<Rightarrow> 'good \<Rightarrow> bool"
    and groundedIn :: "nat \<Rightarrow> 'good \<Rightarrow> bool"
  assumes increase: "number conception < number passion"
    and full: "degree conception = degree passion"
    and personalMeasure: "\<forall>t g. merited t christ g \<longleftrightarrow> groundedIn (degree t) g"
    and closed: "\<not> merited conception disciple entry"
    and opened: "merited passion disciple entry"
  shows "(\<forall>g. merited passion christ g \<longleftrightarrow> merited conception christ g) \<and> (christ \<noteq> disciple \<and> merited passion disciple entry \<and> \<not> merited conception disciple entry) \<and> \<not> (\<forall>x g. merited passion x g \<longrightarrow> merited conception x g)"
proof -
 note prior = a_new_meritorious_act_at_the_passion_need_not_first_establish_a_reward_already_merited_from_conception[where conception=conception and passion=passion and number=number and degree=degree and desertsAt="\<lambda>t. merited t christ" and groundedIn=groundedIn, OF increase full personalMeasure]
 show ?thesis using prior closed opened by blast
qed

lemma private_sufficiency_for_another_debtors_own_case_cannot_make_that_debtor_the_offering_for_the_whole_people:
  fixes christ first second :: "'person"
    and debtor member :: "'person \<Rightarrow> bool"
    and covers :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes people: "member first \<and> member second"
    and distinct: "first \<noteq> second"
    and debt: "\<forall>offerer. offerer \<noteq> christ \<longrightarrow> debtor offerer"
    and privateLimit: "\<forall>offerer beneficiary. debtor offerer \<longrightarrow> covers offerer beneficiary \<longrightarrow> beneficiary = offerer"
    and adequate: "\<forall>beneficiary. member beneficiary \<longrightarrow> covers christ beneficiary"
  shows "(\<forall>offerer. (\<forall>beneficiary. member beneficiary \<longrightarrow> covers offerer beneficiary) \<longleftrightarrow> offerer = christ) \<and> \<not> debtor christ"
proof -
 have cannot: "\<And>x. debtor x \<Longrightarrow> \<not> (\<forall>y. member y \<longrightarrow> covers x y)" using people distinct privateLimit by metis
 show ?thesis using cannot debt adequate by metis
qed

lemma the_greater_humility_of_christs_offering_answers_adams_pride_within_the_scope_of_the_decree:
  fixes adam christ :: "'person"
    and belongs barred opens cancels :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and wound remedy threshold :: "nat"
  assumes fall: "\<forall>p. belongs adam p \<longrightarrow> barred adam p"
    and measure: "threshold \<le> wound"
    and greater: "wound < remedy"
    and decree: "threshold \<le> remedy \<longrightarrow> (\<forall>p. belongs christ p \<longrightarrow> opens christ p \<and> cancels christ p)"
  shows "(threshold < remedy \<and> (\<forall>p. belongs christ p \<longrightarrow> opens christ p \<and> cancels christ p)) \<and> (\<forall>p. belongs adam p \<longrightarrow> belongs christ p \<longrightarrow> barred adam p \<and> opens christ p \<and> cancels christ p)"
proof -
 have exceeds: "threshold < remedy" using measure greater by simp
 show ?thesis using exceeds decree fall by auto
qed

lemma the_high_priests_death_changes_the_refugees_right_of_return_under_the_law_of_the_city_of_refuge:
  fixes fugitive :: "'person"
    and before after :: "'stage"
    and sheltered canReturn :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
    and priestHasDied :: "'stage \<Rightarrow> bool"
  assumes shelter: "sheltered fugitive before \<and> sheltered fugitive after"
    and earlier: "\<not> priestHasDied before"
    and later: "priestHasDied after"
    and statute: "\<forall>p t. sheltered p t \<longrightarrow> (canReturn p t \<longleftrightarrow> priestHasDied t)"
  shows "(sheltered fugitive before \<and> \<not> canReturn fugitive before \<and> canReturn fugitive after) \<and> before \<noteq> after \<and> \<not> (\<forall>p t. sheltered p t \<longrightarrow> canReturn p t)"
  using assms by metis

end
