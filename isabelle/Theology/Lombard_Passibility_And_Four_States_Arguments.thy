theory Lombard_Passibility_And_Four_States_Arguments
  imports Lombard_Fullness_And_Scope_Of_Wisdom_Arguments
begin

lemma innocent_ignorance_limits_the_unqualified_universal_about_assumed_infirmities:
  fixes ignorance :: "'defect"
    and human culpable assumed fitting :: "'defect \<Rightarrow> bool"
  assumes limitation: "human ignorance"
    and innocence: "\<not> culpable ignorance"
    and excluded: "\<not> assumed ignorance"
    and restricted: "\<forall>d. human d \<longrightarrow> fitting d \<longrightarrow> assumed d"
  shows "\<not> (\<forall>d. human d \<longrightarrow> \<not> culpable d \<longrightarrow> assumed d) \<and> \<not> fitting ignorance"
  using assms by metis

lemma a_felt_sorrow_can_have_an_object_without_deflecting_contemplation:
  fixes petersFall ownDeath :: "'event"
    and sorrow :: "'event \<Rightarrow> bool"
    and rightContemplation overwhelming :: "bool"
  assumes forApostle: "sorrow petersFall"
    and noSelfFear: "\<not> sorrow ownDeath"
    and steady: "rightContemplation"
    and displacement: "overwhelming \<longrightarrow> \<not> rightContemplation"
  shows "(sorrow petersFall \<and> \<not> overwhelming) \<and> petersFall \<noteq> ownDeath"
  using assms by metis

lemma ability_to_die_in_innocence_is_insufficient_for_a_necessity_grounded_in_fault:
  fixes eden fallen :: "'condition"
    and apt penalNecessity guilty :: "'condition \<Rightarrow> bool"
  assumes natural: "apt eden"
    and innocence: "\<not> guilty eden"
    and penalOrigin: "\<forall>x. penalNecessity x \<longrightarrow> guilty x"
    and fall: "penalNecessity fallen"
  shows "(apt eden \<and> \<not> penalNecessity eden) \<and> eden \<noteq> fallen"
  using assms by metis

lemma traits_of_the_way_and_of_glory_can_belong_to_one_person_together:
  fixes christ :: "'person"
    and suffers contemplates canSin :: "'person \<Rightarrow> bool"
  assumes way: "suffers christ"
    and glory: "contemplates christ"
    and stability: "\<not> canSin christ"
  shows "(\<exists>p. suffers p \<and> contemplates p \<and> \<not> canSin p) \<and> \<not> (\<forall>p. suffers p \<longrightarrow> \<not> contemplates p)"
  using assms by metis

lemma one_soul_can_feel_through_the_body_and_without_a_bodily_instrument:
  fixes hunger fear :: "'sensation"
    and feltBySoul throughBody :: "'sensation \<Rightarrow> bool"
  assumes bodily: "feltBySoul hunger \<and> throughBody hunger"
    and affect: "feltBySoul fear \<and> \<not> throughBody fear"
  shows "hunger \<noteq> fear \<and> \<not> (\<forall>s. feltBySoul s \<longrightarrow> throughBody s)"
  using assms by metis

lemma excluding_a_desert_of_suffering_does_not_exclude_the_pain_voluntarily_undergone:
  fixes christ :: "'person"
    and suffers owesPain ruledByPassion :: "'person \<Rightarrow> bool"
  assumes passion: "suffers christ"
    and voluntary: "\<not> owesPain christ"
    and undominated: "\<not> ruledByPassion christ"
  shows "\<not> (\<forall>p. suffers p \<longrightarrow> owesPain p) \<and> \<not> (\<forall>p. suffers p \<longrightarrow> ruledByPassion p)"
  using assms by metis

lemma the_terminus_of_sorrow_need_not_be_the_object_for_which_one_grieves:
  fixes death disciplesFall :: "'event"
    and endsSorrow causesSorrow :: "'event \<Rightarrow> bool"
  assumes limitOfSorrow: "endsSorrow death"
    and compassion: "causesSorrow disciplesFall"
    and denial: "\<not> causesSorrow death"
  shows "disciplesFall \<noteq> death \<and> \<not> (\<forall>e. endsSorrow e \<longrightarrow> causesSorrow e)"
  using assms by metis

lemma a_person_can_truly_suffer_in_humanity_while_the_divine_nature_remains_impassible:
  fixes son :: "'person"
    and human divine :: "'nature"
    and suffersIn :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and impassible :: "'nature \<Rightarrow> bool"
  assumes assumed: "suffersIn son human"
    and deity: "impassible divine"
    and integrity: "\<forall>p n. impassible n \<longrightarrow> \<not> suffersIn p n"
  shows "(\<exists>n. suffersIn son n) \<and> \<not> suffersIn son divine \<and> human \<noteq> divine"
  using assms by metis

lemma hilarys_argument_from_courage_targets_fear_that_would_prevent_the_voluntary_passion:
  fixes fear :: "'disposition"
    and wouldPreventApproach present :: "'disposition \<Rightarrow> bool"
    and approached :: "bool"
  assumes action: "approached"
    and prevents: "\<forall>x. present x \<longrightarrow> wouldPreventApproach x \<longrightarrow> \<not> approached"
    and opposed: "wouldPreventApproach fear"
  shows "\<not> present fear \<and> \<not> (\<forall>x. wouldPreventApproach x \<longrightarrow> present x)"
  using assms by metis

lemma the_comparison_with_peter_excludes_ranking_dignity_by_the_presence_of_human_fear:
  fixes peter christ :: "'person"
    and greater :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and expressesFear :: "'person \<Rightarrow> bool"
  assumes superior: "greater christ peter"
    and troubled: "expressesFear christ"
    and profession: "\<not> expressesFear peter"
  shows "\<exists>x y. greater x y \<and> expressesFear x \<and> \<not> expressesFear y"
  using assms by metis

lemma the_true_infirmity_of_the_assumed_humanity_is_compatible_with_freedom_from_the_inherited_cause_in_this_case:
  fixes christ another :: "'person"
    and weakened inherited freelyAssumed :: "'person \<Rightarrow> bool"
  assumes ours: "weakened another \<and> inherited another"
    and reality: "weakened christ"
    and unfallen: "\<not> inherited christ"
    and mercy: "freelyAssumed christ"
  shows "(weakened another \<and> inherited another) \<and> (weakened christ \<and> freelyAssumed christ) \<and> \<not> (\<forall>p. weakened p \<longrightarrow> inherited p)"
  using assms by metis

lemma hilarys_analogy_challenges_a_uniform_inference_from_outward_contact_to_its_usual_inward_effect:
  fixes ordinary exceptional :: "'recipient"
    and undergoes usualEffect :: "'recipient \<Rightarrow> bool"
  assumes first: "undergoes ordinary \<and> usualEffect ordinary"
    and second: "undergoes exceptional \<and> \<not> usualEffect exceptional"
  shows "ordinary \<noteq> exceptional \<and> \<not> (\<forall>r. undergoes r \<longrightarrow> usualEffect r)"
  using assms by metis

lemma hilarys_distinction_between_what_is_undergone_and_divine_passibility_is_consistent_with_real_human_suffering:
  fixes son :: "'person"
    and human divine :: "'nature"
    and suffersIn :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and impassible unchanged :: "'nature \<Rightarrow> bool"
  assumes humanPassion: "suffersIn son human"
    and deity: "impassible divine"
    and integrity: "\<forall>p n. impassible n \<longrightarrow> \<not> suffersIn p n"
    and stability: "unchanged divine"
  shows "(\<exists>n. suffersIn son n) \<and> (unchanged divine \<and> \<not> suffersIn son divine) \<and> human \<noteq> divine"
proof -
 have distinction: "(\<exists>n. suffersIn son n) \<and> \<not> suffersIn son divine \<and> human \<noteq> divine"
  by (rule a_person_can_truly_suffer_in_humanity_while_the_divine_nature_remains_impassible[where son=son and human=human and divine=divine and suffersIn=suffersIn and impassible=impassible, OF humanPassion deity integrity])
 show ?thesis using distinction stability by blast
qed

lemma the_two_kinds_of_actual_suffering_are_evidence_for_a_real_body_and_a_real_soul:
  fixes hunger fear :: "'sensation"
    and feltBySoul throughBody :: "'sensation \<Rightarrow> bool"
    and trueBody trueSoul :: "bool"
  assumes bodily: "feltBySoul hunger \<and> throughBody hunger"
    and affect: "feltBySoul fear \<and> \<not> throughBody fear"
    and instrument: "\<forall>s. feltBySoul s \<longrightarrow> throughBody s \<longrightarrow> trueBody"
    and subjectOfSensation: "\<forall>s. feltBySoul s \<longrightarrow> trueSoul"
  shows "(trueBody \<and> trueSoul) \<and> hunger \<noteq> fear \<and> \<not> (\<forall>s. feltBySoul s \<longrightarrow> throughBody s)"
proof -
 have distinction: "hunger \<noteq> fear \<and> \<not> (\<forall>s. feltBySoul s \<longrightarrow> throughBody s)"
   by (rule one_soul_can_feel_through_the_body_and_without_a_bodily_instrument[where hunger=hunger and fear=fear and feltBySoul=feltBySoul and throughBody=throughBody, OF bodily affect])
 show ?thesis using distinction bodily affect instrument subjectOfSensation by blast
qed

lemma the_same_incapacity_can_precede_a_gift_without_penalty_and_follow_its_culpable_loss_as_penalty:
  fixes original endowed fallen :: "'stage"
    and canAdvance priorFault forfeited penalty :: "'stage \<Rightarrow> bool"
  assumes initial: "\<not> canAdvance original \<and> \<not> priorFault original"
    and received: "canAdvance endowed"
    and loss: "\<not> canAdvance fallen \<and> forfeited fallen"
    and justice: "\<forall>t. penalty t \<longrightarrow> priorFault t"
    and penalLoss: "\<forall>t. forfeited t \<longrightarrow> \<not> canAdvance t \<longrightarrow> penalty t"
  shows "(\<not> canAdvance original \<and> \<not> penalty original) \<and> (\<not> canAdvance fallen \<and> penalty fallen) \<and> original \<noteq> endowed \<and> \<not> (\<forall>t. \<not> canAdvance t \<longrightarrow> penalty t)"
  using assms by metis

lemma the_psalms_evils_include_human_sorrows_without_entailing_moral_vices:
  fixes sorrow :: "'affect"
    and borne sufferedEvil vice :: "'affect \<Rightarrow> bool"
    and apparentOnly :: "bool"
  assumes testimony: "borne sorrow"
    and humanSorrow: "sufferedEvil sorrow"
    and withoutFault: "\<not> vice sorrow"
    and claim: "apparentOnly \<longrightarrow> (\<forall>s. sufferedEvil s \<longrightarrow> \<not> borne s)"
  shows "(\<exists>s. borne s \<and> sufferedEvil s \<and> \<not> vice s) \<and> \<not> apparentOnly \<and> \<not> (\<forall>s. sufferedEvil s \<longrightarrow> vice s)"
  using assms by blast

lemma the_human_nature_in_which_christ_dies_and_rises_is_distinguished_from_the_impassible_divinity:
  fixes christ :: "'person"
    and human divine :: "'nature"
    and suffersIn diedIn risenIn :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and impassible :: "'nature \<Rightarrow> bool"
  assumes passion: "suffersIn christ human"
    and divinity: "impassible divine"
    and integrity: "\<forall>p n. impassible n \<longrightarrow> \<not> suffersIn p n"
    and death: "\<forall>p n. diedIn p n \<longrightarrow> suffersIn p n"
    and restoration: "\<forall>p n. risenIn p n \<longrightarrow> diedIn p n"
    and resurrection: "risenIn christ human \<or> risenIn christ divine"
  shows "(suffersIn christ human \<and> \<not> suffersIn christ divine) \<and> (risenIn christ human \<and> diedIn christ human) \<and> \<not> risenIn christ divine"
proof -
 have earlier: "(\<exists>n. suffersIn christ n) \<and> \<not> suffersIn christ divine \<and> human \<noteq> divine"
   by (rule a_person_can_truly_suffer_in_humanity_while_the_divine_nature_remains_impassible[where son=christ and human=human and divine=divine and suffersIn=suffersIn and impassible=impassible, OF passion divinity integrity])
 show ?thesis using earlier passion death restoration resurrection by blast
qed

lemma ambroses_attribution_of_grief_to_compassion_identifies_a_real_sorrow_on_anothers_account:
  fixes christ wounded :: "'person"
    and suffers owesPain ruledByPassion :: "'person \<Rightarrow> bool"
    and grievesFor :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes pain: "suffers christ"
    and innocent: "\<not> owesPain christ"
    and free: "\<not> ruledByPassion christ"
    and compassion: "grievesFor christ wounded"
    and noSelf: "\<not> grievesFor christ christ"
  shows "(suffers christ \<and> grievesFor christ wounded \<and> wounded \<noteq> christ) \<and> \<not> (\<forall>p. suffers p \<longrightarrow> owesPain p) \<and> \<not> (\<forall>p q. grievesFor p q \<longrightarrow> p = q)"
proof -
 have earlier: "\<not> (\<forall>p. suffers p \<longrightarrow> owesPain p) \<and> \<not> (\<forall>p. suffers p \<longrightarrow> ruledByPassion p)"
   by (rule excluding_a_desert_of_suffering_does_not_exclude_the_pain_voluntarily_undergone[where christ=christ and suffers=suffers and owesPain=owesPain and ruledByPassion=ruledByPassion, OF pain innocent free])
 show ?thesis using earlier pain compassion noSelf by metis
qed

lemma a_uniform_denial_of_the_gospels_human_acts_would_remove_eating_and_sleeping_along_with_sorrow:
  fixes grief sleeping eating :: "'act"
    and reported genuine apparentlyHuman :: "'act \<Rightarrow> bool"
    and purelyApparent :: "bool"
  assumes testimony: "reported grief \<and> reported sleeping \<and> reported eating"
    and parallel: "apparentlyHuman grief \<and> apparentlyHuman sleeping \<and> apparentlyHuman eating"
    and ordinary: "genuine sleeping \<and> genuine eating"
    and denial: "purelyApparent \<longrightarrow> (\<forall>a. reported a \<longrightarrow> apparentlyHuman a \<longrightarrow> \<not> genuine a)"
    and sharedWarrant: "\<not> genuine grief \<longrightarrow> purelyApparent"
  shows "genuine grief \<and> genuine sleeping \<and> genuine eating \<and> \<not> purelyApparent"
  using assms by blast

lemma sorrow_before_a_bodily_wound_explains_the_one_way_dependence_of_bodily_pain_on_the_soul:
  fixes anticipation wound :: "'stage"
    and bodilyPain soulGrieves :: "'stage \<Rightarrow> bool"
  assumes first: "soulGrieves anticipation \<and> \<not> bodilyPain anticipation"
    and later: "bodilyPain wound"
    and requiresSoul: "\<forall>t. bodilyPain t \<longrightarrow> soulGrieves t"
  shows "(soulGrieves wound \<and> soulGrieves anticipation \<and> anticipation \<noteq> wound) \<and> (\<forall>t. \<not> soulGrieves t \<longrightarrow> \<not> bodilyPain t) \<and> \<not> (\<forall>t. soulGrieves t \<longrightarrow> bodilyPain t)"
  using assms by metis

lemma augustines_pauline_example_distinguishes_sorrow_over_anothers_sin_from_loss_of_grace_in_the_one_who_grieves:
  fixes paul :: "'person"
    and sorrow :: "'affect"
    and borne sufferedEvil vice :: "'affect \<Rightarrow> bool"
    and apparentOnly :: "bool"
    and member grievesForOthers lostGrace :: "'person \<Rightarrow> bool"
  assumes testimony: "borne sorrow"
    and humanSorrow: "sufferedEvil sorrow"
    and withoutFault: "\<not> vice sorrow"
    and claim: "apparentOnly \<longrightarrow> (\<forall>s. sufferedEvil s \<longrightarrow> \<not> borne s)"
    and apostle: "member paul \<and> grievesForOthers paul"
    and inGrace: "\<forall>p. member p \<longrightarrow> \<not> lostGrace p"
  shows "(\<exists>s. borne s \<and> sufferedEvil s \<and> \<not> vice s) \<and> \<not> apparentOnly \<and> (\<exists>p. grievesForOthers p \<and> \<not> lostGrace p) \<and> \<not> (\<forall>p. grievesForOthers p \<longrightarrow> lostGrace p)"
proof -
 note head = the_psalms_evils_include_human_sorrows_without_entailing_moral_vices[where sorrow=sorrow and borne=borne and sufferedEvil=sufferedEvil and vice=vice and apparentOnly=apparentOnly, OF testimony humanSorrow withoutFault claim]
 show ?thesis using head apostle inGrace by blast
qed

lemma the_voice_of_the_members_and_genuine_voluntary_fear_can_coexist_in_the_same_prayer:
  fixes christ :: "'person"
    and prayer :: "'utterance"
    and suffers owesPain ruledByPassion :: "'person \<Rightarrow> bool"
    and speaksForMembers expressesFear :: "'utterance \<Rightarrow> bool"
  assumes sorrow: "suffers christ"
    and freedom: "\<not> owesPain christ"
    and undominated: "\<not> ruledByPassion christ"
    and members: "speaksForMembers prayer"
    and manifest: "expressesFear prayer"
  shows "(speaksForMembers prayer \<and> expressesFear prayer) \<and> \<not> owesPain christ \<and> \<not> (\<forall>p. suffers p \<longrightarrow> owesPain p) \<and> \<not> (\<forall>u. speaksForMembers u \<longrightarrow> \<not> expressesFear u)"
proof -
 note debt = excluding_a_desert_of_suffering_does_not_exclude_the_pain_voluntarily_undergone[where christ=christ and suffers=suffers and owesPain=owesPain and ruledByPassion=ruledByPassion, OF sorrow freedom undominated]
 show ?thesis using debt members manifest sorrow freedom by blast
qed

lemma the_announced_crucifixion_and_the_voluntary_journey_exclude_the_fear_that_would_have_prevented_the_approach:
  fixes approach :: "'journey"
    and foresees keepsCourse paralyzingFear :: "'journey \<Rightarrow> bool"
  assumes prediction: "foresees approach"
    and consent: "keepsCourse approach"
    and flight: "\<forall>j. foresees j \<longrightarrow> paralyzingFear j \<longrightarrow> \<not> keepsCourse j"
  shows "(foresees approach \<and> keepsCourse approach \<and> \<not> paralyzingFear approach) \<and> \<not> (\<forall>j. foresees j \<longrightarrow> paralyzingFear j)"
  using assms by metis

lemma the_sorrow_over_the_disciples_in_jeromes_garden_reading_has_an_object_distinct_from_its_bodily_terminus:
  fixes death disciplesFall judas city :: "'event"
    and endsSorrow causesSorrow :: "'event \<Rightarrow> bool"
  assumes endPoint: "endsSorrow death"
    and disciples: "causesSorrow disciplesFall"
    and exclusion: "\<not> causesSorrow death"
    and otherObjects: "causesSorrow judas \<and> causesSorrow city"
  shows "(disciplesFall \<noteq> death \<and> judas \<noteq> death \<and> city \<noteq> death) \<and> \<not> (\<forall>e. endsSorrow e \<longrightarrow> causesSorrow e)"
proof -
 note limit = the_terminus_of_sorrow_need_not_be_the_object_for_which_one_grieves[where death=death and disciplesFall=disciplesFall and endsSorrow=endsSorrow and causesSorrow=causesSorrow, OF endPoint disciples exclusion]
 show ?thesis using limit otherObjects exclusion by blast
qed

lemma walking_upon_the_water_and_passing_closed_doors_distinguish_operations_without_dividing_the_nature_of_the_flesh:
  fixes christ ordinary :: "'body"
    and nature :: "'body \<Rightarrow> 'nature"
    and water doors :: "'work"
    and accomplishes :: "'body \<Rightarrow> 'work \<Rightarrow> bool"
    and byUnitedPower :: "'body \<Rightarrow> 'work \<Rightarrow> bool"
  assumes shared: "nature christ = nature ordinary"
    and extraordinary: "byUnitedPower christ water \<and> byUnitedPower christ doors"
    and effective: "\<forall>b w. byUnitedPower b w \<longrightarrow> accomplishes b w"
    and commonLimit: "\<not> accomplishes ordinary water"
    and doorLimit: "\<not> accomplishes ordinary doors"
  shows "(nature christ = nature ordinary \<and> accomplishes christ water \<and> accomplishes christ doors) \<and> christ \<noteq> ordinary \<and> \<not> (\<forall>b c. nature b = nature c \<longrightarrow> (\<forall>w. accomplishes b w \<longrightarrow> accomplishes c w) \<and> \<not> (\<forall>b. nature b = nature christ \<longrightarrow> accomplishes b doors))"
  using assms by metis

lemma restoring_anothers_wounded_ear_and_freely_enduring_ones_own_pain_concern_different_subjects_and_occasions:
  fixes christ servant :: "'person"
    and arrest passion :: "'occasion"
    and restores :: "'person \<Rightarrow> 'person \<Rightarrow> 'occasion \<Rightarrow> bool"
    and painBefore painAfter :: "'person \<Rightarrow> 'occasion \<Rightarrow> bool"
    and goesForward :: "'person \<Rightarrow> 'occasion \<Rightarrow> bool"
  assumes recovery: "restores christ servant arrest"
    and injury: "painBefore servant arrest"
    and power: "\<forall>h p t. restores h p t \<longrightarrow> \<not> painAfter p t"
    and freely: "goesForward christ passion"
    and feels: "painAfter christ passion"
    and twoPersons: "christ \<noteq> servant"
    and twoEvents: "arrest \<noteq> passion"
  shows "(painBefore servant arrest \<and> \<not> painAfter servant arrest) \<and> (goesForward christ passion \<and> painAfter christ passion) \<and> (christ \<noteq> servant \<and> arrest \<noteq> passion) \<and> \<not> (\<forall>h p t. restores h p t \<longrightarrow> (\<forall>s. \<not> painAfter h s))"
  using assms by metis

lemma the_masters_three_exclusions_allow_sensible_pain_without_its_dominion_its_desert_or_its_penal_necessity:
  fixes christ :: "'person"
    and wounded sensitive suffers owesPain dominated penalNecessity calm :: "'person \<Rightarrow> bool"
  assumes actual: "wounded christ \<and> sensitive christ"
    and perception: "\<forall>p. wounded p \<longrightarrow> sensitive p \<longrightarrow> suffers p"
    and noDebt: "\<not> owesPain christ"
    and equilibrium: "calm christ"
    and steadfast: "\<forall>p. calm p \<longrightarrow> \<not> dominated p"
    and penal: "\<forall>p. penalNecessity p \<longrightarrow> owesPain p"
  shows "(suffers christ \<and> \<not> dominated christ \<and> \<not> owesPain christ \<and> \<not> penalNecessity christ) \<and> \<not> (\<forall>p. suffers p \<longrightarrow> owesPain p) \<and> \<not> (\<forall>p. suffers p \<longrightarrow> dominated p) \<and> \<not> (\<forall>p. suffers p \<longrightarrow> penalNecessity p)"
proof -
 have felt: "suffers christ" using perception actual by blast
 have free: "\<not> dominated christ" using steadfast equilibrium by blast
 note earlier = excluding_a_desert_of_suffering_does_not_exclude_the_pain_voluntarily_undergone[where christ=christ and suffers=suffers and owesPain=owesPain and ruledByPassion=dominated, OF felt noDebt free]
 show ?thesis using felt free noDebt penal earlier by blast
qed

lemma hilarys_heavenly_designation_of_the_flesh_does_not_require_either_celestial_matter_or_substantial_origin_from_the_spirit:
  fixes maternal celestial sourceMatter :: "'matter"
    and outOfSpirit bySpiritPower conversion spiritFather heavenlyTitle :: "bool"
  assumes alternatives: "outOfSpirit \<or> bySpiritPower"
    and change: "outOfSpirit \<longrightarrow> conversion"
    and immutable: "\<not> conversion"
    and paternity: "spiritFather \<longrightarrow> outOfSpirit"
    and title: "bySpiritPower \<longrightarrow> heavenlyTitle"
    and birth: "sourceMatter = maternal"
    and origins: "maternal \<noteq> celestial"
  shows "(bySpiritPower \<and> heavenlyTitle \<and> \<not> spiritFather \<and> \<not> outOfSpirit) \<and> (sourceMatter = maternal \<and> sourceMatter \<noteq> celestial) \<and> \<not> (heavenlyTitle \<longrightarrow> sourceMatter = celestial)"
proof -
 note cause = substantial_origin_is_excluded_where_it_would_convert_the_spirit_into_flesh[where fromSubstance=outOfSpirit and fromPower=bySpiritPower and conversion=conversion and fatherhood=spiritFather, OF alternatives change immutable paternity]
 have titled: heavenlyTitle using cause title by blast
 have terrestrial: "sourceMatter \<noteq> celestial" using birth origins by simp
 show ?thesis using cause titled terrestrial birth immutable change by blast
qed

end
