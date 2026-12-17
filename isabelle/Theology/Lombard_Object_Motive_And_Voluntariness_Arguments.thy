theory Lombard_Object_Motive_And_Voluntariness_Arguments
  imports Lombard_Ends_And_Elicited_Acts_Arguments
begin

lemma a_less_grave_theft_can_remain_wrong_when_compared_with_a_more_grave_theft:
  fixes merciful covetous :: "'act"
    and theft wrong :: "'act \<Rightarrow> bool"
    and gravity :: "'act \<Rightarrow> nat"
  assumes taking: "theft merciful \<and> theft covetous"
    and prohibited: "\<forall>a. theft a \<longrightarrow> wrong a"
    and ordering: "gravity merciful < gravity covetous"
  shows "(wrong merciful \<and> wrong covetous) \<and> \<not> (\<forall>x y. gravity x < gravity y \<longrightarrow> \<not> wrong x)"
  using assms by metis

lemma good_performance_requires_more_than_a_worthy_further_end:
  fixes deed :: "'act"
    and worthyEnd permitted wellDone :: "'act \<Rightarrow> bool"
  assumes aim: "worthyEnd deed"
    and forbidden: "\<not> permitted deed"
    and conditions: "\<forall>a. wellDone a \<longrightarrow> permitted a \<and> worthyEnd a"
  shows "(\<forall>a. wellDone a \<longrightarrow> worthyEnd a) \<and> \<not> (\<forall>a. worthyEnd a \<longrightarrow> wellDone a)"
  using assms by metis

lemma a_useful_work_without_the_required_intention_is_not_thereby_meritorious:
  fixes relief :: "'act"
    and meetsNeed useful faithDirected meritsLife :: "'act \<Rightarrow> bool"
  assumes neighbor: "meetsNeed relief"
    and benefit: "\<forall>a. meetsNeed a \<longrightarrow> useful a"
    and absence: "\<not> faithDirected relief"
    and reward: "\<forall>a. meritsLife a \<longrightarrow> faithDirected a"
  shows "useful relief \<and> \<not> (\<forall>a. useful a \<longrightarrow> meritsLife a)"
  using assms by metis

lemma voluntariness_at_the_origin_need_not_be_a_current_choice_of_every_sufferer:
  fixes first later :: "'event"
    and voluntary penalty :: "'event \<Rightarrow> bool"
    and fromFault :: "'event \<Rightarrow> 'event \<Rightarrow> bool"
  assumes initial: "voluntary first"
    and consequence: "penalty later"
    and source: "fromFault later first"
    and unwanted: "\<not> voluntary later"
  shows "(\<exists>e. voluntary e \<and> fromFault later e) \<and> \<not> (\<forall>e. penalty e \<longrightarrow> voluntary e)"
  using assms by metis

lemma a_person_who_can_resist_without_fault_is_not_compelled_to_yield:
  fixes agent :: "'person"
    and canRefuse forcedYields yields willing :: "'person \<Rightarrow> bool"
  assumes alternative: "canRefuse agent"
    and compulsion: "\<forall>p. forcedYields p \<longrightarrow> \<not> canRefuse p"
    and concession: "yields agent"
    and unforced: "\<forall>p. yields p \<longrightarrow> \<not> forcedYields p \<longrightarrow> willing p"
  shows "\<not> forcedYields agent \<and> willing agent"
  using assms by metis

lemma the_strict_account_excludes_a_well_performed_command_without_faith:
  fixes pleasesGod fullyGood fromFaith :: "'act \<Rightarrow> bool"
  assumes approval: "\<forall>a. fullyGood a \<longrightarrow> pleasesGod a"
    and necessary: "\<forall>a. pleasesGod a \<longrightarrow> fromFaith a"
  shows "\<forall>a. \<not> fromFaith a \<longrightarrow> \<not> fullyGood a"
  using assms by metis

lemma the_same_kind_of_almsgiving_can_be_good_from_mercy_or_corrupt_from_vainglory:
  fixes merciful vainglorious :: "'act"
    and almsgiving :: "'kind"
    and kind :: "'act \<Rightarrow> 'kind"
    and rightlyDone :: "'act \<Rightarrow> bool"
  assumes firstKind: "kind merciful = almsgiving"
    and secondKind: "kind vainglorious = almsgiving"
    and mercy: "rightlyDone merciful"
    and boast: "\<not> rightlyDone vainglorious"
  shows "(\<exists>a b. kind a = kind b \<and> rightlyDone a \<and> \<not> rightlyDone b) \<and> \<not> (\<forall>a b. kind a = kind b \<longrightarrow> (rightlyDone a \<longleftrightarrow> rightlyDone b))"
  using assms by metis

lemma the_swiftness_of_an_undirected_course_cannot_supply_the_intention_required_for_a_good_work:
  fixes swift :: "'work"
    and energetic faithDirected rightlyIntended goodInThisSense :: "'work \<Rightarrow> bool"
  assumes vigour: "energetic swift"
    and offCourse: "\<not> faithDirected swift"
    and intention: "\<forall>w. goodInThisSense w \<longrightarrow> rightlyIntended w"
    and direction: "\<forall>w. rightlyIntended w \<longrightarrow> faithDirected w"
  shows "(\<not> rightlyIntended swift \<and> \<not> goodInThisSense swift) \<and> \<not> (\<forall>w. energetic w \<longrightarrow> goodInThisSense w)"
  using assms by metis

lemma a_deed_can_have_the_goodness_of_being_without_being_good_without_qualification_or_due_a_reward:
  fixes offense :: "'act"
    and existsAsAct goodAsBeing goodSimply deservingReward :: "'act \<Rightarrow> bool"
  assumes occurs: "existsAsAct offense"
    and being: "\<forall>a. existsAsAct a \<longrightarrow> goodAsBeing a"
    and wrong: "\<not> goodSimply offense"
    and reward: "\<forall>a. deservingReward a \<longrightarrow> goodSimply a"
  shows "(goodAsBeing offense \<and> \<not> deservingReward offense) \<and> \<not> (\<forall>a. goodAsBeing a \<longrightarrow> goodSimply a) \<and> \<not> (\<forall>a. goodAsBeing a \<longrightarrow> deservingReward a)"
  using assms by blast

lemma two_alike_gifts_from_different_affects_need_not_share_the_perfection_of_liberality:
  fixes quiet showy :: "'act"
    and outward :: "'act \<Rightarrow> 'appearance"
    and aim :: "'act \<Rightarrow> 'aim"
    and fellowFeeling applause :: "'aim"
    and liberal :: "'act \<Rightarrow> bool"
  assumes equalAppearance: "outward quiet = outward showy"
    and compassion: "aim quiet = fellowFeeling"
    and display: "aim showy = applause"
    and distinct: "fellowFeeling \<noteq> applause"
    and perfect: "liberal quiet"
    and condition: "\<forall>a. liberal a \<longrightarrow> aim a \<noteq> applause"
  shows "(quiet \<noteq> showy \<and> \<not> (\<exists>judge::'appearance \<Rightarrow> 'aim. \<forall>a. judge (outward a) = aim a)) \<and> (liberal quiet \<and> \<not> liberal showy)"
proof -
 have different: "aim quiet \<noteq> aim showy" using compassion display distinct by auto
 note hidden = the_visible_work_does_not_determine_the_hidden_aim_toward_which_the_agent_directs_it[where first=quiet and second=showy and outward=outward and aim=aim, OF equalAppearance different]
 show ?thesis using hidden perfect condition display by blast
qed

lemma the_gospel_tree_can_change_with_the_will_while_the_nature_bearing_both_acts_remains_the_same:
  fixes earlier later :: "'stage"
    and persecuting preaching :: "'act"
    and natureAt :: "'stage \<Rightarrow> 'nature"
    and goodWill :: "'stage \<Rightarrow> bool"
    and issuedFrom :: "'act \<Rightarrow> 'stage \<Rightarrow> bool"
    and goodFruit :: "'act \<Rightarrow> bool"
  assumes sameNature: "natureAt earlier = natureAt later"
    and conversion: "\<not> goodWill earlier \<and> goodWill later"
    and fruits: "issuedFrom persecuting earlier \<and> issuedFrom preaching later"
    and goodTree: "\<forall>w t. issuedFrom w t \<longrightarrow> goodWill t \<longrightarrow> goodFruit w"
    and badTree: "\<forall>w t. issuedFrom w t \<longrightarrow> \<not> goodWill t \<longrightarrow> \<not> goodFruit w"
  shows "(\<not> goodFruit persecuting \<and> goodFruit preaching) \<and> \<not> (\<exists>classify::'nature \<Rightarrow> bool. \<forall>t. goodWill t \<longleftrightarrow> classify (natureAt t))"
  using assms by metis

lemma the_unwilling_pupils_learning_can_be_a_good_thing_without_being_well_done_by_the_pupil:
  fixes study :: "'act"
    and usefulTakenInItself compelled willing wellDone :: "'act \<Rightarrow> bool"
  assumes benefit: "usefulTakenInItself study"
    and discipline: "compelled study"
    and reluctance: "\<forall>a. compelled a \<longrightarrow> \<not> willing a"
    and manner: "\<forall>a. wellDone a \<longrightarrow> willing a"
  shows "(usefulTakenInItself study \<and> \<not> wellDone study) \<and> \<not> (\<forall>a. usefulTakenInItself a \<longrightarrow> wellDone a)"
  using assms by blast

lemma indifference_of_every_kind_would_require_a_good_token_of_what_the_other_account_calls_intrinsically_wrong:
  fixes forgery :: "'kind"
    and kindOf :: "'act \<Rightarrow> 'kind"
    and goodAim wellDone :: "'act \<Rightarrow> bool"
  assumes realizable: "\<forall>k. \<exists>a. kindOf a = k \<and> goodAim a"
    and intrinsic: "\<forall>a. kindOf a = forgery \<longrightarrow> \<not> wellDone a"
  shows "(\<exists>a. kindOf a = forgery \<and> goodAim a \<and> \<not> wellDone a) \<and> \<not> (\<forall>a. goodAim a \<longrightarrow> wellDone a)"
  using assms by blast

lemma an_apparently_worthy_use_of_a_forged_will_cannot_make_the_forgery_just_or_meritorious:
  fixes forgery :: "'act"
    and forbiddenByObject apparentBenefit permitted justlyPunished deservesPraise :: "'act \<Rightarrow> bool"
  assumes falseWill: "forbiddenByObject forgery"
    and alms: "apparentBenefit forgery"
    and standard: "\<forall>a. forbiddenByObject a \<longrightarrow> \<not> permitted a"
    and sentence: "justlyPunished forgery"
    and justice: "\<forall>a. justlyPunished a \<longrightarrow> \<not> deservesPraise a"
  shows "\<not> (\<forall>a. apparentBenefit a \<longrightarrow> permitted a) \<and> (apparentBenefit forgery \<and> \<not> permitted forgery \<and> \<not> deservesPraise forgery)"
proof -
 note limit = a_proposed_good_end_does_not_permit_every_act[where exampleAct=forgery and forbiddenByObject=forbiddenByObject and apparentGoodEnd=apparentBenefit and permitted=permitted, OF falseWill alms]
 have denied: "\<not> (\<forall>a. apparentBenefit a \<longrightarrow> permitted a)" using limit standard by blast
 show ?thesis using denied alms standard falseWill justice sentence by blast
qed

lemma a_rescue_and_a_rescue_by_these_means_receive_different_assessments_in_the_reported_account_of_the_end:
  fixes lawful illicit :: "'plan"
    and rescue :: "'end"
    and result :: "'plan \<Rightarrow> 'end"
    and worthy :: "'end \<Rightarrow> bool"
    and allowedMeans goodPlan :: "'plan \<Rightarrow> bool"
  assumes one: "result lawful = rescue"
    and two: "result illicit = rescue"
    and life: "worthy rescue"
    and choices: "allowedMeans lawful \<and> \<not> allowedMeans illicit"
    and full: "\<forall>p. goodPlan p \<longleftrightarrow> worthy (result p) \<and> allowedMeans p"
  shows "(goodPlan lawful \<and> \<not> goodPlan illicit) \<and> worthy (result illicit) \<and> \<not> (\<exists>assess::'end \<Rightarrow> bool. \<forall>p. goodPlan p \<longleftrightarrow> assess (result p))"
  using assms by metis

lemma the_converted_eater_in_the_pauline_gloss_distinguishes_a_profession_of_faith_from_acting_in_accord_with_ones_judgment:
  fixes convert :: "'person"
    and meal :: "'act"
    and professes :: "'person \<Rightarrow> bool"
    and judgesForbidden performs actsAgainstJudgment actsUnfaithfully :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
  assumes profession: "professes convert"
    and doubt: "judgesForbidden convert meal"
    and eating: "performs convert meal"
    and conscience: "\<forall>p x. judgesForbidden p x \<longrightarrow> performs p x \<longrightarrow> actsAgainstJudgment p x"
    and gloss: "\<forall>p x. actsAgainstJudgment p x \<longrightarrow> actsUnfaithfully p x"
  shows "(professes convert \<and> actsAgainstJudgment convert meal \<and> actsUnfaithfully convert meal) \<and> \<not> (\<forall>p x. actsUnfaithfully p x \<longrightarrow> \<not> professes p) \<and> \<not> (\<forall>p. professes p \<longrightarrow> (\<forall>x. performs p x \<longrightarrow> \<not> actsAgainstJudgment p x))"
  using assms by metis

lemma the_common_root_of_the_commandments_does_not_make_every_particular_transgression_the_act_of_the_same_offender:
  fixes judge :: "'person"
    and preference murder :: "'deed"
    and commits :: "'person \<Rightarrow> 'deed \<Rightarrow> bool"
    and opposesLove :: "'deed \<Rightarrow> bool"
    and offendsRoot answerableToWhole :: "'person \<Rightarrow> bool"
  assumes seating: "commits judge preference"
    and partiality: "opposesLove preference"
    and root: "\<forall>p x. commits p x \<longrightarrow> opposesLove x \<longrightarrow> offendsRoot p"
    and james: "\<forall>p. offendsRoot p \<longrightarrow> answerableToWhole p"
    and spared: "\<not> commits judge murder"
  shows "(offendsRoot judge \<and> answerableToWhole judge \<and> preference \<noteq> murder) \<and> \<not> (\<forall>p. answerableToWhole p \<longrightarrow> (\<forall>x. commits p x))"
  using assms by metis

lemma outward_observance_in_galatians_does_not_establish_the_hope_required_for_fulfilling_the_moral_law:
  fixes observance :: "'act"
    and outward fullLaw charity hopeOfEternalGoods fullyGood pleasesGod fromFaith :: "'act \<Rightarrow> bool"
  assumes rite: "outward observance"
    and withoutFaith: "\<not> fromFaith observance"
    and hopeNeedsFaith: "\<forall>x. hopeOfEternalGoods x \<longrightarrow> fromFaith x"
    and keeping: "\<forall>x. fullLaw x \<longrightarrow> charity x \<and> hopeOfEternalGoods x"
    and approval: "\<forall>x. fullyGood x \<longrightarrow> pleasesGod x"
    and necessary: "\<forall>x. pleasesGod x \<longrightarrow> fromFaith x"
  shows "(outward observance \<and> \<not> hopeOfEternalGoods observance \<and> \<not> fullLaw observance \<and> \<not> fullyGood observance) \<and> \<not> (\<forall>x. outward x \<longrightarrow> fullLaw x)"
proof -
 note restricted = the_strict_account_excludes_a_well_performed_command_without_faith[where fullyGood=fullyGood and pleasesGod=pleasesGod and fromFaith=fromFaith, OF approval necessary]
 have verdict: "\<not> fullyGood observance" using restricted withoutFaith by blast
 show ?thesis using verdict rite withoutFaith hopeNeedsFaith keeping by blast
qed

lemma the_strict_school_allows_the_kind_of_deed_and_its_performance_under_another_disposition_to_be_good:
  fixes fearful willing :: "'act"
    and alms :: "'kind"
    and kindOf :: "'act \<Rightarrow> 'kind"
    and goodKind :: "'kind \<Rightarrow> bool"
    and rightDisposition doneWell :: "'act \<Rightarrow> bool"
  assumes one: "kindOf fearful = alms"
    and two: "kindOf willing = alms"
    and kindGood: "goodKind alms"
    and fear: "\<not> rightDisposition fearful"
    and required: "\<forall>x. doneWell x \<longrightarrow> rightDisposition x"
    and free: "doneWell willing"
  shows "(goodKind (kindOf fearful) \<and> \<not> doneWell fearful) \<and> (kindOf willing = kindOf fearful \<and> doneWell willing) \<and> \<not> (\<forall>x y. kindOf x = kindOf y \<longrightarrow> doneWell x \<longrightarrow> doneWell y)"
  using assms by metis

lemma natural_pity_can_produce_the_good_of_assisting_the_neighbor_under_different_professions_without_proving_merit_for_life:
  fixes first second :: "'person"
    and gift1 gift2 :: "'act"
    and professes :: "'person \<Rightarrow> bool"
    and pityMoves :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
    and relieves useful goodWill faithDirected meritsLife :: "'act \<Rightarrow> bool"
  assumes firstProfession: "\<not> professes first"
    and secondProfession: "professes second"
    and firstMotive: "pityMoves first gift1"
    and secondMotive: "pityMoves second gift2"
    and effect: "\<forall>p x. pityMoves p x \<longrightarrow> relieves x \<and> goodWill x"
    and benefit: "\<forall>x. relieves x \<longrightarrow> useful x"
    and absence: "\<not> faithDirected gift1"
    and reward: "\<forall>x. meritsLife x \<longrightarrow> faithDirected x"
  shows "(first \<noteq> second \<and> useful gift1 \<and> goodWill gift1 \<and> useful gift2 \<and> goodWill gift2) \<and> \<not> meritsLife gift1 \<and> \<not> (\<forall>x. useful x \<longrightarrow> meritsLife x)"
proof -
 have helped: "relieves gift1" using firstMotive effect by blast
 note scope = a_useful_work_without_the_required_intention_is_not_thereby_meritorious[where relief=gift1 and meetsNeed=relieves and useful=useful and faithDirected=faithDirected and meritsLife=meritsLife, OF helped benefit absence reward]
 have other: "goodWill gift1 \<and> useful gift2 \<and> goodWill gift2" using firstMotive secondMotive effect benefit by blast
 show ?thesis using scope other firstProfession secondProfession absence reward by metis
qed

lemma the_act_unwanted_in_romans_can_follow_a_voluntary_first_fault_without_that_first_fault_being_the_unwanted_act:
  fixes first later :: "'event"
    and willed penalty performed :: "'event \<Rightarrow> bool"
    and fromFault :: "'event \<Rightarrow> 'event \<Rightarrow> bool"
  assumes original: "willed first"
    and penal: "penalty later"
    and source: "fromFault later first"
    and unwanted: "\<not> willed later"
    and pauline: "performed later"
  shows "(performed later \<and> \<not> willed later \<and> later \<noteq> first) \<and> (\<exists>e. willed e \<and> fromFault later e) \<and> \<not> (\<forall>e. penalty e \<longrightarrow> willed e)"
proof -
 note earlier = voluntariness_at_the_origin_need_not_be_a_current_choice_of_every_sufferer[where first=first and later=later and voluntary=willed and penalty=penalty and fromFault=fromFault, OF original penal source unwanted]
 show ?thesis using earlier pauline unwanted original by blast
qed

lemma the_reading_that_keeps_and_the_reading_that_refuses_both_exclude_a_compelled_movement_under_the_same_description:
  fixes keeping refusal forced :: "'motion"
    and uncompelled directedToKeep directedToRefuse directedToGain :: "'motion \<Rightarrow> bool"
    and older scholastic :: "'motion \<Rightarrow> bool"
  assumes oldMeaning: "\<forall>m. older m \<longleftrightarrow> uncompelled m \<and> (directedToKeep m \<or> directedToGain m)"
    and schoolMeaning: "\<forall>m. scholastic m \<longleftrightarrow> uncompelled m \<and> (directedToRefuse m \<or> directedToGain m)"
    and keepCase: "uncompelled keeping \<and> directedToKeep keeping"
    and refusalCase: "uncompelled refusal \<and> directedToRefuse refusal"
    and constraint: "\<not> uncompelled forced"
  shows "(older keeping \<and> scholastic refusal) \<and> (\<not> older forced \<and> \<not> scholastic forced) \<and> (\<forall>m. uncompelled m \<longrightarrow> directedToGain m \<longrightarrow> older m \<and> scholastic m)"
  using assms by metis

lemma an_ignorant_person_can_will_the_deed_that_breaks_a_precept_without_willing_it_under_the_description_of_a_breach:
  fixes agent :: "'person"
    and canRefuse forcedYields performs willingDeed knowsBreach willsAsBreach transgresses :: "'person \<Rightarrow> bool"
  assumes couldDecline: "canRefuse agent"
    and force: "\<forall>x. forcedYields x \<longrightarrow> \<not> canRefuse x"
    and deed: "performs agent"
    and choice: "\<forall>x. performs x \<longrightarrow> \<not> forcedYields x \<longrightarrow> willingDeed x"
    and ignorance: "\<not> knowsBreach agent"
    and intent: "\<forall>x. willsAsBreach x \<longrightarrow> knowsBreach x"
    and forbidden: "transgresses agent"
  shows "(willingDeed agent \<and> transgresses agent \<and> \<not> willsAsBreach agent) \<and> \<not> (\<forall>x. willingDeed x \<longrightarrow> transgresses x \<longrightarrow> willsAsBreach x)"
proof -
 note voluntary = a_person_who_can_resist_without_fault_is_not_compelled_to_yield[where agent=agent and canRefuse=canRefuse and forcedYields=forcedYields and yields=performs and willing=willingDeed, OF couldDecline force deed choice]
 show ?thesis using voluntary forbidden ignorance intent by blast
qed

lemma imputing_an_actual_fault_to_one_who_wills_it_requires_the_persons_own_act_and_a_voluntary_ground_of_imputation:
  fixes agent other :: "'person"
    and fault right :: "'act"
    and imputed performs wills :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
    and actualMortal :: "'act \<Rightarrow> bool"
  assumes ownAct: "\<forall>p x. imputed p x \<longrightarrow> performs p x"
    and responsibility: "\<forall>p x. actualMortal x \<longrightarrow> performs p x \<longrightarrow> wills p x"
    and charged: "imputed agent fault"
    and kind: "actualMortal fault"
    and bystander: "\<not> performs other fault"
    and justWill: "wills agent right"
    and innocent: "\<not> imputed agent right"
  shows "(performs agent fault \<and> wills agent fault \<and> \<not> imputed other fault) \<and> (\<forall>p x. actualMortal x \<longrightarrow> imputed p x \<longrightarrow> wills p x) \<and> \<not> (\<forall>p x. wills p x \<longrightarrow> imputed p x)"
  using assms by metis

end
