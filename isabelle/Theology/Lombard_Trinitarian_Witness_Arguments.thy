theory Lombard_Trinitarian_Witness_Arguments
  imports Lombard_Ends_Of_Love_Arguments
begin

lemma ordinary_truth_does_not_require_purity_for_divine_vision:
  fixes impure :: "'mind"
    and truth :: "'judgment"
    and knows :: "'mind \<Rightarrow> 'judgment \<Rightarrow> bool"
    and pure contemplates :: "'mind \<Rightarrow> bool"
  assumes knower: "knows impure truth"
    and unclean: "\<not> pure impure"
    and vision: "\<forall>m. contemplates m \<longrightarrow> pure m"
  shows "\<not> contemplates impure \<and> \<not> (\<forall>m t. knows m t \<longrightarrow> pure m)"
  using assms by metis

lemma begetting_distinguishes_the_two_personal_subjects:
  fixes father son :: "'person"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes origin: "begets father son"
    and irreflexive: "\<forall>p. \<not> begets p p"
  shows "father \<noteq> son"
  using assms by metis

lemma common_nature_excludes_another_divinity_for_any_pair:
  fixes divine :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and godhead :: "'nature"
  assumes unity: "\<forall>p. divine p \<longrightarrow> nature p = godhead"
  shows "\<forall>a b. divine a \<longrightarrow> divine b \<longrightarrow> nature a = nature b"
  using assms by metis

lemma a_third_person_excludes_exhaustion_by_any_chosen_pair:
  fixes father son spirit :: "'person"
    and divine :: "'person \<Rightarrow> bool"
  assumes f: "divine father"
    and s: "divine son"
    and h: "divine spirit"
    and fs: "father \<noteq> son"
    and fh: "father \<noteq> spirit"
    and sh: "son \<noteq> spirit"
  shows "(\<exists>p. divine p \<and> p \<noteq> father \<and> p \<noteq> son) \<and> (\<exists>p. divine p \<and> p \<noteq> father \<and> p \<noteq> spirit) \<and> (\<exists>p. divine p \<and> p \<noteq> son \<and> p \<noteq> spirit)"
  using assms by metis

lemma neither_a_later_person_nor_an_alien_divinity:
  fixes p :: "'person"
    and later recent differentDivinity alien :: "'person \<Rightarrow> bool"
  assumes noRecent: "\<not> recent p"
    and noAlien: "\<not> alien p"
    and date: "\<forall>x. later x \<longrightarrow> recent x"
    and foreignness: "\<forall>x. differentDivinity x \<longrightarrow> alien x"
  shows "\<not> later p \<and> \<not> differentDivinity p"
  using assms by metis

lemma priority_to_every_creature_excludes_being_a_creature:
  fixes wisdom :: "'being"
    and creature :: "'being \<Rightarrow> bool"
    and prior :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes beforeAll: "\<forall>x. creature x \<longrightarrow> prior wisdom x"
    and irreflexive: "\<forall>x. \<not> prior x x"
  shows "\<not> creature wisdom"
  using assms by metis

lemma the_words_with_god_and_god_distinguish_person_and_nature:
  fixes word father :: "'person"
    and withAnother :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and godhead :: "'nature"
  assumes withGod: "withAnother word father"
    and withDistinct: "\<forall>p. \<not> withAnother p p"
    and isGod: "nature word = godhead"
    and fatherGod: "nature father = godhead"
  shows "word \<noteq> father \<and> nature word = nature father"
  using assms by metis

lemma a_temporal_birth_and_an_eternal_origin_can_belong_to_the_same_person_in_different_respects:
  fixes word :: "'person"
    and fromBethlehem eternalBirth :: "'origin"
    and belongs :: "'origin \<Rightarrow> 'person \<Rightarrow> bool"
    and temporal :: "'origin \<Rightarrow> bool"
  assumes birth: "belongs fromBethlehem word"
    and generation: "belongs eternalBirth word"
    and time: "temporal fromBethlehem"
    and eternal: "\<not> temporal eternalBirth"
  shows "\<exists>p. belongs fromBethlehem p \<and> belongs eternalBirth p \<and> fromBethlehem \<noteq> eternalBirth"
  using assms by metis

lemma distinct_appropriations_do_not_multiply_the_recipient_of_glory:
  fixes father son spirit :: "'person"
    and recipient :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes first: "nature father = recipient"
    and second: "nature son = recipient"
    and third: "nature spirit = recipient"
  shows "nature father = nature son \<and> nature son = nature spirit"
  using assms by metis

lemma the_plural_in_genesis_can_be_read_of_persons_while_the_creator_is_one:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and deity :: "'nature"
    and signified :: "'person \<Rightarrow> bool"
  assumes fatherRef: "signified father"
    and sonRef: "signified son"
    and persons: "father \<noteq> son"
    and oneGod: "\<forall>p. signified p \<longrightarrow> nature p = deity"
  shows "(\<exists>p q. signified p \<and> signified q \<and> p \<noteq> q) \<and> \<not> (\<exists>p q. signified p \<and> signified q \<and> nature p \<noteq> nature q)"
  using assms by metis

lemma the_two_pauline_titles_name_one_spirit_in_relation_to_distinct_persons:
  fixes father son spirit raiser :: "'person"
    and begets spiritOf raises :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes generation: "begets father son"
    and personalOrigin: "\<forall>p. \<not> begets p p"
    and galatians: "spiritOf spirit son"
    and romans: "raises raiser son \<and> spiritOf spirit raiser"
    and identification: "raiser = father"
  shows "raises father son \<and> (spiritOf spirit father \<and> spiritOf spirit son) \<and> father \<noteq> son \<and> \<not> (\<forall>p q. spiritOf spirit p \<longrightarrow> spiritOf spirit q \<longrightarrow> p = q)"
proof -
 have distinct: "father \<noteq> son"
   by (rule begetting_distinguishes_the_two_personal_subjects[where father=father and son=son and begets=begets, OF generation personalOrigin])
 show ?thesis using distinct galatians romans identification by blast
qed

lemma scriptural_warrant_for_a_doctrine_does_not_depend_on_every_hearer_finding_its_defense:
  fixes article :: "'claim"
    and questioner learner :: "'reader"
    and scripturallyAttested heldInFaith :: "'claim \<Rightarrow> bool"
    and graspsDefense :: "'reader \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes authority: "scripturallyAttested article"
    and warrant: "\<forall>x. scripturallyAttested x \<longrightarrow> heldInFaith x"
    and limited: "\<not> graspsDefense questioner article"
    and instruction: "graspsDefense learner article"
  shows "heldInFaith article \<and> (\<exists>r. graspsDefense r article) \<and> \<not> (\<forall>x. heldInFaith x \<longrightarrow> (\<forall>r. graspsDefense r x)) \<and> learner \<noteq> questioner"
  using assms by metis

lemma the_psalms_predication_of_generation_and_isaiahs_question_do_not_require_a_temporal_beginning_or_exhaustive_explanation:
  fixes father son :: "'person"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and existsAt :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
    and begins :: "'person \<Rightarrow> bool"
    and exhaustivelyExplains :: "'reader \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes address: "begets father son"
    and noSelf: "\<forall>p. \<not> begets p p"
    and eternal: "\<forall>t. existsAt son t"
    and temporal: "\<forall>p. begins p \<longrightarrow> (\<exists>t. \<not> existsAt p t)"
    and ineffable: "\<forall>r. \<not> exhaustivelyExplains r father son"
  shows "father \<noteq> son \<and> \<not> begins son \<and> (begets father son \<and> \<not> (\<exists>r. exhaustivelyExplains r father son))"
proof -
 have persons: "father \<noteq> son" by (rule begetting_distinguishes_the_two_personal_subjects[where father=father and son=son and begets=begets, OF address noSelf])
 show ?thesis using persons address eternal temporal ineffable by blast
qed

lemma the_three_heavenly_witnesses_support_essential_unity_on_lombards_stated_reading:
  fixes father word spirit :: "'person"
    and testifies :: "'person \<Rightarrow> 'witnessed"
    and nature :: "'person \<Rightarrow> 'nature"
    and godhead :: "'nature"
    and divine :: "'person \<Rightarrow> bool"
  assumes distinct: "father \<noteq> word"
    and witness: "testifies father = testifies word \<and> testifies word = testifies spirit"
    and three: "divine father \<and> divine word \<and> divine spirit"
    and unity: "\<forall>p. divine p \<longrightarrow> nature p = godhead"
  shows "(nature father = nature word \<and> nature word = nature spirit) \<and> testifies father = testifies spirit \<and> (\<exists>mark::'person \<Rightarrow> 'person. testifies father = testifies word \<and> mark father \<noteq> mark word)"
proof -
 have common: "\<forall>a b. divine a \<longrightarrow> divine b \<longrightarrow> nature a = nature b"
    by (rule common_nature_excludes_another_divinity_for_any_pair[OF unity])
 have personal: "\<exists>mark::'person \<Rightarrow> 'person. testifies father = testifies word \<and> mark father \<noteq> mark word"
    by (rule exI[where x="\<lambda>p. p"]; use distinct witness in simp)
 show ?thesis using common three witness personal by metis
qed

lemma the_counterexample_to_undifferentiated_knowledge_leaves_open_a_purity_condition_for_its_specified_object_and_mode:
  fixes impure :: "'mind"
    and ordinary highest :: "'judgment"
    and natural vision :: "'mode"
    and knows :: "'mind \<Rightarrow> 'judgment \<Rightarrow> 'mode \<Rightarrow> bool"
    and pure :: "'mind \<Rightarrow> bool"
  assumes instanceOfKnowledge: "knows impure ordinary natural"
    and unclean: "\<not> pure impure"
    and scopedVision: "\<forall>m. knows m highest vision \<longrightarrow> pure m"
  shows "(\<forall>m. knows m highest vision \<longrightarrow> pure m) \<and> \<not> (\<forall>m t s. knows m t s \<longrightarrow> pure m) \<and> \<not> (ordinary = highest \<and> natural = vision)"
proof -
 note narrower = ordinary_truth_does_not_require_purity_for_divine_vision[where impure=impure and truth=ordinary and knows="\<lambda>m t. knows m t natural" and pure=pure and contemplates="\<lambda>m. knows m highest vision", OF instanceOfKnowledge unclean scopedVision]
 show ?thesis using narrower scopedVision instanceOfKnowledge by auto
qed

lemma danger_of_error_difficulty_of_inquiry_and_fruit_of_discovery_give_distinct_reasons_for_care_in_teaching_the_trinity:
  fixes trinity dangerExample difficultExample fruitfulExample :: "'topic"
    and danger difficulty fruit :: "'topic \<Rightarrow> nat"
    and caution attention search :: "'topic \<Rightarrow> bool"
  assumes risk: "\<forall>t. danger t \<le> danger trinity"
    and labor: "\<forall>t. difficulty t \<le> difficulty trinity"
    and reward: "\<forall>t. fruit t \<le> fruit trinity"
    and benchmarks: "caution dangerExample \<and> attention difficultExample \<and> search fruitfulExample"
    and care: "\<forall>x y. caution x \<longrightarrow> danger x \<le> danger y \<longrightarrow> caution y"
    and study: "\<forall>x y. attention x \<longrightarrow> difficulty x \<le> difficulty y \<longrightarrow> attention y"
    and pursuit: "\<forall>x y. search x \<longrightarrow> fruit x \<le> fruit y \<longrightarrow> search y"
  shows "caution trinity \<and> attention trinity \<and> search trinity"
  using assms by metis

lemma augustines_reader_may_have_to_correct_his_own_assertion_on_one_question_and_call_back_the_author_on_another:
  fixes reader writer :: "'person"
    and first second :: "'claim"
    and asserts seesError :: "'person \<Rightarrow> 'claim \<Rightarrow> bool"
    and callsForCorrectionOf :: "'person \<Rightarrow> 'person \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes distinct: "reader \<noteq> writer"
    and firstError: "asserts reader first \<and> seesError reader first"
    and secondError: "asserts writer second \<and> seesError reader second"
    and correction: "\<forall>x p. asserts x p \<longrightarrow> seesError reader p \<longrightarrow> callsForCorrectionOf reader x p"
  shows "(callsForCorrectionOf reader reader first \<and> callsForCorrectionOf reader writer second) \<and> \<not> (\<forall>p x. callsForCorrectionOf reader x p \<longrightarrow> x = reader) \<and> \<not> (\<forall>p x. callsForCorrectionOf reader x p \<longrightarrow> x = writer)"
  using assms by metis

lemma the_plural_verb_counts_the_two_subjects_of_generation_while_the_singular_predicate_names_their_one_nature:
  fixes father son :: "'person"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and divine named :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and godhead :: "'nature"
  assumes origin: "begets father son"
    and irreflexive: "\<forall>p. \<not> begets p p"
    and both: "divine father \<and> divine son"
    and unity: "\<forall>p. divine p \<longrightarrow> nature p = godhead"
    and subjects: "\<forall>p. named p \<longleftrightarrow> p = father \<or> p = son"
  shows "(\<exists>p q. named p \<and> named q \<and> p \<noteq> q) \<and> (\<forall>p q. named p \<longrightarrow> named q \<longrightarrow> nature p = nature q) \<and> \<not> (\<exists>p. \<forall>q. named q \<longrightarrow> q = p)"
proof -
 note apart = begetting_distinguishes_the_two_personal_subjects[where father=father and son=son and begets=begets, OF origin irreflexive]
 note shared = common_nature_excludes_another_divinity_for_any_pair[where divine=divine and nature=nature and godhead=godhead, OF unity]
 show ?thesis using apart shared both subjects by metis
qed

lemma the_two_phrases_about_the_strength_of_the_heavens_can_name_one_work_of_father_son_and_spirit:
  fixes father son spirit :: "'person"
    and firming givingStrength :: "'work"
    and performs :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and worksThrough :: "'person \<Rightarrow> 'person \<Rightarrow> 'work \<Rightarrow> bool"
  assumes word: "performs son firming"
    and breath: "performs spirit givingStrength"
    and oneEffect: "firming = givingStrength"
    and mediation: "worksThrough father son firming"
    and throughSpirit: "worksThrough father spirit givingStrength"
    and agency: "\<forall>x y e. worksThrough x y e \<longrightarrow> performs x e"
    and distinction: "son \<noteq> spirit"
  shows "(performs father firming \<and> performs son firming \<and> performs spirit firming) \<and> (worksThrough father son firming \<and> worksThrough father spirit firming) \<and> \<not> (\<forall>x y e. performs x e \<longrightarrow> performs y e \<longrightarrow> x = y)"
  using assms by metis

lemma attributing_all_their_strength_to_the_spirit_excludes_the_reading_of_a_merely_supplementary_gift:
  fixes manifest received independentlySupplied :: "'strength \<Rightarrow> bool"
    and sample :: "'strength"
  assumes actual: "manifest sample"
    and allStrength: "\<forall>x. manifest x \<longrightarrow> received x"
    and own: "\<forall>x. independentlySupplied x \<longrightarrow> manifest x"
    and independence: "\<forall>x. independentlySupplied x \<longrightarrow> \<not> received x"
  shows "received sample \<and> \<not> (\<exists>x. independentlySupplied x) \<and> \<not> (\<exists>x. manifest x \<and> \<not> received x)"
  using assms by metis

lemma a_fugitive_cannot_escape_the_spirit_by_moving_to_any_place_within_the_world_the_spirit_fills:
  fixes fugitive :: "'person"
    and heaven depths :: "'place"
    and withinWorld present :: "'place \<Rightarrow> bool"
    and reachable escapesAt :: "'person \<Rightarrow> 'place \<Rightarrow> bool"
  assumes heights: "withinWorld heaven"
    and depth: "withinWorld depths"
    and filled: "\<forall>l. withinWorld l \<longrightarrow> present l"
    and travel: "\<forall>p l. reachable p l \<longrightarrow> withinWorld l"
    and evasion: "\<forall>p l. escapesAt p l \<longrightarrow> reachable p l \<and> \<not> present l"
  shows "(present heaven \<and> present depths) \<and> \<not> (\<exists>l. escapesAt fugitive l) \<and> (\<forall>l. reachable fugitive l \<longrightarrow> present l)"
  using assms by metis

lemma the_spirits_flight_from_deceit_is_compatible_with_inescapable_presence_at_the_deceivers_location:
  fixes deceiver :: "'person"
    and heaven depths dwelling :: "'place"
    and withinWorld present :: "'place \<Rightarrow> bool"
    and reachable escapesAt :: "'person \<Rightarrow> 'place \<Rightarrow> bool"
    and deceitful enjoysDiscipline :: "'person \<Rightarrow> bool"
  assumes heights: "withinWorld heaven"
    and depth: "withinWorld depths"
    and filled: "\<forall>l. withinWorld l \<longrightarrow> present l"
    and travel: "\<forall>p l. reachable p l \<longrightarrow> withinWorld l"
    and evasion: "\<forall>p l. escapesAt p l \<longrightarrow> reachable p l \<and> \<not> present l"
    and home: "reachable deceiver dwelling"
    and deceit: "deceitful deceiver"
    and incompatible: "\<forall>p. deceitful p \<longrightarrow> \<not> enjoysDiscipline p"
  shows "(present dwelling \<and> \<not> enjoysDiscipline deceiver) \<and> \<not> (\<exists>l. escapesAt deceiver l) \<and> \<not> (\<forall>p l. reachable p l \<longrightarrow> present l \<longrightarrow> enjoysDiscipline p)"
proof -
 note flight = a_fugitive_cannot_escape_the_spirit_by_moving_to_any_place_within_the_world_the_spirit_fills[where fugitive=deceiver and heaven=heaven and depths=depths and withinWorld=withinWorld and present=present and reachable=reachable and escapesAt=escapesAt, OF heights depth filled travel evasion]
 show ?thesis using flight home deceit incompatible by blast
qed

lemma being_borne_above_the_waters_can_express_a_divine_eminence_shared_by_the_three_without_locating_the_spirit_as_a_body:
  fixes father son spirit :: "'person"
    and divine bodilyAbove :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and godhead :: "'nature"
    and eminent :: "'nature \<Rightarrow> bool"
  assumes persons: "divine father \<and> divine son \<and> divine spirit"
    and unity: "\<forall>p. divine p \<longrightarrow> nature p = godhead"
    and supreme: "eminent (nature spirit)"
    and incorporeal: "\<forall>p. divine p \<longrightarrow> \<not> bodilyAbove p"
  shows "(eminent (nature father) \<and> eminent (nature son) \<and> eminent (nature spirit)) \<and> (\<not> bodilyAbove father \<and> \<not> bodilyAbove son \<and> \<not> bodilyAbove spirit)"
proof -
 note shared = common_nature_excludes_another_divinity_for_any_pair[where divine=divine and nature=nature and godhead=godhead, OF unity]
 show ?thesis using shared persons supreme incorporeal by metis
qed

lemma mentioning_the_waters_before_the_spirit_in_the_sentence_gives_a_term_of_comparison_without_making_it_the_spirits_support:
  fixes spirit waters :: "'reality"
    and mentioned :: "'reality \<Rightarrow> nat"
    and above needs :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and selfSufficient :: "'reality \<Rightarrow> bool"
  assumes narration: "mentioned waters < mentioned spirit"
    and exceeds: "above spirit waters"
    and fullness: "selfSufficient spirit"
    and independent: "\<forall>x y. selfSufficient x \<longrightarrow> \<not> needs x y"
  shows "(mentioned waters < mentioned spirit \<and> above spirit waters \<and> \<not> needs spirit waters) \<and> \<not> (\<forall>x y. mentioned y < mentioned x \<longrightarrow> above x y \<longrightarrow> needs x y)"
  using assms by metis

lemma the_heading_on_the_holy_spirit_and_hilarys_reading_of_the_anointer_do_not_give_isaiahs_title_one_unvarying_referent:
  fixes catalog hilary :: "'reading"
    and father holySpirit :: "'person"
    and referent :: "'reading \<Rightarrow> 'person"
  assumes prophetic: "referent catalog = holySpirit"
    and anointer: "referent hilary = father"
    and personal: "father \<noteq> holySpirit"
  shows "catalog \<noteq> hilary \<and> referent catalog \<noteq> referent hilary \<and> \<not> (\<exists>p. \<forall>r. referent r = p)"
  using assms by metis

lemma the_serpents_two_uses_of_elohim_do_not_force_one_grammatical_number_for_both_renderings:
  fixes first comparison :: "'occurrence"
    and elohim :: "'form"
    and singular plural :: "'number"
    and head :: "'occurrence \<Rightarrow> 'form"
    and rendered :: "'occurrence \<Rightarrow> 'number"
    and renderingRule :: "'form \<Rightarrow> 'number"
  assumes firstWord: "head first = elohim"
    and comparisonHead: "head comparison = elohim"
    and knows: "rendered first = singular"
    and asGods: "rendered comparison = plural"
    and different: "singular \<noteq> plural"
  shows "(head first = head comparison \<and> rendered first \<noteq> rendered comparison) \<and> \<not> (\<forall>x. rendered x = renderingRule (head x))"
  using assms by metis

lemma the_two_animals_supply_a_textual_ground_for_the_figure_only_in_the_witness_that_names_them:
  fixes greek vulgate :: "'witness"
    and namesTwoAnimals usesAnimalFigure :: "'witness \<Rightarrow> bool"
  assumes living: "namesTwoAnimals greek"
    and years: "\<not> namesTwoAnimals vulgate"
    and reading: "usesAnimalFigure greek"
    and literalBasis: "\<forall>w. usesAnimalFigure w \<longrightarrow> namesTwoAnimals w"
  shows "(usesAnimalFigure greek \<and> \<not> usesAnimalFigure vulgate) \<and> greek \<noteq> vulgate"
  using assms by metis

lemma the_two_arms_can_signify_distinct_testaments_while_the_coal_signifies_the_one_truth_they_jointly_deliver:
  fixes left right :: "'arm"
    and old newBook :: "'testament"
    and coal :: "'content"
    and signifies :: "'arm \<Rightarrow> 'testament"
    and delivers :: "'testament \<Rightarrow> 'content"
  assumes first: "signifies left = old"
    and second: "signifies right = newBook"
    and books: "old \<noteq> newBook"
    and oldWitness: "delivers old = coal"
    and newWitness: "delivers newBook = coal"
  shows "(left \<noteq> right \<and> delivers (signifies left) = delivers (signifies right)) \<and> \<not> (\<forall>p q. delivers p = delivers q \<longrightarrow> p = q)"
  using assms by metis

lemma the_one_coal_and_two_arms_allow_the_comparison_of_the_testaments_to_survive_a_different_text_of_habakkuk:
  fixes vulgate :: "'witness"
    and left right :: "'arm"
    and old newBook :: "'testament"
    and coal :: "'content"
    and namesAnimals byAnimals :: "'witness \<Rightarrow> bool"
    and signifies :: "'arm \<Rightarrow> 'testament"
    and delivers :: "'testament \<Rightarrow> 'content"
  assumes years: "\<not> namesAnimals vulgate"
    and ground: "\<forall>w. byAnimals w \<longrightarrow> namesAnimals w"
    and first: "signifies left = old"
    and second: "signifies right = newBook"
    and books: "old \<noteq> newBook"
    and oldWitness: "delivers old = coal"
    and newWitness: "delivers newBook = coal"
  shows "\<not> byAnimals vulgate \<and> left \<noteq> right \<and> delivers (signifies left) = delivers (signifies right)"
proof -
 note tongs = the_two_arms_can_signify_distinct_testaments_while_the_coal_signifies_the_one_truth_they_jointly_deliver[where left=left and right=right and old=old and newBook=newBook and coal=coal and signifies=signifies and delivers=delivers, OF first second books oldWitness newWitness]
 show ?thesis using tongs years ground by blast
qed

lemma the_two_readings_of_the_divine_title_agree_about_power_while_the_direct_designation_of_nature_varies:
  fixes master critical :: "'witness"
    and nature majesty power :: "'reading"
    and first second :: "'witness \<Rightarrow> 'reading"
    and supports :: "'reading \<Rightarrow> bool"
  assumes names: "first master = nature \<and> first critical = majesty"
    and difference: "nature \<noteq> majesty"
    and agreement: "second master = power \<and> second critical = power"
    and common: "supports power"
  shows "(first master \<noteq> first critical \<and> second master = second critical) \<and> (supports (second master) \<and> supports (second critical)) \<and> \<not> (\<forall>w. first w = nature)"
  using assms by metis

lemma the_prohibition_of_other_gods_and_the_profession_of_one_god_have_different_force:
  fixes lord idol :: "'being"
    and divine worshipped permitted :: "'being \<Rightarrow> bool"
  assumes shema: "\<forall>x. divine x \<longleftrightarrow> x = lord"
    and decalogue: "\<forall>x. permitted x \<longrightarrow> x = lord"
    and other: "idol \<noteq> lord"
    and practice: "worshipped idol"
  shows "(\<not> divine idol \<and> \<not> permitted idol) \<and> (\<forall>x. divine x \<longrightarrow> x = lord) \<and> \<not> (\<forall>x. worshipped x \<longrightarrow> divine x)"
  using assms by metis

lemma the_singular_self_designation_and_title_can_bear_on_one_nature_despite_the_personal_plural_in_another_passage:
  fixes father son :: "'person"
    and godhead :: "'nature"
    and exodus song psalm :: "'text"
    and divine :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and singular :: "'text \<Rightarrow> bool"
    and designates :: "'text \<Rightarrow> 'nature"
  assumes persons: "divine father \<and> divine son"
    and distinct: "father \<noteq> son"
    and unity: "\<forall>p. divine p \<longrightarrow> nature p = godhead"
    and forms: "singular exodus \<and> singular song \<and> singular psalm"
    and reading: "\<forall>t. singular t \<longrightarrow> designates t = godhead"
  shows "(designates exodus = designates song \<and> designates song = designates psalm) \<and> nature father = nature son \<and> \<not> (\<forall>p q. divine p \<longrightarrow> divine q \<longrightarrow> p = q)"
proof -
 note shared = common_nature_excludes_another_divinity_for_any_pair[where divine=divine and nature=nature and godhead=godhead, OF unity]
 show ?thesis using shared persons distinct forms reading by metis
qed

lemma hilarys_appeal_to_a_companion_and_to_a_common_image_excludes_solitude_and_an_alien_nature_by_different_premises:
  fixes speaker other :: "'person"
    and model :: "'image"
    and partners :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and exemplar :: "'person \<Rightarrow> 'image"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes withAnother: "partners speaker other"
    and noOwnPartner: "\<forall>p. \<not> partners p p"
    and one: "exemplar speaker = model \<and> exemplar other = model"
    and noAlien: "\<forall>p q. exemplar p = exemplar q \<longrightarrow> nature p = nature q"
  shows "(speaker \<noteq> other \<and> nature speaker = nature other) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> p = q) \<and> \<not> (\<forall>p q. partners p q \<longrightarrow> exemplar p \<noteq> exemplar q)"
  using assms by metis

lemma removing_solitude_does_not_require_positing_a_fourth_bearer_in_addition_to_the_three_persons:
  fixes father son spirit :: "'person"
    and divine :: "'person \<Rightarrow> bool"
  assumes three: "\<forall>p. divine p \<longleftrightarrow> p = father \<or> p = son \<or> p = spirit"
    and fs: "father \<noteq> son"
    and fh: "father \<noteq> spirit"
    and sh: "son \<noteq> spirit"
  shows "(\<exists>p. divine p \<and> p \<noteq> father \<and> p \<noteq> son) \<and> (\<exists>p. divine p \<and> p \<noteq> father \<and> p \<noteq> spirit) \<and> (\<exists>p. divine p \<and> p \<noteq> son \<and> p \<noteq> spirit) \<and> \<not> (\<exists>p. divine p \<and> p \<noteq> father \<and> p \<noteq> son \<and> p \<noteq> spirit)"
proof -
 have persons: "divine father" "divine son" "divine spirit" using three by blast+
 note pair = a_third_person_excludes_exhaustion_by_any_chosen_pair[where father=father and son=son and spirit=spirit and divine=divine, OF persons fs fh sh]
 show ?thesis using pair three by blast
qed

lemma the_three_acclamations_in_the_psalm_and_in_isaiah_have_different_singular_endings_and_one_referent_on_this_reading:
  fixes psalm isaiah :: "'poem"
    and father son spirit :: "'person"
    and divinity :: "'nature"
    and acclaims :: "'poem \<Rightarrow> 'person \<Rightarrow> bool"
    and closing :: "'poem \<Rightarrow> 'nature"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes psalter: "acclaims psalm father \<and> acclaims psalm son \<and> acclaims psalm spirit"
    and seraph: "acclaims isaiah father \<and> acclaims isaiah son \<and> acclaims isaiah spirit"
    and ends: "closing psalm = divinity \<and> closing isaiah = divinity"
    and reading: "\<forall>song p. acclaims song p \<longrightarrow> nature p = closing song"
    and distinct: "father \<noteq> son"
  shows "(closing psalm = closing isaiah \<and> nature father = nature son \<and> nature son = nature spirit) \<and> (\<exists>p q. acclaims isaiah p \<and> acclaims isaiah q \<and> p \<noteq> q) \<and> (\<exists>p. acclaims psalm p \<and> acclaims isaiah p \<and> nature p = divinity)"
  using assms by metis

lemma lombard_extends_the_psalms_exclusion_of_recency_and_foreignness_to_the_spirit_by_adding_a_different_personal_origin:
  fixes son spirit :: "'person"
    and born proceeds later recent different alien :: "'person \<Rightarrow> bool"
  assumes origins: "born son \<and> proceeds spirit"
    and kinship: "\<forall>p. (born p \<or> proceeds p) \<longrightarrow> \<not> alien p"
    and psalm: "\<not> recent son \<and> \<not> recent spirit"
    and date: "\<forall>p. later p \<longrightarrow> recent p"
    and foreign: "\<forall>p. different p \<longrightarrow> alien p"
  shows "(\<not> later son \<and> \<not> different son) \<and> (\<not> later spirit \<and> \<not> different spirit) \<and> (\<not> alien son \<and> \<not> alien spirit)"
proof -
 have kin: "\<not> alien son" "\<not> alien spirit" using origins kinship by blast+
 note rule = neither_a_later_person_nor_an_alien_divinity[where later=later and recent=recent and differentDivinity=different and alien=alien]
 show ?thesis using rule kin psalm date foreign by blast
qed

lemma wisdoms_presence_in_the_making_of_every_creature_is_distinct_from_her_eternal_generation_from_the_father:
  fixes wisdom father heavens :: "'being"
    and creature :: "'being \<Rightarrow> bool"
    and prior orders withFather generatedFrom :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes saying: "\<forall>x. creature x \<longrightarrow> prior wisdom x"
    and noSelf: "\<forall>x. \<not> prior x x"
    and works: "creature heavens"
    and companion: "\<forall>x. creature x \<longrightarrow> orders wisdom x \<and> withFather wisdom father"
    and birth: "generatedFrom wisdom father"
    and noBirthOfSelf: "\<forall>x. \<not> generatedFrom x x"
  shows "(\<not> creature wisdom \<and> prior wisdom heavens \<and> orders wisdom heavens) \<and> (withFather wisdom father \<and> generatedFrom wisdom father \<and> wisdom \<noteq> father)"
proof -
 note beyond = priority_to_every_creature_excludes_being_a_creature[where wisdom=wisdom and creature=creature and prior=prior, OF saying noSelf]
 show ?thesis using beyond saying works companion birth noBirthOfSelf by metis
qed

lemma johns_initial_verb_and_its_personal_complement_supply_distinct_grounds_for_eternal_presence_and_personal_distinction:
  fixes word father :: "'person"
    and inPrinciple :: "'beg \<Rightarrow> bool"
    and withAt :: "'person \<Rightarrow> 'person \<Rightarrow> 'beg \<Rightarrow> bool"
    and withAnother :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and godhead :: "'nature"
  assumes origins: "\<forall>b. inPrinciple b \<longrightarrow> withAt word father b"
    and withGod: "withAnother word father"
    and personal: "\<forall>p. \<not> withAnother p p"
    and same: "nature word = godhead \<and> nature father = godhead"
  shows "(word \<noteq> father \<and> nature word = nature father) \<and> \<not> (\<exists>b. inPrinciple b \<and> \<not> withAt word father b)"
proof -
 note first = the_words_with_god_and_god_distinguish_person_and_nature[where word=word and father=father and withAnother=withAnother and nature=nature and godhead=godhead]
 show ?thesis using first withGod personal same origins by blast
qed

lemma the_singular_reading_of_pauls_doxology_survives_in_the_quotation_even_when_the_repeated_final_pronoun_is_plural:
  fixes magister scta :: "'witness"
    and father son spirit :: "'person"
    and deity :: "'nature"
    and quoteSingular glossSingular :: "'witness \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes quotations: "quoteSingular magister \<and> quoteSingular scta"
    and comment: "glossSingular magister \<and> \<not> glossSingular scta"
    and reading: "nature father = deity \<and> nature son = deity \<and> nature spirit = deity"
  shows "(nature father = nature son \<and> nature son = nature spirit) \<and> (\<exists>w. quoteSingular w \<and> \<not> glossSingular w) \<and> (\<exists>w. quoteSingular w \<and> glossSingular w) \<and> magister \<noteq> scta"
proof -
 note one = distinct_appropriations_do_not_multiply_the_recipient_of_glory[where father=father and son=son and spirit=spirit and recipient=deity and nature=nature]
 show ?thesis using one reading quotations comment by metis
qed

lemma the_perfection_of_the_one_begotten_and_the_unity_of_nature_do_not_entail_that_the_persons_are_confused:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and power :: "'person \<Rightarrow> 'power"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and perfect :: "'person \<Rightarrow> bool"
  assumes generation: "begets father son"
    and noSelf: "\<forall>p. \<not> begets p p"
    and fatherPerfect: "perfect father"
    and likeness: "\<forall>p q. begets p q \<longrightarrow> perfect p \<longrightarrow> perfect q"
    and onePower: "power father = power son"
    and oneNature: "nature father = nature son"
  shows "(perfect father \<and> perfect son \<and> father \<noteq> son) \<and> (power father = power son \<and> nature father = nature son) \<and> \<not> (\<forall>p q. perfect p \<longrightarrow> perfect q \<longrightarrow> nature p = nature q \<longrightarrow> p = q)"
proof -
 note other = begetting_distinguishes_the_two_personal_subjects[where father=father and son=son and begets=begets, OF generation noSelf]
 show ?thesis using other fatherPerfect likeness generation onePower oneNature by blast
qed

lemma shared_certainty_and_shared_hesitation_call_for_different_actions_within_the_same_inquiry:
  fixes reader author :: "'person"
    and settled doubtful :: "'claim"
    and certain hesitates :: "'person \<Rightarrow> 'claim \<Rightarrow> bool"
    and proceed inquire :: "'claim \<Rightarrow> bool"
  assumes known: "certain reader settled \<and> certain author settled"
    and openCase: "hesitates reader doubtful \<and> hesitates author doubtful"
    and assertion: "\<forall>c. certain reader c \<longrightarrow> certain author c \<longrightarrow> proceed c"
    and investigation: "\<forall>c. hesitates reader c \<longrightarrow> hesitates author c \<longrightarrow> inquire c"
    and opposed: "\<forall>p c. hesitates p c \<longrightarrow> \<not> certain p c"
  shows "(proceed settled \<and> inquire doubtful) \<and> settled \<noteq> doubtful \<and> \<not> (\<forall>c. hesitates reader c \<longrightarrow> certain author c)"
  using assms by metis

lemma the_inseparable_equality_of_the_spirit_with_father_and_son_is_compatible_with_distinguishing_him_from_each:
  fixes father son spirit :: "'person"
    and divine :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and deity :: "'nature"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes allThree: "divine father \<and> divine son \<and> divine spirit"
    and one: "\<forall>p. divine p \<longrightarrow> nature p = deity"
    and generation: "begets father son"
    and noSelf: "\<forall>p. \<not> begets p p"
    and spiritProper: "spirit \<noteq> father \<and> spirit \<noteq> son"
  shows "(father \<noteq> son \<and> spirit \<noteq> father \<and> spirit \<noteq> son) \<and> (nature spirit = nature father \<and> nature spirit = nature son) \<and> \<not> (\<forall>p q. divine p \<longrightarrow> divine q \<longrightarrow> nature p = nature q \<longrightarrow> p = q)"
proof -
 note fs = begetting_distinguishes_the_two_personal_subjects[where father=father and son=son and begets=begets, OF generation noSelf]
 note common = common_nature_excludes_another_divinity_for_any_pair[where divine=divine and nature=nature and godhead=deity, OF one]
 show ?thesis using fs common allThree spiritProper by blast
qed

lemma the_two_verbal_forms_in_the_rule_for_teaching_specify_the_same_priority_with_different_claims_about_its_completion:
  fixes magister scta :: "'witness"
    and scripture defence :: "'stage"
    and precedes :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
    and requiresStage reportsCompleted :: "'witness \<Rightarrow> 'stage \<Rightarrow> bool"
    and prescribesOrder :: "'witness \<Rightarrow> 'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes duty: "requiresStage magister scripture"
    and past: "reportsCompleted scta scripture"
    and distinction: "\<not> reportsCompleted magister scripture"
    and plan: "precedes scripture defence"
    and shared: "\<forall>w. (requiresStage w scripture \<or> reportsCompleted w scripture) \<longrightarrow> precedes scripture defence \<longrightarrow> prescribesOrder w scripture defence"
  shows "(prescribesOrder magister scripture defence \<and> prescribesOrder scta scripture defence) \<and> (reportsCompleted scta scripture \<and> \<not> reportsCompleted magister scripture) \<and> magister \<noteq> scta"
  using assms by metis

lemma the_personal_readings_of_god_and_beginning_in_genesis_do_not_require_the_verb_of_creation_to_be_plural:
  fixes father son :: "'person"
    and god beginning :: "'expression"
    and signifies :: "'expression \<Rightarrow> 'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and actsWith :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes personal: "father \<noteq> son"
    and titles: "signifies god = father \<and> signifies beginning = son"
    and shared: "nature father = nature son"
    and creative: "actsWith father son"
  shows "(signifies god \<noteq> signifies beginning \<and> nature (signifies god) = nature (signifies beginning)) \<and> actsWith (signifies god) (signifies beginning) \<and> god \<noteq> beginning"
  using assms by metis

lemma changing_our_hearts_to_your_hearts_in_the_galatians_witness_changes_the_recipients_without_changing_the_spirit_sent:
  fixes master vulgate :: "'text"
    and son spirit :: "'person"
    and ours yours :: "'group"
    and recipient :: "'text \<Rightarrow> 'group"
    and sent :: "'person \<Rightarrow> 'group \<Rightarrow> bool"
    and spiritOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes forms: "recipient master = ours \<and> recipient vulgate = yours"
    and distinct: "ours \<noteq> yours"
    and mission: "\<forall>t. sent spirit (recipient t)"
    and title: "spiritOf spirit son"
  shows "(sent spirit ours \<and> sent spirit yours \<and> spiritOf spirit son) \<and> recipient master \<noteq> recipient vulgate \<and> \<not> (\<forall>t. recipient t = ours)"
  using assms by metis

end
