theory Lombard_Appropriation_Arguments
  imports Lombard_Relational_Reference_Arguments
begin

lemma the_two_exclusions_recover_equality_of_measure:
  fixes fatherDegree sonDegree :: "nat"
  assumes noExcess: "sonDegree \<le> fatherDegree"
    and noDeficiency: "fatherDegree \<le> sonDegree"
  shows "fatherDegree = sonDegree"
  using assms by linarith

lemma one_human_composite_does_not_equate_body_and_soul_in_nature:
  fixes body soul :: "'part"
    and forms :: "'part \<Rightarrow> 'composite"
    and nature :: "'part \<Rightarrow> 'nature"
  assumes sameHuman: "forms body = forms soul"
    and different: "nature body \<noteq> nature soul"
  shows "\<not> (\<forall>a b. forms a = forms b \<longrightarrow> nature a = nature b)"
  using assms by metis

lemma wise_through_oneself_need_not_mean_having_wisdom_from_oneself:
  fixes son :: "'person"
    and wiseThroughSelf fromAnother underived :: "'person \<Rightarrow> bool"
  assumes intrinsic: "wiseThroughSelf son"
    and origin: "fromAnother son"
    and exclusion: "\<forall>p. underived p \<longrightarrow> \<not> fromAnother p"
  shows "\<not> (\<forall>p. wiseThroughSelf p \<longrightarrow> underived p)"
  using assms by metis

lemma qualified_love_through_the_spirit_excludes_the_exclusive_causal_reading:
  fixes intrinsically throughGift onlyThroughGift :: "bool"
  assumes ownLove: "intrinsically"
    and throughTheGift: "throughGift"
    and exclusive: "onlyThroughGift \<longrightarrow> \<not> intrinsically"
  shows "throughGift \<and> \<not> onlyThroughGift"
  using assms by metis

lemma being_someones_image_presupposes_a_distinction_from_the_original_it_manifests:
  fixes son father :: "'person"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes image: "imageOf son father"
    and other: "\<forall>x. \<not> imageOf x x"
    and perfection: "\<forall>x y. imageOf x y \<longrightarrow> nature x = nature y"
  shows "son \<noteq> father \<and> nature son = nature father"
  using assms by metis

lemma the_fathers_lack_of_a_source_and_the_unity_of_those_from_him_allow_the_appropriation:
  fixes father :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and fromEternally :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes withoutSource: "\<forall>p. \<not> fromEternally father p"
    and consubstantial: "\<forall>p. fromEternally p father \<longrightarrow> nature p = nature father"
  shows "\<not> (\<exists>p. fromEternally father p) \<and> \<not> (\<exists>p. fromEternally p father \<and> nature p \<noteq> nature father)"
  using assms by metis

lemma the_same_personal_love_can_ground_the_concord_of_father_and_son:
  fixes father son spirit :: "'person"
    and loveBy :: "'person \<Rightarrow> 'person \<Rightarrow> 'person"
    and isBond :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes outgoing: "loveBy father son = spirit"
    and returning: "loveBy son father = spirit"
    and concord: "\<forall>p x y. loveBy x y = p \<longrightarrow> loveBy y x = p \<longrightarrow> isBond p x y"
  shows "isBond spirit father son \<and> loveBy father son = loveBy son father"
  using assms by metis

lemma the_uniqueness_of_an_underived_source_excludes_a_second_underived_son:
  fixes father son :: "'person"
    and underived :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes persons: "father \<noteq> son"
    and source: "underived father"
    and monarchy: "\<forall>p q. underived p \<longrightarrow> underived q \<longrightarrow> p = q"
    and divinity: "nature son = nature father"
  shows "\<not> underived son \<and> (\<exists>p q. nature p = nature q \<and> underived p \<and> \<not> underived q)"
  using assms by metis

lemma the_synods_three_substances_can_express_distinct_subsistences_without_three_natures:
  fixes latinPersons greekHypostases latinSubstance :: "'expression"
    and subsistent nature :: "'sense"
    and sense :: "'expression \<Rightarrow> 'sense"
  assumes greek: "sense greekHypostases = subsistent"
    and translation: "sense latinPersons = sense greekHypostases"
    and latin: "sense latinSubstance = nature"
    and different: "subsistent \<noteq> nature"
  shows "sense greekHypostases = sense latinPersons \<and> sense greekHypostases \<noteq> sense latinSubstance"
  using translating_the_plural_hypostases_preserves_the_distinction_from_ousia[where sense=sense and latinPersons=latinPersons and greekHypostases=greekHypostases and latinSubstance=latinSubstance and subsistent=subsistent and nature=nature, OF greek translation latin different] translation by metis

lemma the_appropriation_of_eternity_to_the_father_cannot_convert_eternity_into_lack_of_origin:
  fixes father son :: "'person"
    and everlasting born unbegotten :: "'person \<Rightarrow> bool"
  assumes appropriation: "unbegotten father"
    and coeternity: "everlasting son"
    and birth: "born son"
    and opposition: "\<forall>p. unbegotten p \<longrightarrow> \<not> born p"
  shows "unbegotten father \<and> \<not> (\<forall>p. everlasting p \<longrightarrow> unbegotten p)"
proof (intro conjI)
  show "unbegotten father" by (rule appropriation)
  show "\<not> (\<forall>p. everlasting p \<longrightarrow> unbegotten p)" by (rule eternity_of_a_begotten_son_excludes_identifying_eternity_with_being_unbegotten[where son=son and everlasting=everlasting and born=born and unbegotten=unbegotten, OF coeternity birth opposition])
qed

lemma wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode:
  fixes dependsForWisdom dependsForBeing generatedByWisdom madeByWisdom :: "bool"
  assumes simplicity: "dependsForWisdom \<longrightarrow> dependsForBeing"
    and modes: "dependsForBeing \<longrightarrow> generatedByWisdom \<or> madeByWisdom"
    and noGenerator: "\<not> generatedByWisdom"
    and noMaker: "\<not> madeByWisdom"
  shows "\<not> dependsForBeing \<and> \<not> dependsForWisdom"
  using assms by metis

lemma the_sons_possession_of_essential_unity_excludes_the_exclusive_reading_of_its_appropriation_to_the_father:
  fixes father son :: "'person"
    and hasUnity :: "'person \<Rightarrow> bool"
  assumes common: "\<forall>p. hasUnity p"
    and distinction: "son \<noteq> father"
  shows "hasUnity father \<and> \<not> (\<forall>p. hasUnity p \<longrightarrow> p = father)"
  using assms by metis

lemma the_images_received_equality_is_reciprocal_in_perfection_and_asymmetric_in_its_origin:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and equalInPerfection receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes shared: "nature father = nature son"
    and ground: "\<forall>x y. nature x = nature y \<longrightarrow> equalInPerfection x y"
    and origin: "receivesFrom son father"
    and underived: "\<not> receivesFrom father son"
  shows "(equalInPerfection son father \<and> equalInPerfection father son) \<and> (receivesFrom son father \<and> \<not> receivesFrom father son)"
proof -
 have equality: "equalInPerfection son father \<and> equalInPerfection father son"
  by (rule reciprocal_equality_has_one_essential_ground[where father=father and son=son and nature=nature and equalInPerfection=equalInPerfection, OF shared ground])
 show ?thesis using equality origin underived by blast
qed

definition unqualified_unity :: "('subject \<Rightarrow> 'nature) \<Rightarrow>
    ('subject \<Rightarrow> 'subject \<Rightarrow> bool) \<Rightarrow> 'subject \<Rightarrow> 'subject \<Rightarrow> bool" where
  "unqualified_unity nature inAccord x y \<longleftrightarrow> nature x = nature y \<and> inAccord x y"

lemma the_unqualified_unum_requires_concord_as_well_as_a_common_nature:
  fixes paul apollos dissenter :: "'subject"
    and nature :: "'subject \<Rightarrow> 'nature"
    and inAccord :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes common: "nature paul = nature apollos"
    and work: "inAccord paul apollos"
    and human: "nature paul = nature dissenter"
    and disagreement: "\<not> inAccord paul dissenter"
  shows "unqualified_unity nature inAccord paul apollos \<and> \<not> unqualified_unity nature inAccord paul dissenter \<and> \<not> (\<forall>x y. nature x = nature y \<longrightarrow> unqualified_unity nature inAccord x y)"
  unfolding unqualified_unity_def using assms by blast

lemma augustines_two_clauses_in_john_exclude_both_divided_divinity_and_a_single_person:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and inAccord :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes unum: "unqualified_unity nature inAccord father son"
    and sumus: "\<not> (\<exists>only. father = only \<and> son = only)"
  shows "(nature father = nature son \<and> inAccord father son) \<and> father \<noteq> son \<and> \<not> (\<forall>x y. x \<noteq> y \<longrightarrow> nature x \<noteq> nature y)"
proof -
  have distinct: "father \<noteq> son" using sumus by blast
  have unity: "nature father = nature son \<and> inAccord father son"
    using unum by (simp add: unqualified_unity_def)
  have limitation: "\<not> (\<forall>x y. x \<noteq> y \<longrightarrow> nature x \<noteq> nature y)"
    by (rule enumerable_personal_distinction_need_not_be_a_difference_of_individual_divine_natures[where father=father and son=son and nature=nature, OF distinct conjunct1[OF unity]])
  show ?thesis using distinct unity limitation by blast
qed

lemma sharing_the_divine_name_does_not_determine_a_single_personal_bearer_in_hilarys_account:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and essentialName :: "'nature \<Rightarrow> 'name"
  assumes subjects: "father \<noteq> son"
    and shared: "nature father = nature son"
  shows "essentialName (nature father) = essentialName (nature son) \<and> \<not> (\<exists>identify::'name \<Rightarrow> 'person. identify (essentialName (nature father)) = father \<and> identify (essentialName (nature son)) = son)"
  using assms by metis

lemma neither_word_in_john_by_itself_excludes_both_opposed_readings:
  shows "\<not> (\<forall>x y :: bool. unqualified_unity id (\<lambda>_ _. True) x y \<longrightarrow> x \<noteq> y) \<and>
    \<not> (\<forall>x y :: bool. x \<noteq> y \<longrightarrow> unqualified_unity id (\<lambda>_ _. True) x y)"
  by (simp add: unqualified_unity_def; blast)

lemma participation_in_truth_and_beatitude_can_be_called_one_spirit_despite_distinct_natures:
  fixes human lord :: "'subject"
    and truth beatitude :: "'good"
    and nature :: "'subject \<Rightarrow> 'nature"
    and adheres oneSpirit :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
    and participates :: "'subject \<Rightarrow> 'good \<Rightarrow> bool"
  assumes joined: "adheres human lord"
    and gifts: "\<forall>x. adheres x lord \<longrightarrow> participates x truth \<and> participates x beatitude"
    and communion: "\<forall>x. participates x truth \<longrightarrow> participates x beatitude \<longrightarrow> oneSpirit x lord"
    and distinct: "nature human \<noteq> nature lord"
  shows "(participates human truth \<and> participates human beatitude) \<and> oneSpirit human lord \<and> \<not> (\<forall>x y. oneSpirit x y \<longrightarrow> nature x = nature y)"
  using assms by metis

lemma personal_identity_would_transfer_the_passion_while_common_nature_alone_does_not:
  fixes father son :: "'person" and nature :: "'person \<Rightarrow> 'nature"
    and inAccord :: "'person \<Rightarrow> 'person \<Rightarrow> bool" and suffered :: "'person \<Rightarrow> bool"
  assumes passion: "suffered son" and unum: "unqualified_unity nature inAccord father son"
    and sumus: "\<not> (\<exists>only. father = only \<and> son = only)"
  shows "(father = son \<longrightarrow> suffered father) \<and> nature father = nature son \<and>
      \<not> (\<forall>p :: 'person \<Rightarrow> bool. p son \<longrightarrow> p father)"
proof -
  have john: "nature father = nature son \<and> father \<noteq> son"
    using augustines_two_clauses_in_john_exclude_both_divided_divinity_and_a_single_person[where father=father and son=son and nature=nature and inAccord=inAccord, OF unum sumus] by blast
  have limit: "\<not> (\<forall>p :: 'person \<Rightarrow> bool. p son \<longrightarrow> p father)"
  proof
    assume universal: "\<forall>p :: 'person \<Rightarrow> bool. p son \<longrightarrow> p father"
    have "father = son" using universal[rule_format, of "\<lambda>p. p = son"] by simp
    with john show False by simp
  qed
  show ?thesis using passion john limit by auto
qed

lemma a_difference_in_recipients_capacity_need_not_divide_the_spirit_given_in_hilarys_appropriation:
  fixes first second :: "'recipient"
    and spirit :: "'gift"
    and received :: "'recipient \<Rightarrow> 'gift"
    and capacity share :: "'recipient \<Rightarrow> nat"
  assumes one: "received first = spirit \<and> received second = spirit"
    and unequal: "capacity first < capacity second"
    and filled: "share first = capacity first \<and> share second = capacity second"
  shows "share first < share second \<and> first \<noteq> second \<and> received first = received second \<and> \<not> (\<forall>x y. received x = received y \<longrightarrow> share x = share y)"
proof -
 have graded: "share first < share second" using filled unequal by simp
 have comparison: "first \<noteq> second \<and> received first = received second \<and> \<not> (\<forall>x y. received x = received y \<longrightarrow> share x = share y)"
   by (rule different_shares_of_created_gifts_can_accompany_one_personal_gift[where first=first and second=second and spirit=spirit and personal=received and share=share]; use one graded in auto)
 show ?thesis using graded comparison by blast
qed

lemma shared_essential_perfections_and_exclusive_personal_titles_can_hold_for_all_three_persons:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and absolute :: "'mark \<Rightarrow> 'nature \<Rightarrow> bool"
    and properName :: "'person \<Rightarrow> 'mark"
  assumes named: "\<forall>p. p = father \<or> p = son \<or> p = spirit"
    and substance: "nature father = nature son \<and> nature son = nature spirit"
    and proper: "properName father \<noteq> properName son \<and> properName son \<noteq> properName spirit \<and> properName father \<noteq> properName spirit"
  shows "(\<forall>p q k. absolute k (nature p) \<longleftrightarrow> absolute k (nature q)) \<and> (father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit) \<and> \<not> (\<exists>selectName::'nature \<Rightarrow> 'mark. \<forall>p. selectName (nature p) = properName p)"
proof -
 have sameness: "nature p = nature father" for p using named[rule_format, of p] substance by auto
 have marks: "\<forall>p q k. absolute k (nature p) \<longleftrightarrow> absolute k (nature q)" using sameness by metis
 have persons: "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit" using proper by auto
 have no_selection: "\<not> (\<exists>selectName. \<forall>p. selectName (nature p) = properName p)"
 proof
  assume "\<exists>selectName. \<forall>p. selectName (nature p) = properName p"
  then obtain selection where correspondence: "\<forall>p. selection (nature p) = properName p" by blast
  have "selection (nature father) = selection (nature son)" using substance by simp
  then have "properName father = properName son" using correspondence by simp
  thus False using proper by simp
 qed
 show ?thesis using marks persons no_selection by blast
qed

lemma hilarys_baptismal_triad_and_augustines_citation_agree_in_the_last_two_assignments_while_the_first_words_differ:
  fixes hilary augustine lombard :: "'witness"
    and infinity eternity :: "'phrase"
    and first second third :: "'witness \<Rightarrow> 'phrase"
  assumes hilarian: "first hilary = infinity"
    and augustinian: "first augustine = eternity"
    and transmitted: "first lombard = first augustine"
    and difference: "infinity \<noteq> eternity"
    and image: "second hilary = second augustine \<and> second augustine = second lombard"
    and gift: "third hilary = third augustine \<and> third augustine = third lombard"
  shows "(second hilary = second lombard \<and> third hilary = third lombard) \<and> first lombard = eternity \<and> first hilary \<noteq> first lombard \<and> \<not> (\<forall>x y. second x = second y \<longrightarrow> third x = third y \<longrightarrow> first x = first y)"
  using assms by metis

lemma the_sons_receiving_his_eternal_being_from_the_father_does_not_require_a_time_at_which_the_father_lacked_the_son:
  fixes father son :: "'person"
    and existsAt :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
    and everlasting born unbegotten :: "'person \<Rightarrow> bool"
    and originatesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes appropriation: "unbegotten father"
    and birth: "born son"
    and origin: "originatesFrom son father"
    and share: "everlasting son"
    and eternity: "\<forall>x. everlasting x \<longrightarrow> (\<forall>t. existsAt x t)"
    and opposition: "\<forall>p. unbegotten p \<longrightarrow> \<not> born p"
  shows "(originatesFrom son father \<and> everlasting son) \<and> \<not> (\<exists>t. existsAt father t \<and> \<not> existsAt son t) \<and> \<not> (\<forall>p. everlasting p \<longrightarrow> unbegotten p)"
proof -
 have qualified_eternity: "\<not> (\<forall>p. everlasting p \<longrightarrow> unbegotten p)"
   using the_appropriation_of_eternity_to_the_father_cannot_convert_eternity_into_lack_of_origin[where father=father and son=son and everlasting=everlasting and born=born and unbegotten=unbegotten, OF appropriation share birth opposition] by blast
 show ?thesis using qualified_eternity eternity share origin by blast
qed

lemma the_unvarying_exemplars_in_the_one_living_word_do_not_multiply_the_divine_art_by_the_number_of_works:
  fixes first second :: "'work"
    and word :: "'art"
    and madeThrough knownIn :: "'work \<Rightarrow> 'art \<Rightarrow> bool"
    and exemplar :: "'work \<Rightarrow> 'art"
  assumes distinct: "first \<noteq> second"
    and works: "madeThrough first word \<and> madeThrough second word"
    and reason: "\<forall>x. madeThrough x word \<longrightarrow> exemplar x = word"
    and knowledge: "\<forall>x. madeThrough x word \<longrightarrow> knownIn x (exemplar x)"
  shows "(exemplar first = exemplar second \<and> knownIn first word \<and> knownIn second word) \<and> \<not> (\<forall>x y. exemplar x = exemplar y \<longrightarrow> x = y)"
  using assms by metis

lemma genesis_by_natural_birth_and_creation_by_will_do_not_give_all_willed_things_the_nature_of_the_father:
  fixes father son creature :: "'being"
    and nature :: "'being \<Rightarrow> 'nature"
    and birthFrom :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and created accordingToWill :: "'being \<Rightarrow> bool"
  assumes nativity: "birthFrom son father"
    and birth: "\<forall>x y. birthFrom x y \<longrightarrow> nature x = nature y"
    and work: "created creature"
    and choice: "\<forall>x. created x \<longrightarrow> accordingToWill x"
    and other: "nature creature \<noteq> nature father"
  shows "(nature son = nature father \<and> accordingToWill creature) \<and> son \<noteq> creature \<and> \<not> (\<forall>x. accordingToWill x \<longrightarrow> nature x = nature father)"
  using assms by metis

lemma hilarys_willing_generation_does_not_make_the_son_the_product_of_an_antecedent_creative_choice:
  fixes generation :: "'time"
    and wills existsSon generates :: "'time \<Rightarrow> bool"
    and priorChoice :: "bool"
  assumes act: "generates generation"
    and always: "\<forall>t. existsSon t"
    and willing: "\<forall>t. generates t \<longrightarrow> wills t"
    and antecedent: "priorChoice \<longrightarrow> (\<exists>t. wills t \<and> \<not> existsSon t)"
  shows "(wills generation \<and> existsSon generation) \<and> \<not> priorChoice \<and> \<not> (\<forall>t. generates t \<longrightarrow> \<not> wills t)"
proof -
 have previous: "(\<forall>t. generates t \<longrightarrow> wills t) \<and> \<not> priorChoice"
   by (rule willing_is_present_without_deliberative_priority[where wills=wills and existsSon=existsSon and generates=generates and priorDecree=priorChoice, OF always willing antecedent])
 show ?thesis using act previous always by blast
qed

lemma mutual_joy_and_the_diffusion_of_a_gift_to_creatures_have_distinct_recipients_and_can_both_signify_the_one_spirit:
  fixes father son recipient :: "'person"
    and spirit :: "'gift"
    and joyIn :: "'person \<Rightarrow> 'person \<Rightarrow> 'gift \<Rightarrow> bool"
    and receivedBy :: "'gift \<Rightarrow> 'person \<Rightarrow> bool"
  assumes reciprocalJoy: "joyIn father son spirit \<and> joyIn son father spirit"
    and gift: "receivedBy spirit recipient"
    and distinction: "recipient \<noteq> father \<and> recipient \<noteq> son"
  shows "(\<exists>g. joyIn father son g \<and> joyIn son father g \<and> receivedBy g recipient) \<and> \<not> (\<forall>g r. joyIn father son g \<longrightarrow> receivedBy g r \<longrightarrow> r = father \<or> r = son)"
  using assms by blast

lemma treating_the_spirit_as_the_source_of_his_principles_being_would_reverse_the_confessed_procession:
  fixes father son spirit :: "'person"
    and fromSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and constitutiveLove :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes procession: "fromSource spirit father \<and> fromSource spirit son"
    and asymmetry: "\<forall>x y. fromSource x y \<longrightarrow> \<not> fromSource y x"
    and conversion: "\<forall>p. constitutiveLove p spirit \<longrightarrow> fromSource p spirit"
  shows "(\<not> fromSource father spirit \<and> \<not> fromSource son spirit) \<and> \<not> constitutiveLove father spirit \<and> \<not> constitutiveLove son spirit"
  using assms by blast

lemma two_grammatically_parallel_ablatives_do_not_by_that_fact_have_the_same_causal_force:
  fixes wisdom love :: "'expression"
    and ablative constitutive admitted :: "'expression \<Rightarrow> bool"
  assumes forms: "ablative wisdom \<and> ablative love"
    and wisdomDenied: "\<not> admitted wisdom"
    and qualifiedLove: "admitted love"
    and causal: "\<forall>e. constitutive e \<longrightarrow> \<not> admitted e"
  shows "(ablative wisdom \<and> ablative love) \<and> \<not> constitutive love \<and> \<not> (\<forall>x y. ablative x \<longrightarrow> ablative y \<longrightarrow> (admitted x \<longleftrightarrow> admitted y))"
  using assms by blast

lemma excluding_exclusive_dependence_on_the_spirit_does_not_complete_every_part_of_the_explanation:
  fixes present fuller :: "'explanation"
    and ownsLove lovesThroughSpirit onlyThroughSpirit complete :: "'explanation \<Rightarrow> bool"
  assumes intrinsic: "ownsLove present"
    and witness: "lovesThroughSpirit present"
    and exclusive: "\<forall>e. onlyThroughSpirit e \<longrightarrow> \<not> ownsLove e"
    and reserve: "\<not> complete present"
    and criterion: "\<forall>e. complete e \<longrightarrow> lovesThroughSpirit e"
    and hypothesis: "complete fuller"
  shows "(lovesThroughSpirit present \<and> \<not> onlyThroughSpirit present \<and> \<not> complete present) \<and> lovesThroughSpirit fuller \<and> \<not> (\<forall>e. lovesThroughSpirit e \<longrightarrow> \<not> onlyThroughSpirit e \<longrightarrow> complete e)"
proof -
 have separation: "lovesThroughSpirit present \<and> \<not> onlyThroughSpirit present"
   by (rule qualified_love_through_the_spirit_excludes_the_exclusive_causal_reading[where intrinsically="ownsLove present" and throughGift="lovesThroughSpirit present" and onlyThroughGift="onlyThroughSpirit present", OF intrinsic witness]; use exclusive in blast)
 show ?thesis using separation reserve criterion hypothesis by blast
qed

lemma the_one_uncreated_divine_nature_excludes_the_reported_creation_of_either_the_son_or_the_spirit:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and uncreated :: "'nature \<Rightarrow> bool"
    and createdBy :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes oneSon: "nature son = nature father"
    and oneSpirit: "nature spirit = nature father"
    and divinity: "uncreated (nature father)"
    and making: "\<forall>x y. createdBy x y \<longrightarrow> \<not> uncreated (nature y)"
  shows "(uncreated (nature son) \<and> uncreated (nature spirit)) \<and> \<not> (\<exists>p. createdBy p son) \<and> \<not> createdBy son spirit"
  using assms by metis

lemma the_personal_and_substantial_marks_reject_both_reports_without_erasing_the_origin_of_the_spirit:
  fixes father son spirit :: "'person"
    and begets proceedsFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and uncreated :: "'nature \<Rightarrow> bool"
    and createdBy :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes generation: "begets father son"
    and irreflexive: "\<forall>p. \<not> begets p p"
    and naturalBirth: "\<forall>p q. begets p q \<longrightarrow> nature p = nature q"
    and procession: "proceedsFrom spirit father"
    and noSelfOrigin: "\<forall>p. \<not> proceedsFrom p p"
    and notBegotten: "\<not> begets father spirit"
    and naturalUnity: "nature spirit = nature father"
    and divinity: "uncreated (nature father)"
    and making: "\<forall>x y. createdBy x y \<longrightarrow> \<not> uncreated (nature y)"
  shows "((father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit) \<and> \<not> (\<exists>p. createdBy p son)) \<and> (proceedsFrom spirit father \<and> \<not> createdBy son spirit)"
proof -
 note profession = the_three_personal_names_in_fulgentiuss_profession_designate_distinct_persons_of_the_one_nature[where father=father and son=son and spirit=spirit and begets=begets and proceedsFrom=proceedsFrom and nature=nature, OF generation irreflexive naturalBirth procession noSelfOrigin notBegotten naturalUnity]
 have sameSon: "nature son = nature father" using profession by simp
 note exclusions = the_one_uncreated_divine_nature_excludes_the_reported_creation_of_either_the_son_or_the_spirit[where father=father and son=son and spirit=spirit and nature=nature and uncreated=uncreated and createdBy=createdBy, OF sameSon naturalUnity divinity making]
 show ?thesis using profession exclusions procession by blast
qed

lemma new_names_for_an_already_identified_teaching_do_not_by_themselves_add_another_teaching:
  fixes noetians sabellians :: "'label"
    and teaching :: "'label \<Rightarrow> 'content"
  assumes names: "noetians \<noteq> sabellians"
    and continuity: "teaching noetians = teaching sabellians"
  shows "(\<exists>x y. x \<noteq> y \<and> teaching x = teaching y) \<and> \<not> (\<forall>x y. teaching x = teaching y \<longrightarrow> x = y)"
  using assms by metis

lemma the_three_equal_pairs_do_not_reverse_the_direction_of_the_origin_to_which_lombard_refers_the_appropriation:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and equal comesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes birth: "nature father = nature son"
    and procession: "nature spirit = nature son"
    and ground: "\<forall>x y. nature x = nature y \<longrightarrow> equal x y"
    and begotten: "comesFrom son father"
    and fromFather: "comesFrom spirit father"
    and fromSon: "comesFrom spirit son"
    and unbegotten: "\<not> comesFrom father son"
  shows "(equal father son \<and> equal son father) \<and> (equal spirit father \<and> equal father spirit \<and> equal spirit son \<and> equal son spirit) \<and> (comesFrom son father \<and> comesFrom spirit father \<and> comesFrom spirit son) \<and> \<not> (\<forall>x y. equal x y \<longrightarrow> comesFrom x y)"
proof -
 note first = reciprocal_equality_has_one_essential_ground[where father=father and son=son and nature=nature and equalInPerfection=equal, OF birth ground]
 have common: "nature spirit = nature father" using birth procession by simp
 note second = reciprocal_equality_has_one_essential_ground[where father=spirit and son=father and nature=nature and equalInPerfection=equal, OF common ground]
 note third = reciprocal_equality_has_one_essential_ground[where father=spirit and son=son and nature=nature and equalInPerfection=equal, OF procession ground]
 show ?thesis using first second third begotten fromFather fromSon unbegotten by blast
qed

lemma the_communion_of_father_and_son_and_the_union_received_by_the_faithful_have_different_grounds:
  fixes father son spirit :: "'person"
    and divine received :: "'case"
    and loveBy :: "'person \<Rightarrow> 'person \<Rightarrow> 'person"
    and isBond :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and united fromGift essential :: "'case \<Rightarrow> bool"
  assumes outgoing: "loveBy father son = spirit"
    and returning: "loveBy son father = spirit"
    and concord: "\<forall>p x y. loveBy x y = p \<longrightarrow> loveBy y x = p \<longrightarrow> isBond p x y"
    and intrinsic: "isBond spirit father son \<longrightarrow> essential divine"
    and withoutSuperior: "\<not> fromGift divine"
    and grace: "fromGift received"
    and giftUnites: "\<forall>x. fromGift x \<longrightarrow> united x"
    and essentialUnites: "\<forall>x. essential x \<longrightarrow> united x"
  shows "(isBond spirit father son \<and> essential divine \<and> united divine \<and> united received) \<and> (divine \<noteq> received \<and> \<not> (\<forall>x. united x \<longrightarrow> fromGift x))"
proof -
 note bond = the_same_personal_love_can_ground_the_concord_of_father_and_son[where father=father and son=son and spirit=spirit and loveBy=loveBy and isBond=isBond, OF outgoing returning concord]
 have own: "essential divine" using intrinsic bond by blast
 have joined: "united divine" using own essentialUnites by blast
 have distinct: "divine \<noteq> received" using grace withoutSuperior by blast
 show ?thesis using bond own joined distinct withoutSuperior grace giftUnites by blast
qed

lemma the_spirit_is_wisdom_under_either_proposed_way_of_naming_him_in_augustines_argument:
  fixes charityName anotherName :: "'reading"
    and spirit sun createdSpirit :: "'being"
    and callsCharity :: "'reading \<Rightarrow> bool"
    and god light immaterial immutable wise :: "'being \<Rightarrow> bool"
  assumes first: "callsCharity charityName"
    and alternative: "\<not> callsCharity anotherName"
    and deity: "god spirit"
    and divineLight: "\<forall>x. god x \<longrightarrow> light x \<and> immaterial x \<and> immutable x"
    and wisdom: "\<forall>x. wise x \<longleftrightarrow> light x \<and> immaterial x \<and> immutable x"
    and visible: "light sun"
    and bodily: "\<not> immaterial sun"
    and created: "light createdSpirit \<and> immaterial createdSpirit"
    and changes: "\<not> immutable createdSpirit"
  shows "(wise spirit \<and> (callsCharity charityName \<and> wise spirit) \<and> (\<not> callsCharity anotherName \<and> wise spirit)) \<and> (\<not> wise sun \<and> \<not> wise createdSpirit) \<and> \<not> (\<forall>x. light x \<longrightarrow> wise x) \<and> \<not> (\<forall>x. light x \<and> immaterial x \<longrightarrow> wise x)"
proof -
 have s: "wise spirit" using deity divineLight wisdom by blast
 have v: "\<not> wise sun" using bodily wisdom by blast
 have z: "\<not> wise createdSpirit" using changes wisdom by blast
 show ?thesis using s v z first alternative visible created by blast
qed

lemma imitating_the_divine_unity_of_peace_by_grace_does_not_give_the_imitators_the_same_manner_of_possessing_it:
  fixes divine community :: "'community"
    and keepsPeace imitatesByGrace fromAnother :: "'community \<Rightarrow> bool"
  assumes divinePeace: "keepsPeace divine"
    and own: "\<not> fromAnother divine"
    and imitation: "imitatesByGrace community"
    and rule: "\<forall>p. imitatesByGrace p \<longrightarrow> keepsPeace p \<and> fromAnother p"
  shows "(keepsPeace divine \<and> keepsPeace community \<and> divine \<noteq> community) \<and> \<not> (\<forall>p. keepsPeace p \<longrightarrow> fromAnother p) \<and> \<not> (\<forall>p. keepsPeace p \<longrightarrow> \<not> fromAnother p)"
  using assms by metis

lemma the_fathers_own_love_of_the_son_and_their_love_through_the_gift_answer_two_different_negations:
  fixes father son :: "'person"
    and wisdom ownLove :: "'person \<Rightarrow> bool"
    and throughGift loves :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and onlyByGift :: "'person \<Rightarrow> bool"
  assumes wise: "wisdom father"
    and withoutLove: "\<forall>p. \<not> ownLove p \<longrightarrow> \<not> wisdom p"
    and sole: "\<forall>p. onlyByGift p \<longrightarrow> \<not> ownLove p"
    and directions: "throughGift father son \<and> throughGift son father"
    and pos: "\<forall>x y. throughGift x y \<longrightarrow> loves x y"
  shows "(ownLove father \<and> \<not> onlyByGift father) \<and> (loves father son \<and> loves son father) \<and> \<not> (\<forall>x y. \<not> throughGift x y) \<and> \<not> (\<forall>x y. throughGift x y \<longrightarrow> onlyByGift x)"
  using assms by metis

lemma the_two_modes_of_wisdom_in_the_earlier_question_assign_the_origin_to_the_father_and_exclude_participation:
  fixes father mind :: "'subject"
    and wise capableOfLoss byParticipation originatesWisdom :: "'subject \<Rightarrow> bool"
  assumes wisdom: "wise father"
    and options: "\<forall>x. wise x \<longrightarrow> originatesWisdom x \<or> byParticipation x"
    and participation: "\<forall>x. byParticipation x \<longrightarrow> capableOfLoss x"
    and unfailing: "\<not> capableOfLoss father"
    and soul: "byParticipation mind"
  shows "(originatesWisdom father \<and> \<not> byParticipation father) \<and> (capableOfLoss mind \<and> father \<noteq> mind) \<and> \<not> (\<forall>x. wise x \<longrightarrow> byParticipation x)"
  using assms by metis

lemma assigning_all_understanding_to_the_son_would_make_him_the_cause_of_the_fathers_wisdom_and_being:
  fixes soleIntellect borrowedWisdom borrowedBeing generatedBySon madeBySon :: "bool"
  assumes division: "soleIntellect \<longrightarrow> borrowedWisdom"
    and simplicity: "borrowedWisdom \<longrightarrow> borrowedBeing"
    and modes: "borrowedBeing \<longrightarrow> generatedBySon \<or> madeBySon"
    and unbegotten: "\<not> generatedBySon"
    and unmade: "\<not> madeBySon"
  shows "\<not> soleIntellect \<and> \<not> borrowedWisdom \<and> \<not> borrowedBeing"
proof -
 note prior = wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode[OF simplicity modes unbegotten unmade]
 show ?thesis using prior division by blast
qed

lemma the_two_subjects_called_the_fathers_wisdom_do_not_supply_two_divine_wisdoms_by_either_count:
  fixes father son :: "'person"
    and isBorn isGroundOfFathersWisdom calledFathersWisdom :: "'person \<Rightarrow> bool"
    and essentialWisdom :: "'person \<Rightarrow> 'wisdom"
  assumes first: "\<not> isBorn father \<and> isBorn son"
    and second: "isGroundOfFathersWisdom father \<and> \<not> isGroundOfFathersWisdom son"
    and name: "calledFathersWisdom father \<and> calledFathersWisdom son"
    and one: "essentialWisdom father = essentialWisdom son"
  shows "(father \<noteq> son \<and> calledFathersWisdom father \<and> calledFathersWisdom son) \<and> \<not> (\<forall>p q. \<not> isBorn p \<longrightarrow> isBorn q \<longrightarrow> essentialWisdom p \<noteq> essentialWisdom q) \<and> \<not> (\<forall>p q. isGroundOfFathersWisdom p \<longrightarrow> \<not> isGroundOfFathersWisdom q \<longrightarrow> essentialWisdom p \<noteq> essentialWisdom q) \<and> \<not> (\<forall>p q. calledFathersWisdom p \<longrightarrow> calledFathersWisdom q \<longrightarrow> p = q)"
  using assms by metis

lemma a_comparison_of_distinct_subjects_can_be_reciprocal_without_making_the_son_the_father_or_either_his_own_image:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and imageOf compared :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes portrait: "imageOf son father"
    and other: "\<forall>x. \<not> imageOf x x"
    and full: "\<forall>x y. imageOf x y \<longrightarrow> nature x = nature y"
    and usage: "\<forall>x y. compared x y \<longleftrightarrow> x \<noteq> y \<and> nature x = nature y"
  shows "(compared son father \<and> compared father son) \<and> (\<not> compared son son \<and> nature son = nature son) \<and> \<not> imageOf father father"
proof -
  note prior = being_someones_image_presupposes_a_distinction_from_the_original_it_manifests[where son=son and father=father and imageOf=imageOf and nature=nature, OF portrait other full]
  show ?thesis using prior usage other by metis
qed

lemma the_mutual_predication_of_equality_cannot_be_grounded_in_each_person_having_the_sons_relative_title:
  fixes father son :: "'person"
    and sonTitle :: "'person \<Rightarrow> bool"
    and relativeGround absoluteGround essentialGround :: "bool"
  assumes names: "sonTitle son \<and> \<not> sonTitle father"
    and alternatives: "relativeGround \<or> absoluteGround"
    and commonCriterion: "relativeGround \<longrightarrow> (sonTitle son \<longleftrightarrow> sonTitle father)"
    and substance: "absoluteGround \<longrightarrow> essentialGround"
  shows "\<not> relativeGround \<and> absoluteGround \<and> essentialGround"
using assms by blast

lemma under_the_simplicity_premise_equality_in_one_essential_perfection_rules_out_an_inequality_in_any_other:
  fixes father son :: "'person"
    and givenMark :: "'perfection"
    and essential :: "'perfection \<Rightarrow> bool"
    and degree :: "'person \<Rightarrow> 'perfection \<Rightarrow> nat"
    and fullness :: "'person \<Rightarrow> nat"
  assumes mark: "essential givenMark"
    and equality: "degree son givenMark = degree father givenMark"
    and simplicity: "\<forall>p k. essential k \<longrightarrow> degree p k = fullness p"
  shows "fullness son = fullness father \<and> (\<forall>k. essential k \<longrightarrow> degree son k = degree father k) \<and> \<not> (\<exists>k. essential k \<and> degree son k \<noteq> degree father k)"
proof -
  have same: "fullness son = fullness father" using equality simplicity mark by metis
  have each: "\<forall>k. essential k \<longrightarrow> degree son k = degree father k" using simplicity same by metis
  show ?thesis using same each by blast
qed

lemma in_augustines_argument_the_full_love_of_wisdom_cannot_fall_short_of_the_wisdom_loved:
  fixes love wisdom paternal :: "nat"
  assumes noShortfall: "wisdom \<le> love"
    and unsurpassed: "love \<le> wisdom"
    and sonEqualsFather: "wisdom = paternal"
  shows "love = wisdom \<and> love = paternal \<and> \<not> (love < wisdom)"
proof -
  note same = the_two_exclusions_recover_equality_of_measure[where fatherDegree=love and sonDegree=wisdom, OF noShortfall unsurpassed]
  show ?thesis using same sonEqualsFather by simp
qed

lemma the_temporal_succession_of_the_effects_of_the_word_cannot_by_itself_imply_a_succession_in_divine_knowledge:
  fixes older newer :: "'work"
    and word :: "'art"
    and early late :: "'time"
    and madeThrough knownIn :: "'work \<Rightarrow> 'art \<Rightarrow> bool"
    and exemplar :: "'work \<Rightarrow> 'art"
    and existsAt knownAt :: "'work \<Rightarrow> 'time \<Rightarrow> bool"
  assumes distinct: "older \<noteq> newer"
    and works: "madeThrough older word \<and> madeThrough newer word"
    and reason: "\<forall>x. madeThrough x word \<longrightarrow> exemplar x = word"
    and knowledge: "\<forall>x. madeThrough x word \<longrightarrow> knownIn x (exemplar x)"
    and abiding: "\<forall>x t. knownIn x word \<longrightarrow> knownAt x t"
    and succession: "existsAt older early \<and> \<not> existsAt newer early \<and> existsAt newer late"
  shows "(knownAt older early \<and> knownAt newer early \<and> knownAt newer late) \<and> (\<exists>x. \<not> existsAt x early \<and> existsAt x late \<and> knownAt x early) \<and> \<not> (\<forall>x. \<not> existsAt x early \<longrightarrow> existsAt x late \<longrightarrow> \<not> knownAt x early)"
proof -
  note prior = the_unvarying_exemplars_in_the_one_living_word_do_not_multiply_the_divine_art_by_the_number_of_works[where first=older and second=newer and word=word and madeThrough=madeThrough and knownIn=knownIn and exemplar=exemplar, OF distinct works reason knowledge]
  have before: "knownAt newer early" using prior abiding by blast
  have example: "\<exists>x. \<not> existsAt x early \<and> existsAt x late \<and> knownAt x early" using succession before by blast
  show ?thesis using prior abiding example by blast
qed

lemma the_mutual_determination_of_the_three_personal_terms_does_not_require_a_partitive_sum_of_three_divine_perfections:
  fixes father son spirit :: "'person"
    and full :: "'perfection \<Rightarrow> bool"
    and has :: "'person \<Rightarrow> 'perfection \<Rightarrow> bool"
  assumes distinct: "father \<noteq> son"
    and possession: "\<forall>k. (has father k \<longleftrightarrow> full k) \<and> (has son k \<longleftrightarrow> full k) \<and> (has spirit k \<longleftrightarrow> full k)"
  shows "father \<noteq> son \<and> (\<forall>k. (has father k \<or> has son k \<or> has spirit k) \<longleftrightarrow> (has father k \<and> has son k \<and> has spirit k)) \<and> \<not> (\<exists>k. has father k \<and> \<not> has spirit k)"
using assms by blast

lemma a_real_but_partial_understanding_can_call_for_thanksgiving_without_giving_the_reader_exhaustive_knowledge:
  fixes reader :: "'reader"
    and seen openClaim :: "'claim"
    and understands studies :: "'reader \<Rightarrow> 'claim \<Rightarrow> bool"
    and grateful :: "'reader \<Rightarrow> bool"
  assumes limited: "understands reader seen \<and> \<not> understands reader openClaim"
    and gratitude: "\<forall>r k. understands r k \<longrightarrow> grateful r"
    and inquiry: "\<forall>r k. \<not> understands r k \<longrightarrow> studies r k"
  shows "(grateful reader \<and> studies reader openClaim) \<and> \<not> (\<forall>r. (\<exists>k. understands r k) \<longrightarrow> (\<forall>k. understands r k))"
using assms by blast

lemma the_inhabitation_and_dedication_of_the_christians_body_ground_augustines_exclusion_of_a_merely_ministerial_spirit:
  fixes spirit servant :: "'person"
    and body :: "'temple"
    and dwells dedicatedTo :: "'person \<Rightarrow> 'temple \<Rightarrow> bool"
    and divine :: "'person \<Rightarrow> bool"
  assumes paul: "dwells spirit body \<and> dedicatedTo spirit body"
    and temple: "\<forall>p. dedicatedTo p body \<longrightarrow> divine p"
    and minister: "dwells servant body \<and> \<not> divine servant"
  shows "(divine spirit \<and> \<not> dedicatedTo servant body) \<and> spirit \<noteq> servant \<and> \<not> (\<forall>p. dwells p body \<longrightarrow> divine p)"
proof -
  have deity: "divine spirit" using paul temple by blast
  have apart: "spirit \<noteq> servant" using deity minister by auto
  show ?thesis using deity apart temple minister by blast
qed

lemma augustines_own_understanding_and_love_exclude_assigning_each_of_the_three_persons_only_one_of_memory_understanding_and_love:
  fixes father son :: "'person"
    and wise knows loves remembers :: "'person \<Rightarrow> bool"
  assumes patWisdom: "wise father"
    and sonWisdom: "wise son"
    and wisdomActs: "\<forall>p. wise p \<longrightarrow> knows p \<and> loves p \<and> remembers p"
    and different: "father \<noteq> son"
  shows "(knows father \<and> loves father \<and> remembers son) \<and> \<not> (\<forall>p. knows p \<longrightarrow> p = son) \<and> \<not> (\<forall>p. remembers p \<longrightarrow> p = father)"
proof -
  have pat: "knows father" "loves father" using patWisdom wisdomActs by blast+
  have mem: "remembers son" using wisdomActs sonWisdom by blast
  show ?thesis using pat mem different by metis
qed

lemma the_early_rejection_of_participated_wisdom_and_the_later_rejection_of_a_begotten_cause_of_the_fathers_wisdom_can_both_be_retained:
  fixes father mind :: "'subject"
    and wise capableOfLoss participates begetsWisdom :: "'subject \<Rightarrow> bool"
    and dependsWisdom dependsBeing generated made :: "bool"
  assumes wisdomFather: "wise father"
    and options: "\<forall>p. wise p \<longrightarrow> begetsWisdom p \<or> participates p"
    and canLose: "\<forall>p. participates p \<longrightarrow> capableOfLoss p"
    and unfailing: "\<not> capableOfLoss father"
    and soul: "participates mind"
    and simplicity: "dependsWisdom \<longrightarrow> dependsBeing"
    and modes: "dependsBeing \<longrightarrow> generated \<or> made"
    and noBirth: "\<not> generated"
    and noMaking: "\<not> made"
  shows "(begetsWisdom father \<and> \<not> participates father) \<and> (capableOfLoss mind \<and> father \<noteq> mind) \<and> (\<not> dependsWisdom \<and> \<not> dependsBeing)"
proof -
  note early = the_two_modes_of_wisdom_in_the_earlier_question_assign_the_origin_to_the_father_and_exclude_participation[where father=father and mind=mind and wise=wise and capableOfLoss=capableOfLoss and byParticipation=participates and originatesWisdom=begetsWisdom, OF wisdomFather options canLose unfailing soul]
  note late = wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode[where dependsForWisdom=dependsWisdom and dependsForBeing=dependsBeing and generatedByWisdom=generated and madeByWisdom=made, OF simplicity modes noBirth noMaking]
  show ?thesis using early late by blast
qed

lemma the_two_readings_of_through_himself_agree_on_the_sons_own_activity_and_his_receiving_the_power_to_act:
  fixes son :: "'person"
    and own independent :: "'sense"
    and means :: "'sense \<Rightarrow> 'person \<Rightarrow> bool"
    and actsByOwn fromAnother underived :: "'person \<Rightarrow> bool"
  assumes intrinsic: "actsByOwn son"
    and origin: "fromAnother son"
    and excl: "\<forall>p. underived p \<longrightarrow> \<not> fromAnother p"
    and ownUse: "\<forall>p. means own p \<longleftrightarrow> actsByOwn p"
    and sourceUse: "\<forall>p. means independent p \<longleftrightarrow> underived p"
  shows "(means own son \<and> \<not> means independent son) \<and> own \<noteq> independent \<and> \<not> (\<forall>p. actsByOwn p \<longrightarrow> underived p)"
proof -
  note prior = wise_through_oneself_need_not_mean_having_wisdom_from_oneself[where son=son and wiseThroughSelf=actsByOwn and fromAnother=fromAnother and underived=underived, OF intrinsic origin excl]
  have yes: "means own son" using ownUse intrinsic by blast
  have no: "\<not> means independent son" using sourceUse excl origin by blast
  have distinct: "own \<noteq> independent" using yes no by auto
  show ?thesis using yes no distinct prior by blast
qed

lemma the_mutual_indwelling_in_hilarys_johannine_argument_does_not_reverse_the_direction_in_which_the_son_receives_his_power:
  fixes father son :: "'person"
    and act :: "'work"
    and indwells sourceOfPower :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and does pleases :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
  assumes indwelling: "indwells father son \<and> indwells son father"
    and origin: "sourceOfPower father son \<and> \<not> sourceOfPower son father"
    and pleasing: "pleases son act"
    and effective: "\<forall>p x. pleases p x \<longrightarrow> does p x"
  shows "(does son act \<and> sourceOfPower father son) \<and> \<not> (\<forall>p q. indwells p q \<longrightarrow> sourceOfPower p q) \<and> \<not> (\<forall>p x. does p x \<longrightarrow> (\<forall>q. \<not> sourceOfPower q p))"
using assms by blast

lemma the_word_whose_birth_distinguishes_him_from_the_father_does_not_constitute_a_second_wisdom_by_being_called_wisdom:
  fixes father son :: "'person"
    and born grounds named :: "'person \<Rightarrow> bool"
    and essentialWisdom :: "'person \<Rightarrow> 'wisdom"
  assumes origin: "\<not> born father \<and> born son"
    and difference: "grounds father \<and> \<not> grounds son"
    and doubleName: "named father \<and> named son"
    and one: "essentialWisdom father = essentialWisdom son"
  shows "(\<exists>p q. named p \<and> named q \<and> p \<noteq> q \<and> essentialWisdom p = essentialWisdom q) \<and> \<not> (\<forall>p q. grounds p \<longrightarrow> \<not> grounds q \<longrightarrow> essentialWisdom p \<noteq> essentialWisdom q) \<and> \<not> (\<forall>p q. \<not> born p \<longrightarrow> born q \<longrightarrow> essentialWisdom p \<noteq> essentialWisdom q)"
proof -
  note prior = the_two_subjects_called_the_fathers_wisdom_do_not_supply_two_divine_wisdoms_by_either_count[where father=father and son=son and isBorn=born and isGroundOfFathersWisdom=grounds and calledFathersWisdom=named and essentialWisdom=essentialWisdom, OF origin difference doubleName one]
  have sample: "\<exists>p q. named p \<and> named q \<and> p \<noteq> q \<and> essentialWisdom p = essentialWisdom q" using prior doubleName one by blast
  show ?thesis using sample prior by blast
qed

lemma sharing_the_one_essential_love_and_wisdom_does_not_make_the_son_or_the_spirit_the_entire_trinity:
  fixes father son spirit :: "'person"
    and wisdom love :: "'person \<Rightarrow> 'essence"
    and born proceeds :: "'person \<Rightarrow> bool"
  assumes oneWisdom: "wisdom father = wisdom son \<and> wisdom son = wisdom spirit"
    and oneLove: "\<forall>p. love p = wisdom p"
    and generation: "\<not> born father \<and> born son"
    and procession: "\<not> proceeds father \<and> proceeds spirit"
  shows "(love spirit = love father \<and> wisdom son = wisdom father) \<and> \<not> (\<forall>p. love p = love spirit \<longrightarrow> p = spirit) \<and> \<not> (\<forall>p. wisdom p = wisdom son \<longrightarrow> p = son)"
proof -
  have eqLove: "love spirit = love father" using oneLove oneWisdom by metis
  have first: "father \<noteq> spirit" using procession by auto
  have second: "father \<noteq> son" using generation by auto
  show ?thesis using first second eqLove oneWisdom by metis
qed

lemma the_two_relational_uses_remain_distinct_when_the_reader_has_excluded_a_cause_of_being_without_resolving_the_mode_of_love:
  fixes wisdom love :: "'expression"
    and ablative constitutive admitted explained :: "'expression \<Rightarrow> bool"
  assumes forms: "ablative wisdom \<and> ablative love"
    and denied: "\<not> admitted wisdom"
    and affirmed: "admitted love"
    and causal: "\<forall>e. constitutive e \<longrightarrow> \<not> admitted e"
    and reservation: "\<not> explained love"
  shows "(\<not> constitutive love \<and> admitted love \<and> \<not> explained love) \<and> \<not> (\<forall>x y. ablative x \<longrightarrow> ablative y \<longrightarrow> (admitted x \<longleftrightarrow> admitted y)) \<and> \<not> (\<forall>x. admitted x \<longrightarrow> explained x)"
proof -
  note prior = two_grammatically_parallel_ablatives_do_not_by_that_fact_have_the_same_causal_force[where wisdom=wisdom and love=love and ablative=ablative and constitutive=constitutive and admitted=admitted, OF forms denied affirmed causal]
  show ?thesis using prior affirmed reservation by blast
qed

end
