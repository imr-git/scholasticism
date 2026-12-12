theory Lombard_Relational_Reference_Arguments
  imports Lombard_Predication_Arguments
begin

lemma the_personal_term_word_is_not_distributed_with_the_essence:
  fixes father son :: "'person"
    and word :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes sonWord: "word son"
    and notFather: "\<not> word father"
    and shared: "nature son = nature father"
  shows "\<not> (\<forall>p q. nature p = nature q \<longrightarrow> word p \<longrightarrow> word q)"
  using assms by metis

lemma a_name_designating_a_bearer_cannot_be_a_property_only_sign:
  fixes fatherName :: "'name"
    and propertyOnly designatesBearer :: "'name \<Rightarrow> bool"
  assumes reference: "designatesBearer fatherName"
    and onlyProperty: "\<forall>n. propertyOnly n \<longrightarrow> \<not> designatesBearer n"
  shows "\<not> propertyOnly fatherName"
  using assms by metis

lemma a_begotten_human_begetter_separates_paternity_from_innascibility:
  fixes humanFather :: "'person"
    and begets wasBegotten :: "'person \<Rightarrow> bool"
  assumes parent: "begets humanFather"
    and birth: "wasBegotten humanFather"
  shows "\<not> (\<forall>p. begets p \<longrightarrow> \<not> wasBegotten p)"
  using assms by metis

lemma opposite_relational_birth_predicates_do_not_force_distinct_substances:
  fixes father son :: "'person"
    and born :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes fatherUnborn: "\<not> born father"
    and sonBorn: "born son"
    and shared: "nature father = nature son"
  shows "\<not> (\<forall>a b. \<not> born a \<longrightarrow> born b \<longrightarrow> nature a \<noteq> nature b)"
  using assms by metis

lemma principle_of_a_creature_need_not_be_principle_of_a_divine_person:
  fixes spirit creature :: "'being"
    and divine :: "'being \<Rightarrow> bool"
    and originates :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes creation: "originates spirit creature"
    and noDivineOrigin: "\<forall>x. divine x \<longrightarrow> \<not> originates spirit x"
  shows "(\<exists>x. originates spirit x) \<and> \<not> (\<exists>x. divine x \<and> originates spirit x)"
  using assms by metis

lemma a_new_title_of_refuge_can_arise_from_the_dependents_change:
  fixes before after :: "'state"
    and refugeOfThisPerson :: "'state \<Rightarrow> bool"
    and intrinsicAlteration :: "bool"
  assumes former: "\<not> refugeOfThisPerson before"
    and later: "refugeOfThisPerson after"
    and unchanged: "\<not> intrinsicAlteration"
  shows "\<not> (((\<not> refugeOfThisPerson before) \<and> refugeOfThisPerson after) \<longrightarrow> intrinsicAlteration)"
  using assms by metis

lemma the_deferred_self_relation_rule_fails_for_an_intrinsic_relation_even_when_the_gift_title_is_relative:
  fixes spirit recipient :: "'person"
    and gives intrinsic :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and giftTitle :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes selfGiving: "gives spirit spirit"
    and noIntrinsic: "\<not> intrinsic spirit spirit"
    and received: "giftTitle spirit recipient"
  shows "giftTitle spirit recipient \<and> \<not> (\<forall>giver gift. gives giver gift \<longrightarrow> intrinsic gift giver)"
proof
  show "giftTitle spirit recipient" using received .
  show "\<not> (\<forall>giver gift. gives giver gift \<longrightarrow> intrinsic gift giver)"
  proof
    assume transfer: "\<forall>giver gift. gives giver gift \<longrightarrow> intrinsic gift giver"
    have self: "intrinsic spirit spirit" by (rule the_deferred_argument_from_self_giving_yields_a_self_relation[where spirit=spirit and gives=gives and relatedToGiver=intrinsic, OF selfGiving transfer])
    show False using noIntrinsic self by blast
  qed
qed

lemma born_wisdom_can_denominate_the_begotten_person_while_wisdom_itself_is_essential:
  fixes father son :: "'person"
    and bornWisdom word :: "'expression"
    and refers :: "'expression \<Rightarrow> 'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and wise :: "'nature \<Rightarrow> bool"
    and begotten :: "'person \<Rightarrow> bool"
  assumes first: "refers bornWisdom = son"
    and second: "refers word = son"
    and birth: "begotten son"
    and common: "nature son = nature father"
    and wisdom: "wise (nature son)"
    and ungenerated: "\<not> begotten father"
  shows "refers bornWisdom = refers word \<and> begotten (refers bornWisdom) \<and> wise (nature father) \<and> \<not> (\<forall>x. wise (nature x) \<longrightarrow> begotten x)"
  using assms by metis

lemma paternity_and_principle_have_the_same_ground_in_the_generation_of_the_son:
  fixes father son :: "'person"
    and begets isFatherOf principleOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes generation: "begets father son"
    and fatherhood: "\<forall>x y. begets x y \<longrightarrow> isFatherOf x y"
    and origin: "\<forall>x y. begets x y \<longrightarrow> principleOf x y"
  shows "\<exists>x y. begets x y \<and> isFatherOf x y \<and> principleOf x y"
  using assms by metis

lemma the_objectors_essential_subject_blocks_unrestricted_substitution_of_father_for_begets:
  fixes essence :: "'subject"
    and calledFather begets :: "'subject \<Rightarrow> bool"
  assumes firstPremise: "calledFather essence"
    and secondPremise: "\<not> begets essence"
  shows "\<not> (\<forall>x. calledFather x \<longrightarrow> begets x) \<and> \<not> (\<forall>x. calledFather x \<longleftrightarrow> begets x)"
  using assms by metis

lemma negating_the_relative_terms_begotten_and_son_preserves_their_equivalence_and_the_reference_to_a_begetter:
  fixes born son unbegotten :: "'person \<Rightarrow> bool"
    and fromBegetter :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes personalSense: "\<forall>p. born p \<longleftrightarrow> son p"
    and origin: "\<forall>p. born p \<longleftrightarrow> (\<exists>q. fromBegetter p q)"
    and negativeSense: "\<forall>p. unbegotten p \<longleftrightarrow> \<not> born p"
  shows "\<forall>p. (unbegotten p \<longleftrightarrow> \<not> son p) \<and> (unbegotten p \<longleftrightarrow> \<not> (\<exists>q. fromBegetter p q))"
  using assms by metis

lemma a_later_created_subject_suffices_for_a_temporally_new_lordship_even_if_time_itself_did_not_begin_in_time:
  fixes earlier later :: "'time"
    and human :: "'person"
    and existsAt lordOf :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
  assumes absent: "\<not> existsAt human earlier"
    and created: "existsAt human later"
    and subject: "\<forall>p t. lordOf p t \<longrightarrow> existsAt p t"
    and rule: "\<forall>p t. existsAt p t \<longrightarrow> lordOf p t"
  shows "(\<not> lordOf human earlier \<and> lordOf human later) \<and> earlier \<noteq> later"
  using assms by metis

lemma the_coin_and_the_friend_distinguish_a_new_external_role_from_a_new_intrinsic_disposition:
  fixes before after :: "'time"
    and coinForm :: "'time \<Rightarrow> 'form"
    and isPrice friend :: "'time \<Rightarrow> bool"
    and disposition :: "'time \<Rightarrow> 'will"
  assumes sameCoin: "coinForm before = coinForm after"
    and formerPrice: "\<not> isPrice before"
    and price: "isPrice after"
    and formerFriendship: "\<not> friend before"
    and friendship: "friend after"
    and newLove: "\<forall>a b. \<not> friend a \<longrightarrow> friend b \<longrightarrow> disposition a \<noteq> disposition b"
  shows "(isPrice after \<and> \<not> isPrice before \<and> coinForm before = coinForm after) \<and> (disposition before \<noteq> disposition after) \<and> \<not> (\<forall>a b. \<not> isPrice a \<longrightarrow> isPrice b \<longrightarrow> coinForm a \<noteq> coinForm b)"
  using assms by metis

lemma a_principle_from_a_principle_can_be_coeternal_with_the_unbegotten_source:
  fixes father son :: "'person"
    and everlasting born unbegotten :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes origin: "fromPerson son father"
    and coeternal: "everlasting son"
    and generation: "born son"
    and unbegottenFather: "unbegotten father"
    and opposition: "\<forall>p. unbegotten p \<longrightarrow> \<not> born p"
  shows "(fromPerson son father \<and> father \<noteq> son) \<and> \<not> (\<forall>p. everlasting p \<longrightarrow> unbegotten p)"
proof -
 have distinction: "\<not> (\<forall>p. everlasting p \<longrightarrow> unbegotten p)"
  by (rule eternity_of_a_begotten_son_excludes_identifying_eternity_with_being_unbegotten[where son=son and everlasting=everlasting and born=born and unbegotten=unbegotten, OF coeternal generation opposition])
 show ?thesis using origin unbegottenFather opposition generation distinction by auto
qed

lemma prudent_silence_about_an_optional_title_is_compatible_with_its_licit_use:
  fixes dispute instruction :: "'occasion"
    and obliged permitted :: "'occasion \<Rightarrow> bool"
    and misused fitting :: "'occasion \<Rightarrow> bool"
  assumes disputation: "misused dispute"
    and audience: "fitting instruction"
    and discretion: "\<forall>occasion. misused occasion \<longrightarrow> \<not> obliged occasion"
    and liberty: "\<forall>occasion. fitting occasion \<longrightarrow> permitted occasion"
  shows "\<not> (\<forall>occasion. obliged occasion) \<and> \<not> (\<forall>occasion. \<not> permitted occasion) \<and> (\<exists>occasion. misused occasion \<and> \<not> obliged occasion) \<and> (\<exists>occasion. fitting occasion \<and> permitted occasion)"
  using assms by metis

lemma generation_and_common_spiration_distinguish_two_relative_grounds_of_being_a_principle:
  fixes father son spirit :: "'person"
    and paternity filiation spiration :: "'notion"
    and bears :: "'person \<Rightarrow> 'notion \<Rightarrow> bool"
    and ground :: "'person \<Rightarrow> 'person \<Rightarrow> 'notion"
  assumes personal: "\<not> bears son paternity \<and> \<not> bears father filiation"
    and common: "bears father spiration \<and> bears son spiration"
    and generation: "ground father son = paternity"
    and procession: "ground father spirit = spiration \<and> ground son spirit = spiration"
  shows "ground father son \<noteq> ground father spirit \<and> ground father spirit = ground son spirit \<and> ground son spirit \<noteq> filiation"
proof -
 have differing: "spiration \<noteq> paternity \<and> spiration \<noteq> filiation"
   by (rule common_spiration_excludes_two_private_notions[where father=father and son=son and paternity=paternity and filiation=filiation and spiration=spiration and bears=bears]; use common personal in blast)
 show ?thesis using differing generation procession by auto
qed

lemma the_three_distinct_modes_of_subsistence_do_not_factor_through_the_one_common_nature:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and mode :: "'person \<Rightarrow> 'mode"
  assumes modes: "mode father \<noteq> mode son \<and> mode son \<noteq> mode spirit \<and> mode father \<noteq> mode spirit"
    and common: "nature father = nature son \<and> nature son = nature spirit"
  shows "(father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit) \<and> (nature father = nature spirit) \<and> \<not> (\<exists>determine::'nature \<Rightarrow> 'mode. \<forall>p. determine (nature p) = mode p)"
proof -
 have fs: "father \<noteq> son" by (rule different_personal_properties_require_distinct_bearers[where characteristic=mode]; use modes in blast)
 have sh: "son \<noteq> spirit" by (rule different_personal_properties_require_distinct_bearers[where characteristic=mode]; use modes in blast)
 have fh: "father \<noteq> spirit" by (rule different_personal_properties_require_distinct_bearers[where characteristic=mode]; use modes in blast)
 show ?thesis using fs sh fh modes common by metis
qed

lemma consubstantiality_transfers_every_natural_attribute_without_transferring_the_mode_of_being_born:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and fits :: "'attribute \<Rightarrow> 'nature \<Rightarrow> bool"
    and possesses :: "'person \<Rightarrow> 'attribute \<Rightarrow> bool"
    and word timeless :: "'person \<Rightarrow> bool"
  assumes oneNature: "nature son = nature father"
    and natural: "\<forall>p a. possesses p a \<longleftrightarrow> fits a (nature p)"
    and birth: "word son"
    and fatherhood: "\<not> word father"
    and eternal: "timeless son"
  shows "(timeless son \<and> (\<forall>a. possesses son a \<longleftrightarrow> possesses father a)) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> word p \<longrightarrow> word q)"
proof -
 have distinction: "\<not> (\<forall>p q. nature p = nature q \<longrightarrow> word p \<longrightarrow> word q)"
  by (rule the_personal_term_word_is_not_distributed_with_the_essence[where father=father and son=son and word=word and nature=nature, OF birth fatherhood oneNature])
 show ?thesis using distinction natural oneNature eternal by metis
qed

lemma the_common_bearer_of_the_two_natures_of_christ_does_not_erode_their_distinctive_natural_properties:
  fixes divinity humanity :: "'nature"
    and word :: "'person"
    and inPerson :: "'nature \<Rightarrow> 'person"
    and mark :: "'nature \<Rightarrow> 'trait"
  assumes union: "inPerson divinity = word \<and> inPerson humanity = word"
    and properties: "mark divinity \<noteq> mark humanity"
  shows "(divinity \<noteq> humanity \<and> inPerson divinity = inPerson humanity) \<and> \<not> (\<forall>n m. inPerson n = inPerson m \<longrightarrow> mark n = mark m)"
  using assms by metis

lemma one_essential_wisdom_can_be_predicated_of_the_distinct_relatives_named_by_begotten_wisdom:
  fixes father son :: "'person"
    and nature wisdom :: "'person \<Rightarrow> 'nature"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes oneEssence: "nature son = nature father"
    and simplicity: "\<forall>p. wisdom p = nature p"
    and origin: "fromPerson son father"
    and noSelf: "\<forall>p. \<not> fromPerson p p"
  shows "(wisdom son = wisdom father \<and> fromPerson son father) \<and> (\<exists>p q. fromPerson p q \<and> wisdom p = wisdom q \<and> p \<noteq> q) \<and> \<not> (\<forall>p q. wisdom p = wisdom q \<longrightarrow> \<not> fromPerson p q)"
proof -
 have shared: "wisdom son = wisdom father" using simplicity oneEssence by simp
 have personal: "(\<exists>p q. fromPerson p q \<and> wisdom p = wisdom q \<and> p \<noteq> q) \<and> \<not> (\<forall>p q. wisdom p = wisdom q \<longrightarrow> \<not> fromPerson p q)"
  by (rule two_personal_bearers_can_be_named_wisdom_from_wisdom_under_one_essential_predication[where father=father and son=son and wisdom=wisdom and fromPerson=fromPerson, OF origin noSelf shared])
 show ?thesis using shared origin personal by blast
qed

lemma an_essential_wisdom_begotten_by_the_same_essential_wisdom_would_require_self_generation:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and personalOrigin :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and producesNature :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes generation: "personalOrigin father son"
    and one: "nature father = nature son"
    and noSelf: "\<forall>n. \<not> producesNature n n"
  shows "(personalOrigin father son \<and> \<not> producesNature (nature father) (nature son)) \<and> \<not> (\<forall>p q. personalOrigin p q \<longrightarrow> producesNature (nature p) (nature q))"
proof -
 have excluded: "\<not> producesNature (nature father) (nature son)"
  by (rule substituting_the_same_reality_for_its_begetter_would_give_self_generation[where subject="nature father" and object="nature son" and generates=producesNature, OF one noSelf])
 show ?thesis using excluded generation by blast
qed

lemma the_begotten_wisdom_expression_preserves_both_the_subsisting_bearer_and_the_property:
  fixes father son :: "'person"
    and bornWisdom word :: "'expression"
    and refers :: "'expression \<Rightarrow> 'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and wise :: "'nature \<Rightarrow> bool"
    and begotten :: "'person \<Rightarrow> bool"
    and namesBearer abstractsPropertyOnly :: "'expression \<Rightarrow> bool"
  assumes first: "refers bornWisdom = son"
    and second: "refers word = son"
    and birth: "begotten son"
    and common: "nature son = nature father"
    and wisdom: "wise (nature son)"
    and unbegotten: "\<not> begotten father"
    and designation: "\<forall>e. refers e = son \<longrightarrow> namesBearer e"
    and abstraction: "\<forall>e. abstractsPropertyOnly e \<longrightarrow> \<not> namesBearer e"
  shows "(refers bornWisdom = refers word \<and> begotten (refers bornWisdom)) \<and> (wise (nature father) \<and> \<not> abstractsPropertyOnly bornWisdom)"
proof -
 have reading: "refers bornWisdom = refers word \<and> begotten (refers bornWisdom) \<and> wise (nature father)"
  using born_wisdom_can_denominate_the_begotten_person_while_wisdom_itself_is_essential[where father=father and son=son and bornWisdom=bornWisdom and word=word and refers=refers and nature=nature and wise=wise and begotten=begotten, OF first second birth common wisdom unbegotten] by blast
 have bearer: "\<not> abstractsPropertyOnly bornWisdom"
  by (rule a_name_designating_a_bearer_cannot_be_a_property_only_sign[where fatherName=bornWisdom and propertyOnly=abstractsPropertyOnly and designatesBearer=namesBearer, OF _ abstraction]; use first designation in blast)
 show ?thesis using reading bearer by blast
qed

lemma the_fathers_being_the_original_of_the_image_does_not_make_him_a_second_image:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes witness: "imageOf son father"
    and roles: "\<forall>i p. imageOf i p \<longrightarrow> i = son \<and> p = father"
    and distinct: "father \<noteq> son"
    and shared: "nature son = nature father"
  shows "(imageOf son father \<and> \<not> (\<exists>p. imageOf father p)) \<and> \<not> (\<exists>p. imageOf p p) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> (\<exists>original. imageOf p original) \<longrightarrow> (\<exists>original. imageOf q original))"
proof -
 have noFather: "\<not> (\<exists>p. imageOf father p)" using roles distinct by blast
 have noSelf: "\<not> (\<exists>p. imageOf p p)" using roles distinct by blast
 have sonImage: "\<exists>p. imageOf son p" using witness by blast
 note limited = the_personal_term_word_is_not_distributed_with_the_essence[where father=father and son=son and nature=nature and word="\<lambda>x. \<exists>p. imageOf x p", OF sonImage noFather shared]
 show ?thesis using witness noFather noSelf limited by blast
qed

lemma the_terms_father_and_begetter_reverse_the_reference_of_son_and_begotten_without_changing_the_two_persons:
  fixes father son :: "'person"
    and begets fatherOf sonOf begottenOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes generation: "begets father son"
    and origin: "\<forall>p c. fatherOf p c \<longleftrightarrow> begets p c"
    and sonship: "\<forall>c p. sonOf c p \<longleftrightarrow> fatherOf p c"
    and passiveTitle: "\<forall>c p. begottenOf c p \<longleftrightarrow> begets p c"
    and asymmetry: "\<forall>p c. begets p c \<longrightarrow> \<not> begets c p"
  shows "(fatherOf father son \<and> sonOf son father \<and> begottenOf son father) \<and> (\<forall>c p. sonOf c p \<longleftrightarrow> begottenOf c p) \<and> \<not> sonOf father son"
  using assms by metis

lemma wisdom_can_be_common_to_the_original_and_his_image_although_the_relative_title_cannot_be_an_essential_name:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and wiseIn :: "'nature \<Rightarrow> bool"
  assumes witness: "imageOf son father"
    and roles: "\<forall>i p. imageOf i p \<longrightarrow> i = son \<and> p = father"
    and distinct: "father \<noteq> son"
    and shared: "nature son = nature father"
    and wisdom: "wiseIn (nature son)"
  shows "(wiseIn (nature son) \<and> wiseIn (nature father)) \<and> \<not> (\<exists>naturalTitle::'nature \<Rightarrow> bool. \<forall>p. (\<exists>original. imageOf p original) \<longleftrightarrow> naturalTitle (nature p))"
proof -
 note imageRole = the_fathers_being_the_original_of_the_image_does_not_make_him_a_second_image[where father=father and son=son and nature=nature and imageOf=imageOf, OF witness roles distinct shared]
 show ?thesis using imageRole wisdom shared by metis
qed

lemma the_common_model_of_human_creation_can_belong_to_the_father_and_the_son_while_only_the_son_is_the_personal_image:
  fixes father son :: "'person"
    and model :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes sonImage: "imageOf son father"
    and roles: "\<forall>i p. imageOf i p \<longrightarrow> i = son \<and> p = father"
    and distinct: "father \<noteq> son"
    and fatherModel: "nature father = model"
    and sonModel: "nature son = model"
  shows "(nature father = model \<and> nature son = model) \<and> (imageOf son father \<and> \<not> (\<exists>p. imageOf father p)) \<and> \<not> (\<forall>p. nature p = model \<longrightarrow> (\<exists>original. imageOf p original))"
proof -
 have shared: "nature son = nature father" using fatherModel sonModel by simp
 note named = the_fathers_being_the_original_of_the_image_does_not_make_him_a_second_image[where father=father and son=son and nature=nature and imageOf=imageOf, OF sonImage roles distinct shared]
 show ?thesis using named fatherModel sonModel by blast
qed

lemma fulgentiuss_singular_image_excludes_unequal_divine_natures_with_the_added_premise_about_their_exemplars:
  fixes father son spirit :: "'person"
    and common :: "'model"
    and nature :: "'person \<Rightarrow> 'nature"
    and exemplar :: "'person \<Rightarrow> 'model"
    and unequal :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes three: "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
    and one: "exemplar father = common \<and> exemplar son = common \<and> exemplar spirit = common"
    and pluralImages: "\<forall>p q. unequal (nature p) (nature q) \<longrightarrow> exemplar p \<noteq> exemplar q"
  shows "(father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit) \<and> (\<not> unequal (nature father) (nature son) \<and> \<not> unequal (nature father) (nature spirit) \<and> \<not> unequal (nature son) (nature spirit))"
  using assms by metis

lemma hilarys_common_exemplar_excludes_reading_the_one_addressed_in_genesis_as_god_in_name_only:
  fixes speaker addressed :: "'person"
    and model :: "'person \<Rightarrow> 'model"
    and trueGod nominalGod :: "'person \<Rightarrow> bool"
  assumes first: "trueGod speaker"
    and common: "model speaker = model addressed"
    and incompatible: "\<forall>x y. trueGod x \<longrightarrow> nominalGod y \<longrightarrow> model x \<noteq> model y"
    and alternatives: "trueGod addressed \<or> nominalGod addressed"
  shows "(trueGod speaker \<and> trueGod addressed) \<and> \<not> nominalGod addressed"
  using assms by metis

lemma having_one_bearer_in_the_trinity_does_not_by_itself_make_the_grounds_of_two_titles_interchangeable:
  fixes father human :: "'person"
    and fatherName unbegottenName :: "'title"
    and denotes :: "'title \<Rightarrow> 'person"
    and isParent wasBorn :: "'person \<Rightarrow> bool"
    and grounds :: "'title \<Rightarrow> 'person \<Rightarrow> bool"
  assumes first: "denotes fatherName = father"
    and second: "denotes unbegottenName = father"
    and paternal: "\<forall>p. isParent p \<longrightarrow> grounds fatherName p"
    and negative: "\<forall>p. grounds unbegottenName p \<longrightarrow> \<not> wasBorn p"
    and parent: "isParent human"
    and birth: "wasBorn human"
  shows "(denotes fatherName = denotes unbegottenName \<and> \<not> (\<forall>p. grounds fatherName p \<longrightarrow> grounds unbegottenName p)) \<and> \<not> (\<forall>s t. denotes s = denotes t \<longrightarrow> (\<forall>p. grounds s p \<longleftrightarrow> grounds t p))"
proof -
 note witness = a_begotten_human_begetter_separates_paternity_from_innascibility[where humanFather=human and begets=isParent and wasBegotten=wasBorn, OF parent birth]
 have shared: "denotes fatherName = denotes unbegottenName" using first second by simp
 have separate: "\<not> (\<forall>p. grounds fatherName p \<longrightarrow> grounds unbegottenName p)" using witness paternal negative by (meson)
 show ?thesis using shared separate by (metis)
qed

lemma the_birth_specified_in_begotten_wisdom_explains_why_word_and_image_have_the_same_personal_reference_although_wisdom_is_common:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and wise :: "'nature \<Rightarrow> bool"
    and imageOf wordOf bornOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes likeness: "imageOf son father"
    and roles: "\<forall>p q. imageOf p q \<longrightarrow> p = son \<and> q = father"
    and distinct: "father \<noteq> son"
    and same: "nature son = nature father"
    and wisdom: "wise (nature son)"
    and wordBirth: "\<forall>p q. wordOf p q \<longleftrightarrow> bornOf p q"
    and imageBirth: "\<forall>p q. imageOf p q \<longleftrightarrow> bornOf p q"
  shows "(\<forall>p q. (wise (nature p) \<and> bornOf p q) \<longleftrightarrow> (wordOf p q \<and> imageOf p q)) \<and> (wise (nature father) \<and> \<not> (\<exists>q. bornOf father q)) \<and> \<not> (\<exists>naturalTitle::'nature \<Rightarrow> bool. \<forall>p. (\<exists>q. bornOf p q) \<longleftrightarrow> naturalTitle (nature p))"
proof -
 note earlier = wisdom_can_be_common_to_the_original_and_his_image_although_the_relative_title_cannot_be_an_essential_name[where father=father and son=son and nature=nature and imageOf=imageOf and wiseIn=wise, OF likeness roles distinct same wisdom]
 have subject: "\<And>p q. bornOf p q \<Longrightarrow> p = son" using imageBirth roles by blast
 have born_wise: "\<And>p q. bornOf p q \<Longrightarrow> wise (nature p)" using subject wisdom by auto
 have compound: "\<forall>p q. (wise (nature p) \<and> bornOf p q) \<longleftrightarrow> (wordOf p q \<and> imageOf p q)" using wordBirth imageBirth born_wise by (meson)
 have excluded: "\<not> (\<exists>q. bornOf father q)" using subject distinct by blast
 have image_iff: "\<And>p. (\<exists>q. imageOf p q) \<longleftrightarrow> (\<exists>q. bornOf p q)" using imageBirth by auto
 have no_title: "\<not> (\<exists>t. \<forall>p. (\<exists>q. bornOf p q) \<longleftrightarrow> t (nature p))"
 proof
  assume "\<exists>t. \<forall>p. (\<exists>q. bornOf p q) \<longleftrightarrow> t (nature p)"
  then obtain t where eq: "\<And>p. (\<exists>q. bornOf p q) \<longleftrightarrow> t (nature p)" by auto
  have yes: "\<forall>p. (\<exists>q. imageOf p q) \<longleftrightarrow> t (nature p)" using eq image_iff by simp
  have no: "\<not> (\<exists>t. \<forall>p. (\<exists>q. imageOf p q) \<longleftrightarrow> t (nature p))" by (rule conjunct2[OF earlier])
  from no yes show False by blast
 qed
 show ?thesis using compound earlier excluded no_title by simp
qed

lemma removing_the_outgoing_generation_from_a_description_does_not_change_whether_its_subject_is_described_as_having_a_begetter:
  fixes withChild withoutChild :: "'description"
    and humanFather :: "'person"
    and receives gives :: "'description \<Rightarrow> bool"
    and begets born :: "'person \<Rightarrow> bool"
  assumes unchanged: "receives withoutChild \<longleftrightarrow> receives withChild"
    and withoutOrigin: "\<not> receives withChild"
    and variation: "gives withChild \<and> \<not> gives withoutChild"
    and parent: "begets humanFather"
    and birth: "born humanFather"
  shows "(\<not> receives withChild \<and> \<not> receives withoutChild \<and> withChild \<noteq> withoutChild) \<and> \<not> (\<forall>x. \<not> receives x \<longrightarrow> gives x) \<and> \<not> (\<forall>x. begets x \<longrightarrow> \<not> born x)"
proof -
 note reverse = a_begotten_human_begetter_separates_paternity_from_innascibility[where humanFather=humanFather and begets=begets and wasBegotten=born, OF parent birth]
 have noOrigin: "\<not> receives withoutChild" using unchanged withoutOrigin by blast
 show ?thesis using withoutOrigin noOrigin variation reverse by blast
qed

lemma the_absence_of_a_latin_compound_for_nonson_leaves_its_relative_negation_expressible:
  fixes analytic synthetic unavailable :: "'form"
    and accepted :: "'form \<Rightarrow> bool"
    and means :: "'form \<Rightarrow> 'person \<Rightarrow> bool"
    and born son unbegotten :: "'person \<Rightarrow> bool"
    and fromBegetter :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes custom: "accepted analytic \<and> accepted synthetic \<and> \<not> accepted unavailable"
    and birth: "\<forall>p. born p \<longleftrightarrow> son p"
    and origin: "\<forall>p. born p \<longleftrightarrow> (\<exists>q. fromBegetter p q)"
    and negative: "\<forall>p. unbegotten p \<longleftrightarrow> \<not> born p"
    and freeWords: "\<forall>p. means analytic p \<longleftrightarrow> \<not> son p"
    and compound: "\<forall>p. means synthetic p \<longleftrightarrow> unbegotten p"
  shows "(\<forall>p. (means analytic p \<longleftrightarrow> means synthetic p) \<and> (means analytic p \<longleftrightarrow> \<not> (\<exists>q. fromBegetter p q))) \<and> (accepted synthetic \<and> \<not> accepted unavailable) \<and> (\<exists>f. accepted f \<and> (\<forall>p. means f p \<longleftrightarrow> \<not> son p))"
proof -
 note meaning = negating_the_relative_terms_begotten_and_son_preserves_their_equivalence_and_the_reference_to_a_begetter[where born=born and son=son and unbegotten=unbegotten and fromBegetter=fromBegetter, OF birth origin negative]
 have matching: "\<forall>p. (means analytic p \<longleftrightarrow> means synthetic p) \<and> (means analytic p \<longleftrightarrow> \<not> (\<exists>q. fromBegetter p q))" using meaning freeWords compound by meson
 show ?thesis using matching custom freeWords by blast
qed

lemma the_two_reported_uses_of_nonbegotten_agree_on_the_spirits_absence_of_birth_and_differ_on_the_scope_of_the_negative_title:
  fixes father son spirit :: "'person"
    and narrow broad :: "'usage"
    and born title :: "'person \<Rightarrow> bool"
    and admits :: "'usage \<Rightarrow> 'person \<Rightarrow> bool"
  assumes spiritOther: "spirit \<noteq> father"
    and nonbirth: "\<not> born spirit"
    and filiation: "born son"
    and fatherTitle: "title father"
    and reserved: "\<forall>p. title p \<longrightarrow> p = father"
    and first: "\<forall>p. admits narrow p \<longleftrightarrow> title p"
    and second: "\<forall>p. admits broad p \<longleftrightarrow> \<not> born p"
  shows "(\<not> born spirit \<and> \<not> title spirit \<and> \<not> admits narrow spirit \<and> admits broad spirit) \<and> (admits narrow father \<and> \<not> admits broad son) \<and> narrow \<noteq> broad"
  using assms by metis

lemma each_unique_property_of_origin_can_belong_to_one_person_while_its_bearer_shares_the_divine_nature_with_another:
  fixes father son :: "'person"
    and unborn onlyBegotten born :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
  assumes first: "unborn father"
    and second: "onlyBegotten son"
    and uniqueFirst: "\<forall>p. unborn p \<longrightarrow> p = father"
    and uniqueSecond: "\<forall>p. onlyBegotten p \<longrightarrow> p = son"
    and origin: "\<not> born father \<and> born son"
    and one: "nature father = nature son"
  shows "(father \<noteq> son \<and> \<not> unborn son \<and> \<not> onlyBegotten father) \<and> (\<exists>p. p \<noteq> father \<and> nature p = nature father) \<and> \<not> (\<forall>p r. \<not> born p \<longrightarrow> born r \<longrightarrow> nature p \<noteq> nature r) \<and> (\<exists>p. unborn p) \<and> (\<exists>p. onlyBegotten p)"
proof -
 have different: "father \<noteq> son" using origin by blast
 note test = opposite_relational_birth_predicates_do_not_force_distinct_substances[where father=father and son=son and born=born and nature=nature, OF conjunct1[OF origin] conjunct2[OF origin] one]
 show ?thesis using different test first second uniqueFirst uniqueSecond one by metis
qed

lemma hilarys_reading_of_the_psalms_anointing_distinguishes_the_grammatical_participants_without_supplying_a_second_divinity:
  fixes anointer anointed :: "'person"
    and divine :: "'nature"
    and originates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and calledGod :: "'person \<Rightarrow> bool"
  assumes origin: "originates anointed anointer"
    and irreflexive: "\<forall>p. \<not> originates p p"
    and vocative: "calledGod anointed"
    and possessive: "calledGod anointer"
    and confession: "\<forall>p. calledGod p \<longrightarrow> nature p = divine"
  shows "(anointed \<noteq> anointer \<and> nature anointed = nature anointer) \<and> \<not> (\<forall>p q. originates p q \<longrightarrow> nature p \<noteq> nature q) \<and> \<not> (\<forall>p q. calledGod p \<longrightarrow> calledGod q \<longrightarrow> p = q)"
  using assms by metis

lemma an_objection_prohibiting_all_unwritten_names_applies_its_own_rule_to_the_objections_term_unbegotten:
  fixes ungenerated substance :: "'term"
    and usedByObjector usedByRespondent written :: "'term \<Rightarrow> bool"
  assumes objection: "usedByObjector ungenerated"
    and absence: "\<not> written ungenerated"
    and reply: "usedByRespondent substance"
    and hebrews: "written substance"
  shows "(ungenerated \<noteq> substance \<and> usedByObjector ungenerated \<and> usedByRespondent substance) \<and> \<not> (\<forall>w. usedByObjector w \<longrightarrow> written w) \<and> \<not> (\<forall>w. usedByRespondent w \<longrightarrow> \<not> written w)"
  using assms by metis

lemma the_same_essential_ground_of_the_fathers_and_the_sons_being_does_not_identify_their_personal_grounds:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and necessaryGround :: "'nature \<Rightarrow> 'ground"
    and groundOfBeing :: "'person \<Rightarrow> 'ground"
    and personalGround :: "'person \<Rightarrow> 'ground"
  assumes one: "nature father = nature son"
    and essential: "\<forall>p. groundOfBeing p = necessaryGround (nature p)"
    and difference: "personalGround father \<noteq> personalGround son"
  shows "(groundOfBeing father = groundOfBeing son \<and> personalGround father \<noteq> personalGround son \<and> father \<noteq> son) \<and> \<not> (\<forall>p r. groundOfBeing p = groundOfBeing r \<longrightarrow> personalGround p = personalGround r)"
  using assms by metis

lemma agreement_on_the_three_properties_under_two_descriptions_is_compatible_with_the_failure_of_unrestricted_predicate_substitution:
  fixes father son spirit :: "'person"
    and standing origin :: "'person \<Rightarrow> 'property"
    and essence :: "'subject"
    and calledFather begets :: "'subject \<Rightarrow> bool"
  assumes grounds: "\<forall>p. standing p = origin p"
    and essentialUse: "calledFather essence"
    and noGeneration: "\<not> begets essence"
  shows "(standing father = origin father \<and> standing son = origin son \<and> standing spirit = origin spirit) \<and> \<not> (\<forall>x. calledFather x \<longleftrightarrow> begets x)"
proof -
  note limit = the_objectors_essential_subject_blocks_unrestricted_substitution_of_father_for_begets[where essence=essence and calledFather=calledFather and begets=begets, OF essentialUse noGeneration]
  show ?thesis using grounds limit by simp
qed

lemma the_personal_name_and_the_bare_relation_can_mark_the_same_origin_without_designating_the_same_kind_of_subject:
  fixes fatherName generation :: "'name"
    and mark :: "'name \<Rightarrow> 'property"
    and designates propertyOnly :: "'name \<Rightarrow> bool"
  assumes same: "mark fatherName = mark generation"
    and personal: "designates fatherName"
    and bare: "\<not> designates generation"
    and exclusive: "\<forall>n. propertyOnly n \<longrightarrow> \<not> designates n"
  shows "fatherName \<noteq> generation \<and> mark fatherName = mark generation \<and> \<not> propertyOnly fatherName"
proof -
  note name = a_name_designating_a_bearer_cannot_be_a_property_only_sign[where fatherName=fatherName and propertyOnly=propertyOnly and designatesBearer=designates, OF personal exclusive]
  show ?thesis using name same personal bare by auto
qed

lemma the_persistence_of_personal_distinction_does_not_make_the_damascenes_three_hypostases_separable:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and mode :: "'person \<Rightarrow> 'mode"
    and separate :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes modes: "mode father \<noteq> mode son \<and> mode son \<noteq> mode spirit \<and> mode father \<noteq> mode spirit"
    and common: "nature father = nature son \<and> nature son = nature spirit"
    and separation: "\<forall>p q. separate p q \<longrightarrow> nature p \<noteq> nature q"
  shows "(father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit) \<and> (\<not> separate father son \<and> \<not> separate son spirit \<and> \<not> separate father spirit) \<and> \<not> (\<forall>p q. mode p \<noteq> mode q \<longrightarrow> separate p q)"
proof -
  note states = the_three_distinct_modes_of_subsistence_do_not_factor_through_the_one_common_nature[where father=father and son=son and spirit=spirit and nature=nature and mode=mode, OF modes common]
  have near: "\<not> separate father son" using separation[rule_format, of father son] common by blast
  have nextPair: "\<not> separate son spirit" using separation[rule_format, of son spirit] common by blast
  have lastPair: "\<not> separate father spirit" using separation[rule_format, of father spirit] states by blast
  show ?thesis using states near nextPair lastPair modes by blast
qed

lemma one_common_wisdom_and_one_relative_word_do_not_make_the_father_wise_by_a_perfection_received_from_his_son:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and wise :: "'nature \<Rightarrow> bool"
    and word :: "'person \<Rightarrow> bool"
    and getsWisdom beingFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes shared: "nature son = nature father"
    and wisdom: "wise (nature son)"
    and sonWord: "word son"
    and fatherTitle: "\<not> word father"
    and simplicity: "getsWisdom father son \<longrightarrow> beingFrom father son"
    and origin: "\<not> beingFrom father son"
  shows "(wise (nature son) \<and> wise (nature father)) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> word p \<longrightarrow> word q) \<and> \<not> getsWisdom father son"
proof -
  note different = the_personal_term_word_is_not_distributed_with_the_essence[where father=father and son=son and word=word and nature=nature, OF sonWord fatherTitle shared]
  show ?thesis using different wisdom shared simplicity origin by auto
qed

lemma a_common_essential_name_can_fill_both_places_in_a_statement_of_origin_even_though_the_whole_statement_does_not_apply_to_both_subjects:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and divine :: "'nature \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes shared: "nature son = nature father"
    and deity: "divine (nature son)"
    and born: "fromPerson son father"
    and noOrigin: "\<forall>p. \<not> fromPerson father p"
  shows "(divine (nature father) \<and> divine (nature son)) \<and> fromPerson son father \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> fromPerson p father \<longrightarrow> fromPerson q father)"
proof -
  note directed = god_from_god_has_directed_personal_reference[where father=father and son=son and nature=nature and fromPerson=fromPerson, OF shared born noOrigin]
  have impossible: "\<not> fromPerson father father" using noOrigin by blast
  show ?thesis using directed deity shared impossible by (metis)
qed

lemma the_name_god_in_statements_of_birth_passion_and_death_identifies_the_incarnate_bearer_without_attributing_his_suffering_to_each_person:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and deity :: "'nature"
    and born suffered died :: "'person \<Rightarrow> bool"
  assumes one: "nature father = deity \<and> nature son = deity"
    and history: "born son \<and> suffered son \<and> died son"
    and fatherHistory: "\<not> suffered father"
  shows "(\<exists>p. nature p = deity \<and> born p \<and> suffered p \<and> died p) \<and> \<not> (\<forall>p. nature p = deity \<longrightarrow> suffered p) \<and> father \<noteq> son"
using assms by auto

lemma repeating_one_exclusive_personal_name_at_both_ends_of_origin_fails_where_the_common_essential_name_can_be_repeated:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and light :: "'nature \<Rightarrow> bool"
    and title :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes shared: "nature son = nature father"
    and bright: "light (nature son)"
    and birth: "fromPerson son father"
    and unique: "\<forall>p. title p \<longrightarrow> p = son"
    and irreflexive: "\<forall>p. \<not> fromPerson p p"
  shows "(\<exists>p q. light (nature p) \<and> light (nature q) \<and> fromPerson p q) \<and> \<not> (\<exists>p q. title p \<and> title q \<and> fromPerson p q)"
proof -
  have both: "\<exists>p q. light (nature p) \<and> light (nature q) \<and> fromPerson p q" by (intro exI[of _ son] exI[of _ father]) (use shared bright birth in auto)
  have same: "\<forall>p q. title p \<longrightarrow> title q \<longrightarrow> p = q" using unique by metis
  have excluded: "\<not> (\<exists>p q. title p \<and> title q \<and> fromPerson p q)" using same irreflexive by metis
  show ?thesis using both excluded by blast
qed

lemma the_reply_about_the_one_good_god_includes_the_son_and_spirit_even_though_the_fathers_proper_name_identifies_one_subject:
  fixes father son spirit :: "'person"
    and deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and good :: "'nature \<Rightarrow> bool"
    and paternal :: "'person \<Rightarrow> bool"
  assumes one: "\<forall>p. nature p = deity"
    and goodness: "good deity"
    and different: "father \<noteq> son \<and> father \<noteq> spirit"
    and proper: "\<forall>p. paternal p \<longrightarrow> p = father"
  shows "(good (nature father) \<and> good (nature son) \<and> good (nature spirit)) \<and> (\<not> paternal son \<and> \<not> paternal spirit) \<and> \<not> (\<forall>p. good (nature p) \<longrightarrow> paternal p)"
proof -
  have sharedGood: "\<forall>p. good (nature p)" using one goodness by simp
  have apart: "\<not> paternal son \<and> \<not> paternal spirit" using proper[rule_format, of son] proper[rule_format, of spirit] different by auto
  show ?thesis using sharedGood apart by blast
qed

lemma a_begetter_who_could_precede_his_son_in_existence_would_not_always_have_the_very_son_through_whom_he_is_father:
  fixes existsFather existsSon hasSon :: "'time \<Rightarrow> bool"
  assumes eternal: "\<forall>t. existsFather t"
    and correlation: "\<forall>t. existsFather t \<longrightarrow> hasSon t"
    and actual: "\<forall>t. hasSon t \<longrightarrow> existsSon t"
  shows "(\<forall>t. existsSon t) \<and> \<not> (\<exists>t. existsFather t \<and> \<not> existsSon t)"
using assms by auto

lemma the_unique_constitutive_ground_of_each_personal_role_identifies_the_two_accounts_without_making_coextensive_predicates_identical:
  fixes father son spirit :: "'person"
    and standing origin :: "'person \<Rightarrow> 'property"
    and groundsRole :: "'person \<Rightarrow> 'property \<Rightarrow> bool"
    and essence :: "'subject"
    and calledFather begets :: "'subject \<Rightarrow> bool"
  assumes standingGround: "\<forall>p. groundsRole p (standing p)"
    and originGround: "\<forall>p. groundsRole p (origin p)"
    and unique: "\<forall>p g h. groundsRole p g \<longrightarrow> groundsRole p h \<longrightarrow> g = h"
    and essentialUse: "calledFather essence"
    and noGeneration: "\<not> begets essence"
  shows "(\<forall>p. standing p = origin p) \<and> (standing father = origin father \<and> standing son = origin son \<and> standing spirit = origin spirit) \<and> \<not> (\<forall>x. calledFather x \<longleftrightarrow> begets x)"
proof -
  have same: "\<forall>p. standing p = origin p" using standingGround originGround unique by metis
  note usingGrounds = agreement_on_the_three_properties_under_two_descriptions_is_compatible_with_the_failure_of_unrestricted_predicate_substitution[where father=father and son=son and spirit=spirit and standing=standing and origin=origin and essence=essence and calledFather=calledFather and begets=begets, OF same essentialUse noGeneration]
  show ?thesis using same usingGrounds by blast
qed

lemma denial_of_birth_denies_every_begetter_of_the_subject_without_supplying_another_subject_from_whom_he_is_begotten:
  fixes p :: "'person"
    and born son unbegotten :: "'person \<Rightarrow> bool"
    and fromBegetter :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes personalSense: "\<forall>x. born x \<longleftrightarrow> son x"
    and origin: "\<forall>x. born x \<longleftrightarrow> (\<exists>y. fromBegetter x y)"
    and negativeSense: "\<forall>x. unbegotten x \<longleftrightarrow> \<not> born x"
    and designation: "unbegotten p"
  shows "\<not> son p \<and> (\<forall>q. \<not> fromBegetter p q) \<and> \<not> (\<exists>q. \<not> son q \<and> fromBegetter p q)"
proof -
  note readings = negating_the_relative_terms_begotten_and_son_preserves_their_equivalence_and_the_reference_to_a_begetter[where born=born and son=son and unbegotten=unbegotten and fromBegetter=fromBegetter, OF personalSense origin negativeSense]
  show ?thesis using readings[rule_format, of p] designation by blast
qed

lemma the_procession_of_the_spirit_shows_why_the_denial_of_birth_need_not_confer_the_fathers_title_of_being_from_no_one:
  fixes father son spirit :: "'person"
    and born reserved :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes unique: "\<forall>p. born p \<longrightarrow> p = son"
    and distinct: "spirit \<noteq> son"
    and procession: "fromPerson spirit father"
    and unoriginate: "\<forall>p. \<not> fromPerson father p"
    and strictUse: "\<forall>p. reserved p \<longleftrightarrow> (\<forall>q. \<not> fromPerson p q)"
  shows "reserved father \<and> \<not> reserved spirit \<and> (\<exists>p. \<not> born p \<and> \<not> reserved p) \<and> \<not> (\<forall>p. \<not> born p \<longrightarrow> reserved p)"
proof -
  note prior = nonbirth_is_weaker_than_absence_of_origin[where born=born and fromPerson=fromPerson and father=father and son=son and spirit=spirit, OF unique distinct procession unoriginate]
  obtain p q where p: "\<not> born p" "fromPerson p q" using prior by blast
  have absent: "\<not> reserved p" using strictUse[rule_format, of p] p by blast
  have here: "\<exists>p. \<not> born p \<and> \<not> reserved p" using p absent by blast
  have first: "reserved father" using strictUse[rule_format, of father] unoriginate by blast
  have second: "\<not> reserved spirit" using strictUse[rule_format, of spirit] procession by blast
  show ?thesis using first second here by blast
qed

lemma hilarys_identification_of_the_one_worshipped_in_the_song_of_moses_with_the_one_at_the_bush_distinguishes_him_from_a_worshipping_angel:
  fixes speaker appeared recipient son :: "'person"
    and divine worshipper :: "'person \<Rightarrow> bool"
    and worships :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes bush: "speaker = appeared \<and> divine speaker"
    and joseph: "appeared = son"
    and song: "recipient = son"
    and command: "\<forall>p. worshipper p \<longrightarrow> worships p recipient"
    and distinctRoles: "\<forall>p. worshipper p \<longrightarrow> \<not> worships p p"
  shows "divine recipient \<and> speaker = son \<and> (\<forall>p. worshipper p \<longrightarrow> p \<noteq> son)"
proof -
  have identity: "speaker = son" using bush joseph by simp
  have recipientGod: "divine recipient" using identity song bush by metis
  have apart: "\<forall>p. worshipper p \<longrightarrow> p \<noteq> son" using command distinctRoles song by metis
  show ?thesis using recipientGod identity apart by blast
qed

lemma ambroses_argument_from_natural_generation_to_equality_of_power_survives_rewording_the_question_as_begotten_and_unbegotten:
  fixes father son :: "'person"
    and born :: "'person \<Rightarrow> bool"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and measure :: "'nature \<Rightarrow> 'power"
  assumes generation: "begets father son"
    and naturalBirth: "\<forall>p q. begets p q \<longrightarrow> nature p = nature q"
    and opposed: "\<not> born father \<and> born son"
  shows "(nature father = nature son \<and> measure (nature father) = measure (nature son)) \<and> \<not> (\<forall>p q. \<not> born p \<longrightarrow> born q \<longrightarrow> nature p \<noteq> nature q)"
proof -
  have common: "nature father = nature son" using naturalBirth[rule_format, of father son] generation by blast
  have first: "\<not> born father" and second: "born son" using opposed by auto
  note prior = opposite_relational_birth_predicates_do_not_force_distinct_substances[where father=father and son=son and born=born and nature=nature, OF first second common]
  show ?thesis using common prior by simp
qed

lemma permitted_use_in_teaching_and_a_reason_for_silence_in_dispute_do_not_make_the_optional_title_a_permanent_imperative_or_prohibition:
  fixes dispute instruction :: "'occasion"
    and obliged permitted misused fitting requiredProfession :: "'occasion \<Rightarrow> bool"
  assumes misuse: "misused dispute"
    and readers: "fitting instruction"
    and discretion: "\<forall>t. misused t \<longrightarrow> \<not> obliged t"
    and liberty: "\<forall>t. fitting t \<longrightarrow> permitted t"
    and binding: "\<forall>t. requiredProfession t"
  shows "\<not> (\<forall>t. obliged t) \<and> \<not> (\<forall>t. \<not> permitted t) \<and> (\<exists>t. requiredProfession t \<and> \<not> obliged t)"
proof -
  note prior = prudent_silence_about_an_optional_title_is_compatible_with_its_licit_use[where dispute=dispute and instruction=instruction and obliged=obliged and permitted=permitted and misused=misused and fitting=fitting, OF misuse readers discretion liberty]
  have place: "\<exists>t. requiredProfession t \<and> \<not> obliged t" using prior binding by blast
  show ?thesis using prior place by blast
qed

lemma the_personal_origin_in_begotten_wisdom_does_not_pass_to_the_essential_ground_of_wisdom_common_to_both_persons:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and wise :: "'nature \<Rightarrow> bool"
    and originates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and generatesNature :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes generation: "originates father son"
    and one: "nature father = nature son"
    and wisdom: "wise (nature son)"
    and noSelf: "\<forall>n. \<not> generatesNature n n"
  shows "(\<exists>p. originates father p \<and> wise (nature p)) \<and> (wise (nature father) \<and> wise (nature son)) \<and> \<not> generatesNature (nature father) (nature son)"
proof -
  note prior = an_essential_wisdom_begotten_by_the_same_essential_wisdom_would_require_self_generation[where father=father and son=son and nature=nature and personalOrigin=originates and producesNature=generatesNature, OF generation one noSelf]
  have actual: "\<exists>p. originates father p \<and> wise (nature p)" using generation wisdom by blast
  show ?thesis using prior wisdom one actual by simp
qed

lemma the_principle_of_the_whole_deity_is_read_through_the_persons_from_the_father_without_making_him_prior_to_himself:
  fixes father son spirit essence :: "'being"
    and whollyDivine principle :: "'being \<Rightarrow> bool"
    and fromSource before :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes generation: "fromSource son father"
    and procession: "fromSource spirit father"
    and whole: "whollyDivine son \<and> whollyDivine spirit"
    and underived: "\<forall>p. \<not> fromSource father p"
    and commonNature: "\<not> fromSource essence father"
    and title: "principle father"
    and strict: "\<forall>p. \<not> before p p"
  shows "(fromSource son father \<and> whollyDivine son) \<and> (fromSource spirit father \<and> whollyDivine spirit) \<and> (\<not> fromSource father father \<and> \<not> fromSource essence father) \<and> \<not> (\<forall>q. principle q \<longrightarrow> before father q)"
using assms by blast

lemma the_beginning_of_created_terms_changes_the_spirits_relative_title_while_the_sons_personal_origin_remains:
  fixes early later :: "'time"
    and father son spirit creature :: "'being"
    and existsAt :: "'time \<Rightarrow> 'being \<Rightarrow> bool"
    and created :: "'being \<Rightarrow> bool"
    and active :: "'time \<Rightarrow> 'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes noCreature: "\<forall>x. created x \<longrightarrow> \<not> existsAt early x"
    and scope: "\<forall>t x. active t spirit x \<longrightarrow> created x \<and> existsAt t x"
    and work: "active later spirit creature"
    and eternalBirth: "\<forall>t. active t father son"
  shows "(\<not> (\<exists>x. active early spirit x) \<and> (\<exists>x. active later spirit x)) \<and> (active early father son \<and> active later father son) \<and> \<not> (\<forall>p q. active later p q \<longrightarrow> active early p q)"
using assms by blast

lemma pauls_universal_about_natures_covers_the_willing_subject_without_assigning_its_fault_to_the_creator:
  fixes will fault :: "'item"
    and createdNature fromCreator voluntaryDisorder :: "'item \<Rightarrow> bool"
    and damages :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
  assumes nature: "createdNature will"
    and creation: "\<forall>x. createdNature x \<longrightarrow> fromCreator x"
    and corruption: "damages fault will"
    and attribution: "\<forall>x y. damages x y \<longrightarrow> voluntaryDisorder x"
    and distinction: "\<forall>x. voluntaryDisorder x \<longrightarrow> \<not> fromCreator x"
  shows "(fromCreator will \<and> voluntaryDisorder fault) \<and> (\<not> fromCreator fault \<and> \<not> createdNature fault) \<and> \<not> (\<forall>x. fromCreator x)"
using assms by blast

lemma the_sons_designation_as_beginning_and_the_spirits_abiding_operation_apply_to_a_created_term_without_reversing_personal_origin:
  fixes father son spirit creature :: "'being"
    and divine abides :: "'being \<Rightarrow> bool"
    and works originates :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes personal: "divine father"
    and agents: "abides son \<and> abides spirit"
    and work: "works son creature \<and> works spirit creature"
    and principle: "\<forall>p x. abides p \<longrightarrow> works p x \<longrightarrow> originates p x"
    and underived: "\<forall>p. \<not> originates p father"
    and scope: "\<forall>p. divine p \<longrightarrow> \<not> originates spirit p"
  shows "(originates son creature \<and> \<not> originates son father) \<and> ((\<exists>p. originates spirit p) \<and> \<not> (\<exists>p. divine p \<and> originates spirit p)) \<and> (\<exists>p. divine p \<and> \<not> originates spirit p)"
proof -
  have first: "originates son creature" and second: "originates spirit creature" using agents work principle by blast+
  note prior = principle_of_a_creature_need_not_be_principle_of_a_divine_person[where spirit=spirit and creature=creature and divine=divine and originates=originates, OF second scope]
  show ?thesis using first prior personal scope underived by blast
qed

lemma the_three_personal_creators_working_together_do_not_supply_three_distinct_creative_operations:
  fixes father son spirit :: "'person"
    and creature :: "'effect"
    and created :: "'effect \<Rightarrow> bool"
    and personalWork :: "'person \<Rightarrow> 'effect \<Rightarrow> 'work"
    and commonWork :: "'effect \<Rightarrow> 'work"
  assumes distinct: "father \<noteq> son"
    and effect: "created creature"
    and joint: "\<forall>x. created x \<longrightarrow> personalWork father x = commonWork x \<and> personalWork son x = commonWork x \<and> personalWork spirit x = commonWork x"
  shows "(\<exists>p q. p \<noteq> q \<and> personalWork p creature = personalWork q creature) \<and> \<not> (\<exists>x. created x \<and> (personalWork father x \<noteq> personalWork son x \<or> personalWork son x \<noteq> personalWork spirit x))"
proof -
  have pair: "personalWork father creature = personalWork son creature" using joint[rule_format, of creature] effect by auto
  have witness: "\<exists>p q. p \<noteq> q \<and> personalWork p creature = personalWork q creature" using distinct pair by blast
  have same: "\<forall>x. created x \<longrightarrow> personalWork father x = personalWork son x \<and> personalWork son x = personalWork spirit x" using joint by metis
  show ?thesis using witness same by blast
qed

lemma hilarys_eternal_birth_and_the_masters_personal_gloss_on_beginning_exclude_a_first_instant_of_the_sons_life:
  fixes father son :: "'person"
    and everlasting born unbegotten :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and lives :: "'person \<Rightarrow> 'time \<Rightarrow> bool"
    and before :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
  assumes origin: "fromPerson son father"
    and coeternal: "everlasting son"
    and birth: "born son"
    and underived: "unbegotten father"
    and opposition: "\<forall>p. unbegotten p \<longrightarrow> \<not> born p"
    and life: "\<forall>p t. everlasting p \<longrightarrow> lives p t"
    and earlier: "\<forall>t. \<exists>s. before s t"
  shows "(fromPerson son father \<and> father \<noteq> son) \<and> \<not> (\<exists>t. lives son t \<and> (\<forall>s. before s t \<longrightarrow> \<not> lives son s))"
proof -
  note prior = a_principle_from_a_principle_can_be_coeternal_with_the_unbegotten_source[where father=father and son=son and everlasting=everlasting and born=born and unbegotten=unbegotten and fromPerson=fromPerson, OF origin coeternal birth underived opposition]
  have always: "\<forall>s. lives son s" using life coeternal by blast
  show ?thesis using prior always earlier by blast
qed

lemma one_common_unnamed_notion_of_origin_is_distinct_from_the_two_private_notions_and_from_the_temporal_description_of_an_actual_giver:
  fixes father son :: "'person"
    and common paternity filiation :: "'notion"
    and bears :: "'person \<Rightarrow> 'notion \<Rightarrow> bool"
    and early later :: "'time"
    and child :: "'recipient"
    and proceeds gift donor :: "'time \<Rightarrow> bool"
    and given existsAt :: "'time \<Rightarrow> 'recipient \<Rightarrow> bool"
  assumes shared: "bears father common \<and> bears son common"
    and privateRoles: "\<not> bears son paternity \<and> \<not> bears father filiation"
    and origin: "\<forall>t. proceeds t"
    and nameByOrigin: "\<forall>t. proceeds t \<longrightarrow> gift t"
    and empty: "\<forall>p. \<not> existsAt early p"
    and receives: "\<forall>t p. given t p \<longrightarrow> existsAt t p"
    and grant: "given later child"
    and actual: "\<forall>t. donor t \<longleftrightarrow> (\<exists>p. given t p)"
  shows "(common \<noteq> paternity \<and> common \<noteq> filiation) \<and> (proceeds early \<and> \<not> donor early) \<and> (gift later \<and> donor later)"
proof -
  note notions = common_spiration_excludes_two_private_notions[where father=father and son=son and spiration=common and paternity=paternity and filiation=filiation and bears=bears]
  note times = the_eternal_gift_and_an_actually_giving_donor_are_related_to_different_terms_before_and_after_a_creatures_reception[where early=early and later=later and child=child and proceeds=proceeds and gift=gift and donor=donor and given=given and existsAt=existsAt, OF origin nameByOrigin empty receives grant actual]
  have apart: "common \<noteq> paternity \<and> common \<noteq> filiation" using notions shared privateRoles by blast
  have absent: "\<not> donor early" using actual[rule_format, of early] receives empty by blast
  show ?thesis using apart absent origin times by blast
qed

lemma the_necessary_correlate_of_lordship_excludes_everlasting_dominion_over_the_same_created_servant:
  fixes early late :: "'time"
    and god creature :: "'being"
    and lordOf serves :: "'time \<Rightarrow> 'being \<Rightarrow> 'being \<Rightarrow> bool"
    and existsAt :: "'time \<Rightarrow> 'being \<Rightarrow> bool"
  assumes correlates: "\<forall>t p q. lordOf t p q \<longleftrightarrow> serves t q p"
    and support: "\<forall>t p q. serves t p q \<longrightarrow> existsAt t p"
    and absent: "\<not> existsAt early creature"
    and subject: "serves late creature god"
  shows "(lordOf late god creature \<and> serves late creature god) \<and> \<not> (\<forall>t. lordOf t god creature) \<and> \<not> (\<forall>t. serves t creature god)"
using assms by blast

lemma dominion_over_time_from_its_first_instant_and_later_dominion_over_a_person_have_different_terms:
  fixes first later :: "'time"
    and clock human :: "'being"
    and before :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
    and existsAt lordOf :: "'being \<Rightarrow> 'time \<Rightarrow> bool"
  assumes beginning: "\<forall>t. \<not> before t first"
    and timeItself: "existsAt clock first"
    and absent: "\<not> existsAt human first"
    and created: "existsAt human later"
    and subject: "\<forall>x t. lordOf x t \<longrightarrow> existsAt x t"
    and rule: "\<forall>x t. existsAt x t \<longrightarrow> lordOf x t"
  shows "(lordOf clock first \<and> \<not> (\<exists>t. before t first \<and> \<not> lordOf clock t)) \<and> (\<not> lordOf human first \<and> lordOf human later) \<and> clock \<noteq> human"
proof -
  note prior = a_later_created_subject_suffices_for_a_temporally_new_lordship_even_if_time_itself_did_not_begin_in_time[where earlier=first and later=later and human=human and existsAt=existsAt and lordOf=lordOf, OF absent created subject rule]
  have other: "clock \<noteq> human" using absent timeItself by auto
  show ?thesis using beginning timeItself rule prior other by blast
qed

lemma augustines_distinction_between_dominion_over_timber_and_over_a_finished_chest_survives_the_supposition_that_the_matter_already_existed:
  fixes early late :: "'time"
    and timber chest :: "'thing"
    and existsAt belongs :: "'thing \<Rightarrow> 'time \<Rightarrow> bool"
    and matterOf :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
  assumes material: "matterOf timber chest"
    and owned: "belongs timber early \<and> belongs timber late"
    and absent: "\<not> existsAt chest early"
    and finished: "existsAt chest late"
    and subject: "\<forall>x t. belongs x t \<longrightarrow> existsAt x t"
    and rule: "\<forall>x t. existsAt x t \<longrightarrow> belongs x t"
  shows "(belongs timber early \<and> \<not> belongs chest early) \<and> (belongs timber late \<and> belongs chest late) \<and> \<not> (\<forall>x y t. matterOf x y \<longrightarrow> belongs x t \<longrightarrow> belongs y t)"
proof -
  note prior = a_later_created_subject_suffices_for_a_temporally_new_lordship_even_if_time_itself_did_not_begin_in_time[where earlier=early and later=late and human=chest and existsAt=existsAt and lordOf=belongs, OF absent finished subject rule]
  show ?thesis using prior owned material by blast
qed

lemma the_refuge_to_whom_one_turns_can_exist_before_the_mountains_and_before_becoming_this_persons_refuge:
  fixes early late :: "'time"
    and existsAt turns refuge :: "'time \<Rightarrow> bool"
    and intrinsicAlteration :: "bool"
  assumes already: "existsAt early"
    and before: "\<not> turns early"
    and after: "turns late"
    and relativeTitle: "\<forall>t. refuge t \<longleftrightarrow> turns t"
    and unchanged: "\<not> intrinsicAlteration"
  shows "(existsAt early \<and> \<not> refuge early \<and> refuge late) \<and> \<not> ((\<not> refuge early \<and> refuge late) \<longrightarrow> intrinsicAlteration) \<and> \<not> (\<forall>t. existsAt t \<longrightarrow> refuge t)"
proof -
  have former: "\<not> refuge early" using before relativeTitle by blast
  have current: "refuge late" using after relativeTitle by blast
  note witness = a_new_title_of_refuge_can_arise_from_the_dependents_change[where before=early and after=late and refugeOfThisPerson=refuge and intrinsicAlteration=intrinsicAlteration, OF former current unchanged]
  show ?thesis using witness already former current by blast
qed

lemma adoptive_fatherhood_and_the_improvement_of_the_regenerated_person_can_begin_together_with_divine_nature_remaining_the_same:
  fixes early late :: "'time"
    and child fatherOf :: "'time \<Rightarrow> bool"
    and humanState :: "'time \<Rightarrow> 'creaturestate"
    and divineState :: "'time \<Rightarrow> 'divinestate"
  assumes former: "\<not> child early"
    and regenerated: "child late"
    and correlates: "\<forall>t. fatherOf t \<longleftrightarrow> child t"
    and improved: "\<forall>t u. \<not> child t \<longrightarrow> child u \<longrightarrow> humanState t \<noteq> humanState u"
    and immutable: "\<forall>t u. divineState t = divineState u"
  shows "(\<not> fatherOf early \<and> fatherOf late) \<and> (humanState early \<noteq> humanState late \<and> divineState early = divineState late) \<and> \<not> (\<forall>t u. \<not> fatherOf t \<longrightarrow> fatherOf u \<longrightarrow> divineState t \<noteq> divineState u)"
proof -
  note pred = self_gift_changes_the_relation_to_a_recipient[where earlier=early and later=late and donorState=divineState and receives=child and givenToRecipient=fatherOf, OF former regenerated correlates immutable]
  show ?thesis using pred improved former regenerated by blast
qed

lemma the_two_complements_of_a_giving_allow_the_spirit_to_give_himself_to_another_without_acquiring_an_intrinsic_relation_to_himself:
  fixes spirit recipient :: "'person"
    and gives :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and intrinsic fromGiver toRecipient :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes event: "gives spirit spirit recipient"
    and other: "spirit \<noteq> recipient"
    and source: "\<forall>g x r. gives g x r \<longrightarrow> fromGiver x g"
    and target: "\<forall>g x r. gives g x r \<longrightarrow> toRecipient x r"
    and withoutSelf: "\<not> intrinsic spirit spirit"
  shows "(fromGiver spirit spirit \<and> toRecipient spirit recipient \<and> spirit \<noteq> recipient) \<and> \<not> (\<forall>g x. fromGiver x g \<longrightarrow> intrinsic x g)"
proof -
  have given: "fromGiver spirit spirit" using source event by blast
  have received: "toRecipient spirit recipient" using target event by blast
  note prior = the_deferred_self_relation_rule_fails_for_an_intrinsic_relation_even_when_the_gift_title_is_relative[where spirit=spirit and recipient=recipient and gives="\<lambda>g x. fromGiver x g" and intrinsic=intrinsic and giftTitle=toRecipient, OF given withoutSelf received]
  show ?thesis using prior given other by simp
qed

end
