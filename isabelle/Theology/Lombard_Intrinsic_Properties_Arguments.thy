theory Lombard_Intrinsic_Properties_Arguments
  imports Lombard_Appropriation_Arguments
begin

lemma intrinsic_property_is_real_without_identifying_father_and_son:
  fixes father son :: "'person"
    and propertyReality bearerReality :: "'reality"
    and intrinsic :: "bool"
    and hasRelative :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes presence: "intrinsic"
    and simplicity: "intrinsic \<longrightarrow> propertyReality = bearerReality"
    and kinship: "hasRelative father son"
    and distinct: "father \<noteq> son"
  shows "propertyReality = bearerReality \<and> \<not> (\<forall>p q. hasRelative p q \<longrightarrow> p = q)"
proof (rule conjI)
  show "propertyReality = bearerReality" by (rule mp[OF simplicity presence])
  show "\<not> (\<forall>p q. hasRelative p q \<longrightarrow> p = q)"
    by (rule personal_having_is_an_exception_to_identity_of_haver_and_had[where father=father and son=son and hasRelative=hasRelative, OF kinship distinct])
qed

lemma personal_determination_does_not_factor_through_the_common_nature:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and mark :: "'person \<Rightarrow> 'mark"
  assumes common: "nature father = nature son"
    and opposed: "mark father \<noteq> mark son"
  shows "father \<noteq> son \<and> \<not> (\<exists>interpret::'nature \<Rightarrow> 'mark. \<forall>p. mark p = interpret (nature p))"
proof (rule conjI)
  show "father \<noteq> son" by (rule different_personal_properties_require_distinct_bearers[where father=father and son=son and characteristic=mark, OF opposed])
  show "\<not> (\<exists>interpret::'nature \<Rightarrow> 'mark. \<forall>p. mark p = interpret (nature p))"
    by (rule distinguishing_properties_cannot_be_read_off_essence[where father=father and son=son and essence=nature and mark=mark, OF common opposed])
qed

lemma belonging_to_god_has_both_intrinsic_and_created_instances:
  fixes creature immanent :: "'thing"
    and god :: "'reality"
    and reality :: "'thing \<Rightarrow> 'reality"
    and belongs intrinsic :: "'thing \<Rightarrow> bool"
  assumes created: "belongs creature"
    and other: "reality creature \<noteq> god"
    and inner: "intrinsic immanent"
    and owned: "\<forall>x. intrinsic x \<longrightarrow> belongs x"
    and simple: "\<forall>x. intrinsic x \<longrightarrow> reality x = god"
  shows "(\<not> (\<forall>x. belongs x \<longrightarrow> reality x = god)) \<and> \<not> (\<forall>x. belongs x \<longrightarrow> reality x \<noteq> god)"
  using assms by metis

lemma distinct_appropriations_of_power_and_wisdom_signify_one_perfection:
  fixes power wisdom :: "'name"
    and father son :: "'person"
    and god :: "'reality"
    and denotes :: "'name \<Rightarrow> 'reality"
    and toPerson :: "'name \<Rightarrow> 'person"
    and essential :: "'name \<Rightarrow> bool"
  assumes distinctNames: "power \<noteq> wisdom"
    and mighty: "essential power"
    and wise: "essential wisdom"
    and simplicity: "\<forall>n. essential n \<longrightarrow> denotes n = god"
    and paternal: "toPerson power = father"
    and filial: "toPerson wisdom = son"
    and persons: "father \<noteq> son"
  shows "denotes power = denotes wisdom \<and> toPerson power \<noteq> toPerson wisdom"
proof (rule conjI)
  show "denotes power = denotes wisdom"
    by (rule conjunct2[OF essential_names_agree_despite_plurality[where wisdom=power and life=wisdom and denotes=denotes and god=god and essential=essential, OF distinctNames mighty wise simplicity]])
  show "toPerson power \<noteq> toPerson wisdom" using paternal filial persons by simp
qed

lemma personal_determination_and_essential_inherence_need_not_have_the_same_scope:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and paternal :: "'person \<Rightarrow> bool"
  assumes common: "nature father = nature son"
    and properFather: "paternal father"
    and excluded: "\<not> paternal son"
  shows "\<not> (\<forall>x y. nature x = nature y \<longrightarrow> paternal x \<longrightarrow> paternal y)"
  using assms by metis

lemma the_objection_from_both_properties_requires_one_subject_for_both_relations:
  fixes essence :: "'subject"
    and paternal filial :: "'subject \<Rightarrow> bool"
    and begets :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes collapse: "\<forall>x y. paternal x \<longrightarrow> filial y \<longrightarrow> begets x y"
    and irreflexive: "\<forall>x. \<not> begets x x"
  shows "(paternal essence \<and> filial essence \<longrightarrow> begets essence essence) \<and> \<not> (paternal essence \<and> filial essence)"
  using assms by metis

lemma what_the_father_and_son_are_has_one_answer_without_collapsing_their_personal_relations:
  fixes father son :: "'person"
    and deity :: "'nature"
    and nature :: "'person \<Rightarrow> 'nature"
    and divine :: "'nature \<Rightarrow> bool"
    and paternal :: "'person \<Rightarrow> bool"
  assumes one: "\<forall>p. nature p = deity"
    and essential: "divine deity"
    and generation: "paternal father"
    and filial: "\<not> paternal son"
  shows "(\<forall>p. divine (nature p)) \<and> father \<noteq> son \<and> nature father = nature son"
  using essential_predication_reaches_each_person_through_one_and_the_same_nature[where nature=nature and deity=deity and attributed=divine, OF one essential] generation filial one by metis

lemma the_genitive_of_subject_creatures_does_not_supply_a_rule_for_the_three_persons:
  fixes abraham son :: "'referent"
    and subjectOfLordship sharesDivineNature :: "'referent \<Rightarrow> bool"
  assumes patriarch: "subjectOfLordship abraham"
    and creature: "\<not> sharesDivineNature abraham"
    and filial: "sharesDivineNature son"
    and uncreated: "\<not> subjectOfLordship son"
  shows "\<not> (\<forall>x. subjectOfLordship x \<longrightarrow> sharesDivineNature x) \<and> \<not> (\<forall>x. sharesDivineNature x \<longrightarrow> subjectOfLordship x)"
  using assms by metis

lemma a_new_word_can_express_a_previously_attested_meaning:
  fixes laterWord verse :: "'expression"
    and meaning :: "'expression \<Rightarrow> 'sense"
    and recent :: "'expression \<Rightarrow> bool"
  assumes newWord: "recent laterWord"
    and older: "\<not> recent verse"
    and exposition: "meaning laterWord = meaning verse"
  shows "laterWord \<noteq> verse \<and> (\<exists>t v. recent t \<and> \<not> recent v \<and> meaning t = meaning v)"
  using assms by metis

lemma intrinsic_perfections_share_one_reality_while_personal_having_remains_an_exception:
  fixes father son :: "'person"
    and hasRelative :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and essence :: "'reality"
    and inDeity :: "'perfection \<Rightarrow> bool"
    and reality :: "'perfection \<Rightarrow> 'reality"
  assumes relation: "hasRelative father son"
    and distinction: "father \<noteq> son"
    and simplicity: "\<forall>x. inDeity x \<longrightarrow> reality x = essence"
  shows "(\<forall>x y. inDeity x \<longrightarrow> inDeity y \<longrightarrow> reality x = reality y) \<and> \<not> (\<forall>p q. hasRelative p q \<longrightarrow> p = q)"
proof (intro conjI)
  show "\<forall>x y. inDeity x \<longrightarrow> inDeity y \<longrightarrow> reality x = reality y" using simplicity by metis
  show "\<not> (\<forall>p q. hasRelative p q \<longrightarrow> p = q)" by (rule personal_having_is_an_exception_to_identity_of_haver_and_had[where father=father and son=son and hasRelative=hasRelative, OF relation distinction])
qed

lemma progress_in_understanding_the_confessed_generation_does_not_require_comprehension_of_its_mode:
  fixes reader :: "'inquirer"
    and knowsBirth comprehendsMode advances :: "'inquirer \<Rightarrow> bool"
  assumes faith: "knowsBirth reader"
    and limit: "\<not> comprehendsMode reader"
    and growth: "advances reader"
  shows "(advances reader \<and> knowsBirth reader) \<and> \<not> (\<forall>p. knowsBirth p \<longrightarrow> comprehendsMode p) \<and> \<not> (\<forall>p. advances p \<longrightarrow> comprehendsMode p)"
proof -
 have revealed: "\<not> (\<forall>p. knowsBirth p \<longrightarrow> comprehendsMode p)"
  by (rule knowing_that_the_son_is_begotten_need_not_comprehend_how[where believer=reader and knowsBirth=knowsBirth and comprehendsMode=comprehendsMode, OF faith limit])
 show ?thesis using revealed growth faith limit by blast
qed

lemma hilarys_three_applications_of_spirit_language_exclude_one_context_independent_personal_referent:
  fixes isaiah matthew joel :: "'passage"
    and father son spirit :: "'person"
    and hilary :: "'passage \<Rightarrow> 'person"
    and inSpiritDossier :: "'passage \<Rightarrow> bool"
  assumes uses: "hilary isaiah = father \<and> hilary matthew = son \<and> hilary joel = spirit"
    and persons: "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit"
    and collection: "inSpiritDossier isaiah"
  shows "(isaiah \<noteq> matthew \<and> matthew \<noteq> joel \<and> isaiah \<noteq> joel) \<and> \<not> (\<exists>p. hilary isaiah = p \<and> hilary matthew = p \<and> hilary joel = p) \<and> \<not> (\<forall>t. inSpiritDossier t \<longrightarrow> hilary t = spirit)"
  using assms by metis

lemma hilarys_single_indwelling_spirit_manifests_one_nature_of_the_raiser_and_the_raised:
  fixes father son :: "'person"
    and spirit :: "'spirit"
    and spiritOf :: "'person \<Rightarrow> 'spirit"
    and nature :: "'person \<Rightarrow> 'nature"
    and manifests :: "'spirit \<Rightarrow> 'nature"
  assumes ofRaiser: "spiritOf father = spirit"
    and ofRaised: "spiritOf son = spirit"
    and intrinsicFather: "manifests (spiritOf father) = nature father"
    and intrinsicSon: "manifests (spiritOf son) = nature son"
  shows "spiritOf father = spiritOf son \<and> nature father = nature son \<and> (\<exists>s. manifests s = nature father \<and> manifests s = nature son)"
proof -
 have same: "spiritOf father = spiritOf son" using ofRaiser ofRaised by simp
 have unity: "nature father = nature son" using same intrinsicFather intrinsicSon by simp
 show ?thesis using same unity intrinsicFather intrinsicSon by metis
qed

lemma one_indwelling_by_the_spirit_is_compatible_with_two_personal_subjects_in_john:
  fixes father son :: "'person"
    and spirit :: "'spirit"
    and spiritOf :: "'person \<Rightarrow> 'spirit"
    and nature :: "'person \<Rightarrow> 'nature"
    and manifests :: "'spirit \<Rightarrow> 'nature"
    and dwells :: "'spirit \<Rightarrow> 'believer \<Rightarrow> bool"
  assumes ofRaiser: "spiritOf father = spirit"
    and ofRaised: "spiritOf son = spirit"
    and intrinsicFather: "manifests (spiritOf father) = nature father"
    and intrinsicSon: "manifests (spiritOf son) = nature son"
    and plural: "\<not> (\<exists>only. father = only \<and> son = only)"
  shows "nature father = nature son \<and> father \<noteq> son \<and> (\<forall>believer. dwells (spiritOf father) believer \<longleftrightarrow> dwells (spiritOf son) believer) \<and> \<not> (\<forall>x y. nature x = nature y \<longrightarrow> x = y)"
proof -
 have shared: "spiritOf father = spiritOf son \<and> nature father = nature son \<and> (\<exists>s. manifests s = nature father \<and> manifests s = nature son)"
   by (rule hilarys_single_indwelling_spirit_manifests_one_nature_of_the_raiser_and_the_raised[where father=father and son=son and spirit=spirit and spiritOf=spiritOf and nature=nature and manifests=manifests, OF ofRaiser ofRaised intrinsicFather intrinsicSon])
 show ?thesis using shared plural by metis
qed

lemma hilarys_contrast_of_bodily_and_divine_presence_excludes_bodily_circumscription_at_a_place:
  fixes here there :: "'place"
    and body god :: "'being"
    and present :: "'being \<Rightarrow> 'place \<Rightarrow> bool"
    and intrinsicManifestation :: "'place \<Rightarrow> bool"
  assumes apart: "here \<noteq> there"
    and bodyHere: "present body here"
    and confined: "\<forall>x y. present body x \<longrightarrow> x \<noteq> y \<longrightarrow> \<not> present body y"
    and throughHisOwn: "\<forall>x. intrinsicManifestation x \<longrightarrow> present god x"
    and everywhere: "\<forall>x. intrinsicManifestation x"
  shows "(present body here \<and> \<not> present body there) \<and> (present god here \<and> present god there) \<and> body \<noteq> god \<and> \<not> (\<forall>x y. present god x \<longrightarrow> x \<noteq> y \<longrightarrow> \<not> present god y)"
  using assms by metis

lemma an_image_can_express_the_sons_relation_without_importing_the_material_conditions_of_a_mirror:
  fixes son father :: "'person"
    and mirror divineImage :: "'example"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and represents usesMaterial :: "'example \<Rightarrow> bool"
  assumes image: "imageOf son father"
    and other: "\<forall>x. \<not> imageOf x x"
    and perfect: "\<forall>x y. imageOf x y \<longrightarrow> nature x = nature y"
    and mirrorExample: "represents mirror \<and> usesMaterial mirror"
    and divineExample: "represents divineImage \<and> \<not> usesMaterial divineImage"
  shows "(son \<noteq> father \<and> nature son = nature father) \<and> mirror \<noteq> divineImage \<and> \<not> (\<forall>e. represents e \<longrightarrow> usesMaterial e)"
proof -
 have positive: "son \<noteq> father \<and> nature son = nature father"
   by (rule being_someones_image_presupposes_a_distinction_from_the_original_it_manifests[where son=son and father=father and imageOf=imageOf and nature=nature, OF image other perfect])
 show ?thesis using positive mirrorExample divineExample by metis
qed

lemma the_image_names_the_sons_relation_while_essential_wisdom_belongs_equally_to_the_original:
  fixes father son :: "'person"
    and mirror divineImage :: "'example"
    and nature :: "'person \<Rightarrow> 'nature"
    and proper :: "'person \<Rightarrow> bool"
    and wise :: "'nature \<Rightarrow> bool"
    and imageOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and represents usesMaterial :: "'example \<Rightarrow> bool"
  assumes likeness: "imageOf son father"
    and other: "\<forall>p. \<not> imageOf p p"
    and perfect: "\<forall>p q. imageOf p q \<longrightarrow> nature p = nature q"
    and glass: "represents mirror \<and> usesMaterial mirror"
    and divineReading: "represents divineImage \<and> \<not> usesMaterial divineImage"
    and sonship: "proper son"
    and unique: "\<forall>p. proper p \<longrightarrow> p = son"
    and wisdom: "wise (nature son)"
  shows "(imageOf son father \<and> nature son = nature father) \<and> (wise (nature son) \<and> wise (nature father)) \<and> (proper son \<and> \<not> proper father) \<and> \<not> (\<forall>e. represents e \<longrightarrow> usesMaterial e)"
proof -
 have reading: "(son \<noteq> father \<and> nature son = nature father) \<and> mirror \<noteq> divineImage \<and> \<not> (\<forall>e. represents e \<longrightarrow> usesMaterial e)"
   by (rule an_image_can_express_the_sons_relation_without_importing_the_material_conditions_of_a_mirror[where son=son and father=father and mirror=mirror and divineImage=divineImage and imageOf=imageOf and nature=nature and represents=represents and usesMaterial=usesMaterial, OF likeness other perfect glass divineReading])
 from reading have same: "nature son = nature father" and distinct: "father \<noteq> son" by auto
 have names: "(proper son \<and> \<not> proper father) \<and> (wise (nature son) \<and> wise (nature father)) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> proper p \<longrightarrow> proper q)"
   by (rule the_sons_proper_name_and_the_common_wisdom_have_different_conditions_for_transfer[where father=father and son=son and nature=nature and proper=proper and wise=wise, OF same sonship unique distinct wisdom])
 show ?thesis using names reading likeness by blast
qed

lemma the_certainty_of_a_received_confession_and_a_dispute_over_its_meaning_can_call_for_explanation_without_an_added_article:
  fixes baptism exposition addition :: "'statement"
    and passedOn expounds authorized addsArticle :: "'statement \<Rightarrow> bool"
  assumes confession: "passedOn baptism"
    and teaching: "expounds exposition"
    and clarification: "\<forall>s. expounds s \<longrightarrow> authorized s \<and> \<not> addsArticle s"
    and newArticle: "addsArticle addition"
    and limit: "\<forall>s. addsArticle s \<longrightarrow> \<not> authorized s"
  shows "(passedOn baptism \<and> authorized exposition \<and> \<not> addsArticle exposition) \<and> \<not> authorized addition \<and> exposition \<noteq> addition \<and> \<not> (\<forall>s. expounds s \<longrightarrow> addsArticle s)"
  using assms by metis

lemma a_limit_on_comprehending_the_mode_of_generation_is_compatible_with_refuting_an_inadequate_reading:
  fixes reader :: "'inquirer"
    and knowsBirth comprehendsMode advances rejectsMistake :: "'inquirer \<Rightarrow> bool"
  assumes faith: "knowsBirth reader"
    and limit: "\<not> comprehendsMode reader"
    and growth: "advances reader"
    and correction: "rejectsMistake reader"
  shows "(advances reader \<and> knowsBirth reader \<and> rejectsMistake reader) \<and> \<not> (\<forall>r. rejectsMistake r \<longrightarrow> comprehendsMode r) \<and> \<not> (\<forall>r. knowsBirth r \<longrightarrow> comprehendsMode r)"
proof -
 have bounded: "(advances reader \<and> knowsBirth reader) \<and> \<not> (\<forall>r. knowsBirth r \<longrightarrow> comprehendsMode r)"
   using progress_in_understanding_the_confessed_generation_does_not_require_comprehension_of_its_mode[where reader=reader and knowsBirth=knowsBirth and comprehendsMode=comprehendsMode and advances=advances, OF faith limit growth] by blast
 show ?thesis using bounded limit correction by blast
qed

lemma the_same_divine_referent_does_not_license_exchanging_god_and_essence_inside_the_two_genitives:
  fixes god essence :: "'expression"
    and ref :: "'expression \<Rightarrow> 'reality"
    and abraham son :: "'bearer"
    and subjectOfLordship sharesDivineNature :: "'bearer \<Rightarrow> bool"
    and genitive :: "'expression \<Rightarrow> 'bearer \<Rightarrow> bool"
  assumes same: "ref god = ref essence"
    and patriarch: "subjectOfLordship abraham"
    and creature: "\<not> sharesDivineNature abraham"
    and filial: "sharesDivineNature son"
    and uncreated: "\<not> subjectOfLordship son"
    and governed: "\<forall>p. genitive god p \<longleftrightarrow> subjectOfLordship p"
    and essential: "\<forall>p. genitive essence p \<longleftrightarrow> sharesDivineNature p"
  shows "ref god = ref essence \<and> (\<not> (\<forall>p. genitive god p \<longrightarrow> genitive essence p) \<and> \<not> (\<forall>p. genitive essence p \<longrightarrow> genitive god p)) \<and> \<not> (\<forall>x y. ref x = ref y \<longrightarrow> (\<forall>p. genitive x p \<longleftrightarrow> genitive y p))"
proof -
 note scope = the_genitive_of_subject_creatures_does_not_supply_a_rule_for_the_three_persons[where abraham=abraham and son=son and subjectOfLordship=subjectOfLordship and sharesDivineNature=sharesDivineNature, OF patriarch creature filial uncreated]
 have outward: "\<not> (\<forall>p. genitive god p \<longrightarrow> genitive essence p)" using scope governed essential by blast
 have inward: "\<not> (\<forall>p. genitive essence p \<longrightarrow> genitive god p)" using scope governed essential by blast
 show ?thesis using same outward inward by blast
qed

lemma judiths_address_to_the_lord_of_all_creation_supports_the_masters_creaturely_genitive_under_a_different_title:
  fixes judith master :: "'witness"
    and lord god :: "'title"
    and head :: "'witness \<Rightarrow> 'title"
    and addressee :: "'title \<Rightarrow> 'object"
    and covers :: "'witness \<Rightarrow> 'domain \<Rightarrow> bool"
    and creature :: "'domain \<Rightarrow> bool"
  assumes judithTitle: "head judith = lord"
    and mastersTitle: "head master = god"
    and terms: "lord \<noteq> god"
    and reference: "addressee lord = addressee god"
    and judithScope: "\<forall>p. covers judith p \<longleftrightarrow> creature p"
    and mastersScope: "\<forall>p. covers master p \<longleftrightarrow> creature p"
  shows "(head judith \<noteq> head master \<and> addressee (head judith) = addressee (head master)) \<and> (\<forall>p. covers judith p \<longleftrightarrow> covers master p) \<and> \<not> (\<forall>x y. (\<forall>p. covers x p \<longleftrightarrow> covers y p) \<longrightarrow> head x = head y)"
proof -
 have heads: "head judith \<noteq> head master" using judithTitle mastersTitle terms by simp
 have address: "addressee (head judith) = addressee (head master)" using judithTitle mastersTitle reference by simp
 have extension: "\<forall>p. covers judith p \<longleftrightarrow> covers master p" using judithScope mastersScope by blast
 show ?thesis using heads address extension by blast
qed

lemma simplicity_identifies_the_reality_of_an_intrinsic_property_without_distributing_its_personal_determination:
  fixes father son :: "'person"
    and paternity :: "'property"
    and nature :: "'person \<Rightarrow> 'reality"
    and signifies :: "'property \<Rightarrow> 'reality"
    and inheres :: "'property \<Rightarrow> 'person \<Rightarrow> bool"
    and within :: "'reality \<Rightarrow> 'person \<Rightarrow> bool"
  assumes present: "inheres paternity father"
    and itself: "\<forall>p. within (nature p) p"
    and inside: "\<forall>r p. inheres r p \<longrightarrow> within (signifies r) p"
    and simple: "\<forall>p x y. within x p \<longrightarrow> within y p \<longrightarrow> x = y"
    and proper: "\<forall>p. inheres paternity p \<longrightarrow> p = father"
    and other: "son \<noteq> father"
    and one: "nature father = nature son"
  shows "(signifies paternity = nature son \<and> \<not> inheres paternity son) \<and> \<not> (\<forall>r p. signifies r = nature p \<longrightarrow> inheres r p)"
proof -
  have same: "\<forall>r p. inheres r p \<longrightarrow> signifies r = nature p" using inside itself simple by metis
  note prior = intrinsic_relation_determines_its_personal_bearer[where father=father and son=son and paternity=paternity and reality=nature and signifies=signifies and inheres=inheres, OF present same proper other]
  show ?thesis using prior one by metis
qed

lemma hilarys_account_of_the_shared_works_and_the_sending_retains_a_distinction_within_the_same_nature:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and does :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and honoredLike sentBy :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes works: "\<forall>w. does son w \<longleftrightarrow> does father w"
    and honor: "honoredLike son father"
    and witness: "\<forall>p q. (\<forall>w. does p w \<longleftrightarrow> does q w) \<longrightarrow> honoredLike p q \<longrightarrow> nature p = nature q"
    and sending: "sentBy son father"
    and irreflexive: "\<forall>p. \<not> sentBy p p"
  shows "(nature son = nature father \<and> son \<noteq> father) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> (\<forall>r. sentBy p r \<longleftrightarrow> sentBy q r))"
using assms by metis

lemma the_nature_shared_by_birth_and_the_reality_of_the_birth_itself_require_different_premises:
  fixes father son :: "'person"
    and other :: "'reality"
    and nature :: "'person \<Rightarrow> 'reality"
    and intrinsicReading :: "'reality \<Rightarrow> bool"
  assumes birth: "nature son = nature father"
    and different: "other \<noteq> nature son"
    and simplicity: "\<forall>x. intrinsicReading x \<longrightarrow> x = nature son"
    and received: "intrinsicReading (nature son)"
  shows "(\<exists>x y. x = nature father \<and> y \<noteq> nature father) \<and> (intrinsicReading (nature father) \<and> \<not> intrinsicReading other) \<and> (\<forall>x. intrinsicReading x \<longrightarrow> x = nature father)"
using assms by metis

lemma hilarys_three_affirmations_about_the_only_begotten_exclude_an_adoptive_reading_without_equating_every_predicate:
  fixes given adoptedChild :: "'person"
    and onlyBegotten naturalSon sonTitle adopted :: "'person \<Rightarrow> bool"
  assumes gift: "onlyBegotten given"
    and natural: "\<forall>p. onlyBegotten p \<longrightarrow> naturalSon p"
    and calledNatural: "\<forall>p. naturalSon p \<longrightarrow> sonTitle p"
    and distinctKinds: "\<forall>p. naturalSon p \<longrightarrow> \<not> adopted p"
    and byAdoption: "adopted adoptedChild"
    and calledAdopted: "\<forall>p. adopted p \<longrightarrow> sonTitle p"
  shows "(naturalSon given \<and> sonTitle given \<and> \<not> adopted given) \<and> (sonTitle adoptedChild \<and> \<not> naturalSon adoptedChild) \<and> \<not> (\<forall>p. sonTitle p \<longleftrightarrow> naturalSon p)"
using assms by blast

lemma the_hand_that_receives_and_the_hand_that_gives_have_the_same_protective_power_without_reversing_the_gift:
  fixes father son :: "'person"
    and flock :: "'sheep \<Rightarrow> bool"
    and snatched :: "'person \<Rightarrow> 'sheep \<Rightarrow> bool"
    and gives :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes fatherKeeps: "\<forall>x. flock x \<longrightarrow> \<not> snatched father x"
    and samePower: "\<forall>x. flock x \<longrightarrow> (snatched son x \<longleftrightarrow> snatched father x)"
    and gift: "gives father son"
    and origin: "\<not> gives son father"
  shows "(\<forall>x. flock x \<longrightarrow> \<not> snatched son x \<and> \<not> snatched father x) \<and> \<not> (\<forall>p q. (\<forall>x. flock x \<longrightarrow> (snatched p x \<longleftrightarrow> snatched q x)) \<longrightarrow> gives q p \<longrightarrow> gives p q)"
using assms by blast

lemma each_further_step_in_an_inquiry_into_the_infinite_leaves_room_for_a_genuine_advance_without_conferring_comprehension:
  fixes reader :: "'stage"
    and knowsBirth full advances :: "'stage \<Rightarrow> bool"
    and learnsBeyond :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes faith: "knowsBirth reader"
    and advance: "advances reader"
    and further: "\<forall>v. \<exists>w. learnsBeyond w v"
    and exhaustion: "\<forall>v. full v \<longrightarrow> (\<forall>w. \<not> learnsBeyond w v)"
  shows "(knowsBirth reader \<and> advances reader \<and> \<not> full reader) \<and> \<not> (\<exists>v. full v) \<and> \<not> (\<forall>v. advances v \<longrightarrow> full v)"
proof -
  have limit: "\<forall>v. \<not> full v" using further exhaustion by blast
  have here: "\<not> full reader" using limit by blast
  note prior = progress_in_understanding_the_confessed_generation_does_not_require_comprehension_of_its_mode[where reader=reader and knowsBirth=knowsBirth and comprehendsMode=full and advances=advances, OF faith here advance]
  show ?thesis using prior limit by blast
qed

lemma a_relative_name_for_the_father_can_have_the_same_real_ground_as_an_essential_name_with_a_different_range_of_application:
  fixes father son :: "'person"
    and deity fatherhood :: "'name"
    and nature :: "'person \<Rightarrow> 'reality"
    and signifies :: "'name \<Rightarrow> 'reality"
    and applies :: "'name \<Rightarrow> 'person \<Rightarrow> bool"
  assumes common: "nature father = nature son"
    and substance: "\<forall>p. applies deity p \<longleftrightarrow> nature p = nature father"
    and relative: "applies fatherhood father \<and> \<not> applies fatherhood son"
    and essential: "signifies deity = nature father"
    and intrinsic: "signifies fatherhood = nature father"
  shows "(signifies fatherhood = signifies deity \<and> fatherhood \<noteq> deity) \<and> (applies deity son \<and> \<not> applies fatherhood son) \<and> \<not> (\<forall>n m. signifies n = signifies m \<longrightarrow> (\<forall>p. applies n p \<longleftrightarrow> applies m p)) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> applies fatherhood p \<longrightarrow> applies fatherhood q)"
proof -
  have yes: "applies fatherhood father" and no: "\<not> applies fatherhood son" using relative by blast+
  note prior = personal_determination_and_essential_inherence_need_not_have_the_same_scope[where father=father and son=son and nature=nature and paternal="applies fatherhood", OF common yes no]
  have divine: "applies deity son" using common substance by metis
  show ?thesis using prior divine no intrinsic essential by metis
qed

lemma the_property_of_the_word_shares_the_essential_reality_of_the_father_while_determining_the_son_personally:
  fixes father son :: "'person"
    and reality :: "'nature"
    and bearer :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and word :: "'person \<Rightarrow> bool"
    and wise :: "'nature \<Rightarrow> bool"
  assumes common: "nature son = nature father"
    and sonship: "word son"
    and onlySon: "\<forall>p. word p \<longrightarrow> p = son"
    and different: "father \<noteq> son"
    and wisdom: "wise (nature son)"
    and intrinsic: "reality = nature son"
    and personal: "word bearer"
  shows "(reality = nature father \<and> bearer \<noteq> father) \<and> (wise (nature father) \<and> wise (nature son)) \<and> \<not> word father \<and> \<not> (\<forall>p. reality = nature p \<longrightarrow> word p)"
proof -
  note prior = the_sons_proper_name_and_the_common_wisdom_have_different_conditions_for_transfer[where father=father and son=son and nature=nature and proper=word and wise=wise, OF common sonship onlySon different wisdom]
  show ?thesis using prior intrinsic common personal by metis
qed

lemma sharing_the_whole_divine_nature_does_not_distribute_the_personal_union_or_the_two_relations_of_origin:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and incarnate paternal filial :: "'person \<Rightarrow> bool"
  assumes shared: "nature father = nature son"
    and union: "incarnate son \<and> \<not> incarnate father"
    and paternity: "paternal father \<and> \<not> paternal son"
    and filiation: "filial son \<and> \<not> filial father"
  shows "(\<not> (\<forall>p q. nature p = nature q \<longrightarrow> incarnate p \<longrightarrow> incarnate q)) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> paternal p \<longrightarrow> paternal q) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> filial p \<longrightarrow> filial q)"
proof -
  have first: "paternal father" and second: "\<not> paternal son" using paternity by blast+
  note prior = personal_determination_and_essential_inherence_need_not_have_the_same_scope[where father=father and son=son and nature=nature and paternal=paternal, OF shared first second]
  show ?thesis using prior union filiation shared by metis
qed

lemma self_generation_follows_from_identifying_the_persons_but_does_not_follow_from_their_one_nature:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and paternal filial :: "'person \<Rightarrow> bool"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes pat: "paternal father"
    and born: "filial son"
    and linking: "\<forall>p q. paternal p \<longrightarrow> filial q \<longrightarrow> begets p q"
    and irreflexive: "\<forall>p. \<not> begets p p"
    and shared: "nature father = nature son"
  shows "(begets father son \<and> father \<noteq> son \<and> nature father = nature son) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> p = q)"
proof -
  note prior = the_objection_from_both_properties_requires_one_subject_for_both_relations[where essence=father and paternal=paternal and filial=filial and begets=begets, OF linking irreflexive]
  have two: "father \<noteq> son" using prior pat born by metis
  show ?thesis using two shared linking pat born by metis
qed

lemma the_opponents_reading_of_a_thing_of_nature_requires_a_universal_distinction_that_the_creaturely_examples_cannot_supply:
  fixes created spirit :: "'thing"
    and god :: "'reality"
    and reality :: "'thing \<Rightarrow> 'reality"
    and belongs intrinsic :: "'thing \<Rightarrow> bool"
  assumes possession: "belongs created"
    and externalReality: "reality created \<noteq> god"
    and internal: "intrinsic spirit"
    and inward: "\<forall>x. intrinsic x \<longrightarrow> belongs x"
    and simple: "\<forall>x. intrinsic x \<longrightarrow> reality x = god"
  shows "(\<exists>x y. belongs x \<and> belongs y \<and> reality x \<noteq> god \<and> reality y = god) \<and> \<not> (\<forall>x. belongs x \<longrightarrow> reality x \<noteq> god) \<and> \<not> (\<forall>x. belongs x \<longrightarrow> reality x = god)"
proof -
  note prior = belonging_to_god_has_both_intrinsic_and_created_instances[where creature=created and immanent=spirit and god=god and reality=reality and belongs=belongs and intrinsic=intrinsic, OF possession externalReality internal inward simple]
  show ?thesis using prior possession externalReality internal inward simple by blast
qed

lemma the_spirit_identified_by_the_two_genitives_can_manifest_the_very_nature_common_to_the_giver_and_the_raised:
  fixes father son :: "'person"
    and spirit :: "'spirit"
    and believer :: "'believer"
    and ofPerson :: "'person \<Rightarrow> 'spirit"
    and nature :: "'person \<Rightarrow> 'nature"
    and manifests :: "'spirit \<Rightarrow> 'nature"
    and present :: "'nature \<Rightarrow> 'believer \<Rightarrow> bool"
  assumes ofFather: "ofPerson father = spirit"
    and ofSon: "ofPerson son = spirit"
    and first: "manifests (ofPerson father) = nature father"
    and second: "manifests (ofPerson son) = nature son"
    and indwells: "present (manifests spirit) believer"
    and other: "father \<noteq> son"
  shows "(manifests spirit = nature father \<and> manifests spirit = nature son) \<and> (present (nature father) believer \<and> present (nature son) believer) \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> p = q)"
proof -
  note prior = hilarys_single_indwelling_spirit_manifests_one_nature_of_the_raiser_and_the_raised[where father=father and son=son and spirit=spirit and spiritOf=ofPerson and nature=nature and manifests=manifests, OF ofFather ofSon first second]
  have pat: "manifests spirit = nature father" using first ofFather by simp
  have fil: "manifests spirit = nature son" using pat prior by metis
  show ?thesis using pat fil prior indwells other by metis
qed

lemma the_three_perfections_yield_the_supreme_good_under_the_masters_account_of_their_joint_fullness:
  fixes god :: "'subject"
    and power wisdom goodness :: "'perfection"
    and required :: "'perfection \<Rightarrow> bool"
    and full :: "'subject \<Rightarrow> 'perfection \<Rightarrow> bool"
    and supreme :: "'subject \<Rightarrow> bool"
  assumes cases: "\<forall>v. required v \<longrightarrow> v = power \<or> v = wisdom \<or> v = goodness"
    and three: "full god power \<and> full god wisdom \<and> full god goodness"
    and account: "\<forall>p. supreme p \<longleftrightarrow> (\<forall>v. required v \<longrightarrow> full p v)"
  shows "supreme god \<and> (\<forall>p v. required v \<longrightarrow> \<not> full p v \<longrightarrow> \<not> supreme p)"
using assms by metis

lemma the_corrections_for_aging_and_inexperience_leave_the_whole_power_and_wisdom_of_both_persons_intact:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and mighty wise :: "'nature \<Rightarrow> bool"
    and ageDefect youthDefect :: "'person \<Rightarrow> bool"
  assumes one: "nature father = nature son"
    and strength: "mighty (nature father)"
    and knowledge: "wise (nature son)"
    and powerLoss: "\<forall>p. ageDefect p \<longrightarrow> \<not> mighty (nature p)"
    and immature: "\<forall>p. youthDefect p \<longrightarrow> \<not> wise (nature p)"
    and other: "father \<noteq> son"
  shows "(\<not> ageDefect father \<and> \<not> youthDefect son) \<and> (mighty (nature son) \<and> wise (nature father)) \<and> \<not> (\<forall>p. mighty (nature p) \<longrightarrow> p = father) \<and> \<not> (\<forall>p. wise (nature p) \<longrightarrow> p = son)"
proof -
  note prior = appropriation_leaves_common_perfections_entire[where father=father and son=son and nature=nature and power=mighty and wisdom=wise, OF one strength knowledge]
  show ?thesis using prior strength knowledge powerLoss immature other by metis
qed

lemma calling_the_spirit_good_corrects_the_fear_of_cruelty_without_giving_him_more_goodness_than_the_other_persons:
  fixes father son spirit :: "'person"
    and goodness :: "'person \<Rightarrow> 'degree"
    and gentle cruel :: "'person \<Rightarrow> bool"
    and full :: "'degree"
    and better :: "'degree \<Rightarrow> 'degree \<Rightarrow> bool"
  assumes one: "\<forall>p. goodness p = full"
    and kind: "\<forall>p. goodness p = full \<longrightarrow> gentle p"
    and exclusion: "\<forall>p. gentle p \<longrightarrow> \<not> cruel p"
    and strict: "\<forall>v. \<not> better v v"
    and persons: "father \<noteq> spirit"
  shows "(gentle spirit \<and> \<not> cruel spirit) \<and> (goodness son = goodness spirit \<and> \<not> better (goodness spirit) (goodness father)) \<and> \<not> (\<forall>p. p \<noteq> spirit \<longrightarrow> better (goodness spirit) (goodness p))"
using assms by metis

lemma the_new_commandment_and_the_old_sense_of_the_nicene_term_exclude_a_prohibition_of_all_new_expressions:
  fixes nicene verse injunction :: "'expression"
    and meaning :: "'expression \<Rightarrow> 'sense"
    and recent profane allowed :: "'expression \<Rightarrow> bool"
  assumes wording: "recent nicene"
    and older: "\<not> recent verse"
    and content: "meaning nicene = meaning verse"
    and commandNew: "recent injunction"
    and commandGood: "\<not> profane injunction"
    and faithful: "\<not> profane verse"
    and respects: "\<forall>x y. meaning x = meaning y \<longrightarrow> (profane x \<longleftrightarrow> profane y)"
    and rule: "\<forall>x. recent x \<longrightarrow> \<not> profane x \<longrightarrow> allowed x"
  shows "(nicene \<noteq> verse \<and> allowed nicene) \<and> (recent injunction \<and> allowed injunction) \<and> \<not> (\<forall>e. recent e \<longrightarrow> profane e)"
proof -
  note prior = a_new_word_can_express_a_previously_attested_meaning[where laterWord=nicene and verse=verse and meaning=meaning and recent=recent, OF wording older content]
  show ?thesis using prior wording content commandNew commandGood faithful respects rule by blast
qed

lemma a_scriptural_witness_accepted_by_both_parties_supplies_common_ground_when_their_conciliar_appeals_differ:
  fixes first second :: "'party"
    and nicaea rimini verse :: "'witness"
    and confession :: "'claim"
    and accepts :: "'party \<Rightarrow> 'witness \<Rightarrow> bool"
    and supports :: "'witness \<Rightarrow> 'claim \<Rightarrow> bool"
  assumes firstCouncil: "accepts first nicaea \<and> \<not> accepts second nicaea"
    and secondCouncil: "accepts second rimini \<and> \<not> accepts first rimini"
    and both: "accepts first verse \<and> accepts second verse"
    and testimony: "supports verse confession"
  shows "(\<exists>w. accepts first w \<and> accepts second w \<and> supports w confession) \<and> (\<not> (accepts first nicaea \<and> accepts second nicaea) \<and> \<not> (accepts first rimini \<and> accepts second rimini)) \<and> \<not> (\<forall>w. accepts first w \<longrightarrow> accepts second w)"
using assms by blast

end
