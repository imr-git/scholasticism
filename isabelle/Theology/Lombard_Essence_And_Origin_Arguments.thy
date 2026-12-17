theory Lombard_Essence_And_Origin_Arguments
  imports Lombard_Generation_Dilemma_Arguments
begin

lemma a_relative_offspring_term_cannot_name_nature_as_such:
  fixes occurrence :: "'use"
    and namesOffspring relative signifiesEssence :: "'use \<Rightarrow> bool"
  assumes offspring: "\<forall>u. namesOffspring u \<longrightarrow> relative u"
    and augustine: "\<forall>u. relative u \<longrightarrow> \<not> signifiesEssence u"
    and essential: "signifiesEssence occurrence"
  shows "\<not> namesOffspring occurrence"
  using assms by metis

lemma substituting_the_same_reality_for_its_begetter_would_give_self_generation:
  fixes subject object :: "'reality"
    and generates :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes same: "subject = object"
    and noSelf: "\<forall>r. \<not> generates r r"
  shows "\<not> generates subject object"
  using assms by metis

lemma the_fathers_being_cannot_depend_on_the_wisdom_he_generates:
  fixes offspring :: "'source"
    and causeOfWisdom causeOfBeing fromFather :: "'source \<Rightarrow> bool"
  assumes begotten: "fromFather offspring"
    and simplicity: "\<forall>s. causeOfWisdom s \<longrightarrow> causeOfBeing s"
    and underived: "\<forall>s. fromFather s \<longrightarrow> \<not> causeOfBeing s"
  shows "\<not> causeOfWisdom offspring"
  using assms by metis

lemma received_in_birth_does_not_mean_itself_born:
  fixes godhead :: "'possession"
    and receivedInBirth born :: "'possession \<Rightarrow> bool"
  assumes received: "receivedInBirth godhead"
    and commonEssence: "\<not> born godhead"
  shows "\<not> (\<forall>x. receivedInBirth x \<longrightarrow> born x)"
  using assms by metis

lemma substitution_of_a_common_nature_preserves_the_nature_level_claim:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and ofThatNature :: "'nature \<Rightarrow> bool"
  assumes fromFatherNature: "ofThatNature (nature father)"
    and fs: "nature father = nature son"
    and fh: "nature father = nature spirit"
  shows "ofThatNature (nature son) \<and> ofThatNature (nature spirit)"
  using assms by metis

lemma excluding_nothing_and_an_alien_source_leaves_the_paternal_source:
  fixes fromNothing alienSource paternalSource :: "bool"
  assumes division: "fromNothing \<or> alienSource \<or> paternalSource"
    and concession: "\<not> fromNothing"
    and noAlien: "\<not> alienSource"
  shows "paternalSource"
  using assms by metis

lemma a_subsisting_source_excludes_nothing_in_procession_as_in_birth:
  fixes father son spirit :: "'person"
    and originatesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and fromNothing :: "'person \<Rightarrow> bool"
  assumes birth: "originatesFrom son father"
    and procession: "originatesFrom spirit father"
    and noSource: "\<forall>p. fromNothing p \<longrightarrow> (\<forall>q. \<not> originatesFrom p q)"
  shows "\<not> fromNothing son \<and> \<not> fromNothing spirit"
  using assms by metis

lemma to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes generation: "begets father son"
    and irreflexive: "\<forall>p. \<not> begets p p"
    and common: "nature son = nature father"
  shows "nature son = nature father \<and> son \<noteq> father \<and> \<not> (\<forall>p q. nature p = nature q \<longrightarrow> p = q)"
  using assms by metis

lemma two_personal_bearers_can_be_named_wisdom_from_wisdom_under_one_essential_predication:
  fixes father son :: "'person"
    and wisdom :: "'person \<Rightarrow> 'perfection"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes origin: "fromPerson son father"
    and noSelf: "\<forall>p. \<not> fromPerson p p"
    and oneWisdom: "wisdom son = wisdom father"
  shows "(\<exists>p q. fromPerson p q \<and> wisdom p = wisdom q \<and> p \<noteq> q) \<and> \<not> (\<forall>p q. wisdom p = wisdom q \<longrightarrow> \<not> fromPerson p q)"
  using assms by metis

lemma simplicity_allows_the_fathers_charity_and_substance_to_supply_the_same_essential_description_in_colossians:
  fixes father son :: "'person"
    and love nature :: "'person \<Rightarrow> 'reality"
    and fromReality :: "'person \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes simplicity: "love father = nature father"
    and scripturalReading: "fromReality son (love father)"
  shows "fromReality son (nature father) \<and> (fromReality son (love father) \<longleftrightarrow> fromReality son (nature father))"
  using assms by metis

lemma the_assumed_form_of_a_servant_can_be_present_while_the_fathers_nature_remains_in_the_son:
  fixes son :: "'subject"
    and bearsServantForm retainsDeity :: "'subject \<Rightarrow> bool"
  assumes assumption: "bearsServantForm son"
    and persistence: "retainsDeity son"
  shows "(\<exists>p. bearsServantForm p \<and> retainsDeity p) \<and> \<not> (\<forall>p. bearsServantForm p \<longrightarrow> \<not> retainsDeity p)"
  using assms by metis

lemma from_the_fathers_essence_can_be_expounded_personally_without_introducing_an_additional_source_beside_the_father:
  fixes father son :: "'person"
    and personalSource :: "'person \<Rightarrow> 'source"
    and origin :: "'person \<Rightarrow> 'source \<Rightarrow> bool"
    and candidate :: "'source"
  assumes fromFather: "origin son (personalSource father)"
    and oneOrigin: "\<forall>a b. origin son a \<longrightarrow> origin son b \<longrightarrow> a = b"
    and additional: "candidate \<noteq> personalSource father"
  shows "\<not> origin son candidate \<and> (\<exists>s. origin son s \<and> s = personalSource father)"
  using assms by metis

lemma the_underived_ground_of_the_fathers_wisdom_also_excludes_a_begotten_ground_of_his_essence:
  fixes offspring :: "'source"
    and causeOfWisdom causeOfBeing fromFather :: "'source \<Rightarrow> bool"
  assumes birth: "fromFather offspring"
    and simplicity: "\<forall>x. causeOfWisdom x \<longleftrightarrow> causeOfBeing x"
    and underived: "\<forall>x. fromFather x \<longrightarrow> \<not> causeOfBeing x"
  shows "(\<not> causeOfWisdom offspring \<and> \<not> causeOfBeing offspring) \<and> (\<forall>x. causeOfBeing x \<longrightarrow> \<not> fromFather x)"
proof -
 have noWisdom: "\<not> causeOfWisdom offspring"
  by (rule the_fathers_being_cannot_depend_on_the_wisdom_he_generates[where offspring=offspring and causeOfWisdom=causeOfWisdom and causeOfBeing=causeOfBeing and fromFather=fromFather, OF birth _ underived]; use simplicity in blast)
 show ?thesis using noWisdom simplicity underived by blast
qed

lemma the_essence_identified_as_what_the_father_is_cannot_determine_the_personal_agency_of_begetting_the_son:
  fixes father son :: "'person"
    and essence :: "'nature"
    and whatIs byWhichOneIs :: "'person \<Rightarrow> 'nature"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes birth: "begets father son"
    and noSelf: "\<forall>p. \<not> begets p p"
    and common: "whatIs son = whatIs father"
    and identification: "whatIs father = essence"
    and grounds: "\<forall>p. byWhichOneIs p = whatIs p"
  shows "(whatIs son = essence \<and> byWhichOneIs father = essence \<and> byWhichOneIs son = essence) \<and> son \<noteq> father \<and> \<not> (\<exists>actOfNature::'nature \<Rightarrow> bool. \<forall>p. begets p son \<longleftrightarrow> actOfNature (whatIs p)) \<and> \<not> (\<exists>actOfGround::'nature \<Rightarrow> bool. \<forall>p. begets p son \<longleftrightarrow> actOfGround (byWhichOneIs p))"
proof -
 note who = to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son[where father=father and son=son and nature=whatIs and begets=begets, OF birth noSelf common]
 have bad: "\<And>label :: 'person \<Rightarrow> 'nature. label son = label father \<Longrightarrow> \<not> (\<exists>act. \<forall>p. begets p son \<longleftrightarrow> act (label p))" using birth noSelf by metis
 have groundsSame: "byWhichOneIs son = byWhichOneIs father" using grounds common by simp
 show ?thesis using who grounds common identification bad[of whatIs] bad[of byWhichOneIs] groundsSame by metis
qed

lemma a_son_who_is_coeternal_as_natural_son_cannot_be_a_previously_other_creature_later_changed_into_the_son:
  fixes now :: "'time"
    and earlier :: "'time \<Rightarrow> 'time \<Rightarrow> bool"
    and isNaturalSon existsAsCreature isHuman :: "'time \<Rightarrow> bool"
    and adoptedHuman transformedCreature :: "bool"
  assumes coeternal: "\<forall>t. isNaturalSon t"
    and adoption: "adoptedHuman \<longrightarrow> (\<exists>t. earlier t now \<and> isHuman t \<and> \<not> isNaturalSon t)"
    and mutation: "transformedCreature \<longrightarrow> (\<exists>t. earlier t now \<and> existsAsCreature t \<and> \<not> isNaturalSon t)"
  shows "isNaturalSon now \<and> \<not> adoptedHuman \<and> \<not> transformedCreature \<and> \<not> (\<exists>t. earlier t now \<and> \<not> isNaturalSon t)"
  using assms by metis

lemma denying_another_material_source_preserves_the_two_personal_origins_without_turning_the_common_nature_into_a_begetter:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and fromNothing fromMaterial :: "'person \<Rightarrow> bool"
  assumes birth: "fromPerson son father"
    and first: "fromPerson spirit father"
    and second: "fromPerson spirit son"
    and grounds: "nature son = nature father \<and> nature spirit = nature father"
    and noSource: "\<forall>p. fromNothing p \<longrightarrow> (\<forall>q. \<not> fromPerson p q)"
    and materialExcluded: "\<forall>p q. fromPerson p q \<longrightarrow> nature p = nature q \<longrightarrow> \<not> fromMaterial p"
  shows "(fromPerson son father \<and> \<not> fromNothing son \<and> \<not> fromMaterial son) \<and> (fromPerson spirit father \<and> fromPerson spirit son \<and> \<not> fromNothing spirit \<and> \<not> fromMaterial spirit) \<and> nature spirit = nature son"
proof -
 note substantial = a_subsisting_source_excludes_nothing_in_procession_as_in_birth[where father=father and son=son and spirit=spirit and originatesFrom=fromPerson and fromNothing=fromNothing, OF birth first noSource]
 show ?thesis using substantial birth first second grounds materialExcluded by metis
qed

lemma the_same_prohibition_of_self_generation_rules_out_three_literal_assignments_of_begetting_to_the_essence:
  fixes father son :: "'person"
    and essence asFather asSon :: "'reality"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and produces :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes identity: "asFather = essence \<and> asSon = essence"
    and noSelf: "\<forall>x. \<not> produces x x"
    and birth: "begets father son"
  shows "(\<not> produces asFather essence \<and> \<not> produces essence asSon \<and> \<not> produces essence essence) \<and> begets father son"
proof -
 note reject = substituting_the_same_reality_for_its_begetter_would_give_self_generation[where generates=produces, OF _ noSelf]
 show ?thesis using reject[of asFather essence] reject[of essence asSon] reject[of essence essence] identity birth by auto
qed

lemma the_begetter_cannot_receive_from_the_begotten_the_ground_of_being_god_if_generation_presupposes_that_ground:
  fixes father son :: "'person"
    and divinity :: "'ground"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and derives :: "'ground \<Rightarrow> 'person \<Rightarrow> bool"
    and presupposes :: "'person \<Rightarrow> 'ground \<Rightarrow> bool"
  assumes birth: "begets father son"
    and priority: "\<forall>p q. begets p q \<longrightarrow> presupposes p divinity"
    and noCircle: "\<forall>p q g. begets p q \<longrightarrow> presupposes p g \<longrightarrow> \<not> derives g q"
  shows "presupposes father divinity \<and> \<not> derives divinity son \<and> \<not> (\<forall>g. presupposes father g \<longrightarrow> derives g son)"
using assms by auto

lemma the_perfect_self_disclosure_through_the_word_exceeds_the_disclosure_of_a_speakers_mind_by_a_fallible_sign:
  fixes father speaker :: "'speaker"
    and word utterance :: "'sign"
    and intended misleading :: "'content"
    and expresses :: "'sign \<Rightarrow> 'content \<Rightarrow> bool"
    and reveals :: "'sign \<Rightarrow> 'speaker \<Rightarrow> bool"
    and intends :: "'speaker \<Rightarrow> 'content \<Rightarrow> bool"
  assumes human: "reveals utterance speaker \<and> intends speaker intended \<and> expresses utterance misleading"
    and diff: "misleading \<noteq> intended"
    and trueWord: "reveals word father \<and> (\<forall>a b. expresses word a \<longrightarrow> intends father b \<longrightarrow> a = b)"
  shows "(\<exists>s p x y. reveals s p \<and> expresses s x \<and> intends p y \<and> x \<noteq> y) \<and> reveals word father \<and> (\<forall>a b. expresses word a \<longrightarrow> intends father b \<longrightarrow> a = b)"
using assms by auto

lemma counsel_from_counsel_and_will_from_will_can_have_two_personal_referents_under_one_perfection:
  fixes father son :: "'person"
    and will counsel :: "'person \<Rightarrow> 'perfection"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes birth: "fromPerson son father"
    and irreflexive: "\<forall>p. \<not> fromPerson p p"
    and one: "will son = will father \<and> counsel son = counsel father"
  shows "(\<exists>p q. fromPerson p q \<and> will p = will q \<and> p \<noteq> q) \<and> (\<exists>p q. fromPerson p q \<and> counsel p = counsel q \<and> p \<noteq> q)"
proof -
 note each = two_personal_bearers_can_be_named_wisdom_from_wisdom_under_one_essential_predication[where father=father and son=son and fromPerson=fromPerson, OF birth irreflexive]
 show ?thesis using each[where wisdom=will] each[where wisdom=counsel] one by blast
qed

lemma the_honor_of_the_begotten_can_honor_his_source_while_the_shared_essence_is_received_in_birth:
  fixes father son :: "'person"
    and godhead :: "'possession"
    and receives born :: "'possession \<Rightarrow> bool"
    and fromPerson honor :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and adorer :: "'person"
  assumes gift: "receives godhead"
    and common: "\<not> born godhead"
    and birth: "fromPerson son father"
    and praise: "honor adorer son"
    and honorsSource: "\<forall>p q r. honor p q \<longrightarrow> fromPerson q r \<longrightarrow> honor p r"
  shows "(honor adorer son \<and> honor adorer father) \<and> \<not> (\<forall>p. receives p \<longrightarrow> born p)"
proof -
 note limit = received_in_birth_does_not_mean_itself_born[where godhead=godhead and receivedInBirth=receives and born=born, OF gift common]
 show ?thesis using honorsSource birth praise limit by blast
qed

lemma the_two_forms_in_hilarys_christological_example_exclude_bodily_enclosure_and_a_change_of_divinity_into_flesh:
  fixes father son :: "'person"
    and divine servant :: "'form"
    and has :: "'person \<Rightarrow> 'form \<Rightarrow> bool"
    and indwells encloses :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and bodily :: "'person \<Rightarrow> bool"
  assumes forms: "has son divine \<and> has son servant"
    and distinct: "divine \<noteq> servant"
    and presence: "indwells father son"
    and immaterial: "\<not> bodily father"
    and localRule: "\<forall>p q. encloses q p \<longrightarrow> bodily p"
  shows "(has son divine \<and> has son servant \<and> divine \<noteq> servant) \<and> (indwells father son \<and> \<not> encloses son father)"
using assms by auto

lemma calling_the_begotten_nature_only_begotten_does_not_make_what_is_common_the_subject_of_the_personal_title:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and begotten :: "'person \<Rightarrow> bool"
  assumes origin: "begotten son \<and> \<not> begotten father"
    and one: "nature father = nature son"
  shows "(\<exists>p q. nature p = nature q \<and> begotten q \<and> \<not> begotten p) \<and> \<not> (\<exists>common::'nature \<Rightarrow> bool. \<forall>p. begotten p \<longleftrightarrow> common (nature p))"
using assms by metis

lemma the_unchangeable_birth_and_the_sons_subsistence_in_the_fathers_nature_exclude_a_second_god_of_another_nature:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and unchanged :: "'nature \<Rightarrow> bool"
  assumes birth: "fromPerson son father"
    and irrefl: "\<forall>p. \<not> fromPerson p p"
    and common: "nature son = nature father"
    and stable: "unchanged (nature father)"
  shows "((nature son = nature father \<and> son \<noteq> father) \<and> unchanged (nature son)) \<and> \<not> (nature son \<noteq> nature father)"
using assms by auto

lemma substituting_the_spirits_name_in_the_name_of_the_common_nature_does_not_make_the_spirit_a_begetter:
  fixes father son spirit :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and ofNature :: "'nature \<Rightarrow> bool"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes share: "ofNature (nature father)"
    and same: "nature father = nature son \<and> nature father = nature spirit"
    and birth: "begets father son"
    and unique: "\<forall>p. begets p son \<longrightarrow> p = father"
    and other: "spirit \<noteq> father"
  shows "(ofNature (nature son) \<and> ofNature (nature spirit)) \<and> (begets father son \<and> \<not> begets spirit son)"
proof -
 note natural = substitution_of_a_common_nature_preserves_the_nature_level_claim[where father=father and son=son and spirit=spirit and nature=nature and ofThatNature=ofNature]
 show ?thesis using natural share same birth unique other by blast
qed

lemma granting_a_father_as_the_source_does_not_require_corporeal_loss_in_the_generation_of_a_true_son:
  fixes father bodilyParent :: "'agent"
    and begets suffers corporeal :: "'agent \<Rightarrow> bool"
  assumes contrast: "begets father \<and> \<not> suffers father"
    and bodily: "begets bodilyParent \<and> suffers bodilyParent \<and> corporeal bodilyParent"
    and condition: "\<forall>x. corporeal x \<longrightarrow> begets x \<longrightarrow> suffers x"
  shows "(\<exists>x. corporeal x \<and> begets x \<and> suffers x) \<and> \<not> corporeal father \<and> \<not> (\<forall>x. begets x \<longrightarrow> suffers x)"
using assms by auto

lemma denying_every_alternative_to_the_fathers_substance_requires_a_positive_rule_for_genuine_sonship:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and fromNothing alien paternal :: "bool"
  assumes alternatives: "fromNothing \<or> alien \<or> paternal"
    and concessions: "\<not> fromNothing \<and> \<not> alien"
    and filial: "paternal \<longrightarrow> nature son = nature father"
  shows "paternal \<and> nature son = nature father"
proof -
 have p: paternal using excluding_nothing_and_an_alien_source_leaves_the_paternal_source[OF alternatives] concessions by blast
 show ?thesis using p filial by blast
qed

lemma the_three_clauses_in_hilary_distinguish_personal_authorship_a_remaining_source_and_birth_before_time:
  fixes father son :: "'person"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and fromNothing :: "'person \<Rightarrow> bool"
    and withinTime :: "'time \<Rightarrow> bool"
    and wouldBeBeforeBirth :: "'time \<Rightarrow> bool"
  assumes birth: "fromPerson son father"
    and source: "\<forall>p q. fromPerson p q \<longrightarrow> \<not> fromNothing p"
    and beforeTime: "\<forall>t. withinTime t \<longrightarrow> \<not> wouldBeBeforeBirth t"
  shows "(fromPerson son father \<and> \<not> fromNothing son) \<and> \<not> (\<exists>t. withinTime t \<and> wouldBeBeforeBirth t)"
using assms by auto

lemma the_sons_birth_from_someone_cannot_by_itself_supply_the_source_of_the_spirits_procession:
  fixes father son spirit :: "'person"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and fromNothing :: "'person \<Rightarrow> bool"
  assumes birth: "fromPerson son father"
    and procession: "fromPerson spirit father"
    and incompatible: "\<forall>p. fromNothing p \<longrightarrow> (\<forall>q. \<not> fromPerson p q)"
  shows "(\<not> fromNothing son \<and> \<not> fromNothing spirit) \<and> (\<forall>p. fromNothing p \<longrightarrow> \<not> fromPerson p father)"
proof -
 note both = a_subsisting_source_excludes_nothing_in_procession_as_in_birth[where father=father and son=son and spirit=spirit and originatesFrom=fromPerson and fromNothing=fromNothing, OF birth procession incompatible]
 show ?thesis using both incompatible by blast
qed

lemma human_words_arising_from_knowledge_and_the_divine_words_birth_from_the_father_do_not_require_identifying_the_two_modes:
  fixes human father :: "'subject"
    and inner divineWord :: "'word"
    and sourceOf :: "'word \<Rightarrow> 'subject"
    and knowsBy :: "'subject \<Rightarrow> 'knowledge"
    and fallible :: "'knowledge \<Rightarrow> bool"
  assumes origin: "sourceOf inner = human \<and> sourceOf divineWord = father"
    and different: "fallible (knowsBy human) \<and> \<not> fallible (knowsBy father)"
  shows "(\<exists>w. sourceOf w = human \<and> fallible (knowsBy (sourceOf w))) \<and> (sourceOf divineWord = father \<and> \<not> fallible (knowsBy (sourceOf divineWord))) \<and> inner \<noteq> divineWord"
using assms by auto

lemma the_unique_natural_son_and_adopted_sons_can_share_a_title_without_sharing_the_criterial_origin:
  fixes father son adopted :: "'person"
    and nature :: "'person \<Rightarrow> 'nature"
    and sonTitle byGrace byBirth :: "'person \<Rightarrow> bool"
  assumes trueSon: "byBirth son \<and> nature son = nature father"
    and gracious: "byGrace adopted \<and> \<not> byBirth adopted"
    and title: "\<forall>p. byBirth p \<or> byGrace p \<longrightarrow> sonTitle p"
    and onlySon: "\<forall>p. byBirth p \<longrightarrow> p = son"
  shows "(sonTitle son \<and> sonTitle adopted \<and> adopted \<noteq> son) \<and> (\<forall>p. byBirth p \<longrightarrow> nature p = nature father)"
using assms by auto

lemma the_will_by_which_the_father_wills_cannot_depend_on_the_begotten_as_its_only_source:
  fixes father son :: "'person"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and hasWill :: "'person \<Rightarrow> bool"
    and groundsWilling :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes birth: "fromPerson son father"
    and paternal: "hasWill father"
    and independent: "\<forall>x y. fromPerson x y \<longrightarrow> \<not> groundsWilling x y"
  shows "(fromPerson son father \<and> hasWill father) \<and> \<not> (\<forall>p. hasWill p \<longrightarrow> groundsWilling son p)"
using assms by auto

lemma the_beloved_son_in_colossians_and_other_beloved_recipients_do_not_share_one_source_by_nature:
  fixes father son believer :: "'person"
    and love nature :: "'person \<Rightarrow> 'reality"
    and fromReality :: "'person \<Rightarrow> 'reality \<Rightarrow> bool"
    and beloved :: "'person \<Rightarrow> bool"
  assumes belovedBoth: "beloved son \<and> beloved believer"
    and simplicity: "love father = nature father"
    and source: "fromReality son (love father)"
    and creature: "\<not> fromReality believer (nature father)"
  shows "(beloved son \<and> fromReality son (nature father)) \<and> (\<exists>p. beloved p \<and> \<not> fromReality p (nature father))"
proof -
 note child = simplicity_allows_the_fathers_charity_and_substance_to_supply_the_same_essential_description_in_colossians[where father=father and son=son and love=love and nature=nature and fromReality=fromReality, OF simplicity source]
 show ?thesis using child belovedBoth creature by blast
qed

lemma a_reader_must_keep_hilarys_question_about_honor_distinct_from_the_unrestricted_rule_that_every_possession_is_begotten:
  fixes godhead :: "'possession"
    and belongs received born :: "'possession \<Rightarrow> bool"
  assumes possession: "belongs godhead"
    and reading: "\<forall>x. belongs x \<longrightarrow> received x"
    and shared: "\<not> born godhead"
  shows "(\<forall>x. belongs x \<longrightarrow> received x) \<and> (received godhead \<and> \<not> (\<forall>x. belongs x \<longrightarrow> born x))"
using assms by auto

end
