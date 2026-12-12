theory Lombard_Spirit_And_Origin_Arguments
  imports Lombard_Divine_Charity_Arguments
begin

lemma affirming_one_source_does_not_encode_its_exclusivity:
  fixes father son :: "'person"
    and source :: "'person \<Rightarrow> bool"
  assumes ofFather: "source father"
    and ofSon: "source son"
    and distinct: "son \<noteq> father"
  shows "source father \<and> \<not> (\<forall>p. source p \<longrightarrow> p = father)"
  using assms by metis

lemma addition_alone_is_insufficient_on_the_contrary_teaching_rule:
  fixes addition :: "'formula"
    and further contrary censuredByRule :: "'formula \<Rightarrow> bool"
  assumes added: "further addition"
    and compatible: "\<not> contrary addition"
    and meaning: "\<forall>f. censuredByRule f \<longrightarrow> contrary f"
  shows "\<exists>f. further f \<and> \<not> censuredByRule f"
  using assms by metis

lemma reception_of_spirative_power_does_not_require_a_temporal_acquisition:
  fixes sonHasPower :: "'time \<Rightarrow> bool"
    and fromFather :: "bool"
  assumes derivation: "fromFather"
    and always: "\<forall>t. sonHasPower t"
  shows "fromFather \<and> \<not> (\<exists>t. \<not> sonHasPower t)"
  using assms by metis

lemma calling_the_spirit_a_son_of_both_would_require_the_excluded_parental_pair:
  fixes bornOfBoth sonOfBoth paternalMaternalPair :: "bool"
  assumes sonship: "bornOfBoth \<longrightarrow> sonOfBoth"
    and parents: "sonOfBoth \<longrightarrow> paternalMaternalPair"
    and exclusion: "\<not> paternalMaternalPair"
  shows "\<not> bornOfBoth"
  using assms by metis

lemma divine_birth_is_a_proper_subclass_of_broad_procession:
  fixes spirit :: "'person"
    and born proceeds :: "'person \<Rightarrow> bool"
  assumes generation: "\<forall>p. born p \<longrightarrow> proceeds p"
    and origin: "proceeds spirit"
    and distinctMode: "\<not> born spirit"
  shows "(\<forall>p. born p \<longrightarrow> proceeds p) \<and> \<not> (\<forall>p. proceeds p \<longrightarrow> born p)"
  using assms by metis

lemma the_narrow_underived_reading_would_leave_the_spirit_out_of_jeromes_division:
  fixes spirit :: "'person"
    and underived born made :: "'person \<Rightarrow> bool"
  assumes fromAnother: "\<not> underived spirit"
    and notSon: "\<not> born spirit"
    and uncreated: "\<not> made spirit"
  shows "\<not> (\<forall>p. underived p \<or> born p \<or> made p)"
  using assms by metis

lemma two_givings_of_the_spirit_need_not_be_two_personal_gifts:
  fixes earth heaven :: "'occasion"
    and spirit :: "'gift"
    and givenAt :: "'occasion \<Rightarrow> 'gift"
  assumes distinct: "earth \<noteq> heaven"
    and first: "givenAt earth = spirit"
    and second: "givenAt heaven = spirit"
  shows "\<exists>a b. a \<noteq> b \<and> givenAt a = givenAt b"
  using assms by metis

lemma the_personal_gift_excludes_a_created_effects_only_account:
  fixes spirit :: "'gift"
    and given createdEffect :: "'gift \<Rightarrow> bool"
  assumes gift: "given spirit"
    and divine: "\<not> createdEffect spirit"
  shows "\<not> (\<forall>g. given g \<longrightarrow> createdEffect g)"
  using assms by metis

lemma hearing_from_the_son_does_not_require_a_passage_from_ignorance_to_knowledge:
  fixes spoken :: "'truth"
    and utteredBySon knownToSpirit learnsAsPreviouslyUnknown :: "'truth \<Rightarrow> bool"
  assumes utterance: "utteredBySon spoken"
    and unityOfTruth: "\<forall>t. utteredBySon t \<longrightarrow> knownToSpirit t"
    and newKnowledge: "\<forall>t. learnsAsPreviouslyUnknown t \<longrightarrow> \<not> knownToSpirit t"
  shows "\<not> learnsAsPreviouslyUnknown spoken"
  using assms by metis

lemma the_temporal_giving_of_grace_does_not_make_the_spirits_eternal_origin_a_temporal_event:
  fixes sending origin :: "'event"
    and gift temporal :: "'event \<Rightarrow> bool"
  assumes reception: "gift sending"
    and giving: "\<forall>e. gift e \<longrightarrow> temporal e"
    and eternal: "\<not> temporal origin"
  shows "sending \<noteq> origin"
  using assms by metis

lemma the_same_immutable_gift_received_by_several_is_outside_the_class_of_created_gifts:
  fixes spirit :: "'gift"
    and first second :: "'recipient"
    and giftTo :: "'recipient \<Rightarrow> 'gift"
    and given created mutable :: "'gift \<Rightarrow> bool"
  assumes separated: "first \<noteq> second"
    and one: "giftTo first = spirit"
    and other: "giftTo second = spirit"
    and reception: "given spirit"
    and creatures: "\<forall>g. created g \<longrightarrow> mutable g"
    and unchanged: "\<not> mutable spirit"
  shows "(\<exists>x y. x \<noteq> y \<and> giftTo x = giftTo y \<and> \<not> created (giftTo x)) \<and> \<not> (\<forall>g. given g \<longrightarrow> created g)"
  using separated one other reception creatures unchanged the_personal_gift_excludes_a_created_effects_only_account[of given spirit created] by metis

lemma pauls_intended_supplement_to_faith_rejects_a_prohibition_of_every_addition:
  fixes visit :: "'teaching"
    and supplements adds condemned :: "'teaching \<Rightarrow> bool"
  assumes thessalonians: "supplements visit"
    and completion: "\<forall>t. supplements t \<longrightarrow> adds t"
    and legitimate: "\<not> condemned visit"
  shows "adds visit \<and> \<not> (\<forall>t. adds t \<longrightarrow> condemned t)"
  using assms by metis

lemma attributing_christ_s_teaching_to_his_source_rules_out_a_general_exclusive_reading_of_such_attributions:
  fixes teaching procession :: "'thing"
    and ascribedToFather belongsToSon :: "'thing \<Rightarrow> bool"
  assumes attribution: "ascribedToFather teaching"
    and ownTeaching: "belongsToSon teaching"
    and sourceText: "ascribedToFather procession"
  shows "ascribedToFather procession \<and> \<not> (\<forall>x. ascribedToFather x \<longrightarrow> \<not> belongsToSon x)"
  using assms by metis

lemma the_sons_possession_of_spirative_power_and_the_source_of_all_he_has_explain_the_fathers_principality:
  fixes life spiration :: "'gift"
    and has fromFather :: "'gift \<Rightarrow> bool"
    and hasPowerAt :: "'time \<Rightarrow> bool"
  assumes living: "has life"
    and power: "has spiration"
    and allFrom: "\<forall>g. has g \<longrightarrow> fromFather g"
    and coeternal: "\<forall>t. hasPowerAt t"
  shows "fromFather life \<and> fromFather spiration \<and> \<not> (\<exists>t. \<not> hasPowerAt t)"
proof -
 have descent: "fromFather spiration" using power allFrom by blast
 have eternal: "fromFather spiration \<and> \<not> (\<exists>t. \<not> hasPowerAt t)"
  by (rule reception_of_spirative_power_does_not_require_a_temporal_acquisition[where sonHasPower=hasPowerAt and fromFather="fromFather spiration", OF descent coeternal])
 show ?thesis using eternal living allFrom by blast
qed

lemma the_sons_breathing_as_a_sign_of_procession_adds_a_premise_to_the_wording_about_the_father:
  fixes father son :: "'person"
    and breath :: "'sign"
    and fromSource :: "'person \<Rightarrow> bool"
    and makes signifies :: "'person \<Rightarrow> 'sign \<Rightarrow> bool"
  assumes ofFather: "fromSource father"
    and visible: "makes son breath"
    and interpretive: "signifies son breath"
    and meaning: "\<forall>p s. makes p s \<longrightarrow> signifies p s \<longrightarrow> fromSource p"
    and distinct: "son \<noteq> father"
  shows "(fromSource father \<and> fromSource son) \<and> \<not> (\<forall>p. fromSource p \<longrightarrow> p = father)"
proof -
 have ofSon: "fromSource son" using meaning visible interpretive by blast
 have scope: "fromSource father \<and> \<not> (\<forall>p. fromSource p \<longrightarrow> p = father)"
  by (rule affirming_one_source_does_not_encode_its_exclusivity[where father=father and son=son and source=fromSource, OF ofFather ofSon distinct])
 show ?thesis using scope ofSon by blast
qed

lemma the_pauline_titles_yield_lombards_procession_conclusion_under_the_origin_reading:
  fixes father son spirit raiser :: "'person"
    and begets spiritOf raises proceedsFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes generation: "begets father son"
    and personalOrigin: "\<forall>p. \<not> begets p p"
    and galatians: "spiritOf spirit son"
    and romans: "raises raiser son \<and> spiritOf spirit raiser"
    and identification: "raiser = father"
    and originReading: "\<forall>p q. spiritOf p q \<longrightarrow> proceedsFrom p q"
  shows "(proceedsFrom spirit father \<and> proceedsFrom spirit son) \<and> (\<exists>x y. x \<noteq> y \<and> proceedsFrom spirit x \<and> proceedsFrom spirit y)"
proof -
 have data: "raises father son \<and> (spiritOf spirit father \<and> spiritOf spirit son) \<and> father \<noteq> son \<and> \<not> (\<forall>p q. spiritOf spirit p \<longrightarrow> spiritOf spirit q \<longrightarrow> p = q)"
   by (rule the_two_pauline_titles_name_one_spirit_in_relation_to_distinct_persons[where father=father and son=son and spirit=spirit and raiser=raiser and begets=begets and spiritOf=spiritOf and raises=raises, OF generation personalOrigin galatians romans identification])
 have fatherTitle: "spiritOf spirit father" and sonTitle: "spiritOf spirit son" and persons: "father \<noteq> son" using data by blast+
 have both: "\<exists>x y. x \<noteq> y \<and> proceedsFrom spirit x \<and> proceedsFrom spirit y"
   by (rule spirit_of_two_distinct_persons[where father=father and son=son and spirit=spirit and spiritOf=spiritOf and proceedsFrom=proceedsFrom, OF fatherTitle sonTitle originReading persons])
 show ?thesis using both originReading fatherTitle sonTitle by blast
qed

lemma the_pauline_titles_can_hold_in_a_model_restricting_procession_to_the_father:
  fixes father son spirit :: "'person"
    and spiritOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes fatherTitle: "spiritOf spirit father"
    and sonTitle: "spiritOf spirit son"
    and distinct: "father \<noteq> son"
  shows "\<exists>source::'person \<Rightarrow> bool. source father \<and> \<not> source son \<and> spiritOf spirit father \<and> spiritOf spirit son \<and> \<not> (\<forall>p. spiritOf spirit p \<longrightarrow> source p)"
  by (rule exI[where x="\<lambda>p. p = father"]) (use assms in blast)

lemma the_father_and_spirit_share_neither_born_nor_made_while_the_relation_of_origin_distinguishes_them:
  fixes father spirit :: "'person"
    and born made :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes paternal: "\<not> born father \<and> \<not> made father"
    and spiritual: "\<not> born spirit \<and> \<not> made spirit"
    and source: "\<forall>p. \<not> fromPerson father p"
    and procession: "fromPerson spirit father"
  shows "((\<not> born father \<and> \<not> made father) \<and> (\<not> born spirit \<and> \<not> made spirit)) \<and> father \<noteq> spirit \<and> \<not> (\<forall>x. (\<forall>p. \<not> fromPerson x p) \<or> born x \<or> made x)"
proof -
 have derived: "\<not> (\<forall>p. \<not> fromPerson spirit p)" using procession by blast
 note gap = the_narrow_underived_reading_would_leave_the_spirit_out_of_jeromes_division[where spirit=spirit and underived="\<lambda>x. \<forall>p. \<not> fromPerson x p" and born=born and made=made, OF derived]
 show ?thesis using gap paternal spiritual source procession by blast
qed

lemma the_reborn_human_case_shows_that_begotten_and_made_in_the_extended_division_are_not_disjoint:
  fixes son human animal :: "'being"
    and born made reborn :: "'being \<Rightarrow> bool"
  assumes divine: "born son \<and> \<not> made son"
    and humanCase: "made human \<and> born human \<and> reborn human"
    and animalCase: "made animal \<and> born animal \<and> \<not> reborn animal"
  shows "(son \<noteq> human \<and> human \<noteq> animal) \<and> (\<exists>x. made x \<and> born x \<and> reborn x) \<and> \<not> (\<forall>x. born x \<longrightarrow> \<not> made x) \<and> \<not> (\<forall>x. made x \<longrightarrow> born x \<longrightarrow> reborn x)"
  using assms by auto

lemma denying_generation_of_the_spirit_need_not_deny_his_origin_or_distinguish_his_essence_from_the_sons:
  fixes father son spirit :: "'person"
    and essence :: "'person \<Rightarrow> 'nature"
    and begotten :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes onlySon: "\<forall>p. begotten p \<longrightarrow> p = son"
    and distinct: "spirit \<noteq> son"
    and procession: "fromPerson spirit father"
    and generation: "begotten son"
    and commonNature: "essence son = essence spirit"
  shows "(begotten son \<and> \<not> begotten spirit \<and> fromPerson spirit father) \<and> \<not> (\<forall>x y. begotten x \<longrightarrow> \<not> begotten y \<longrightarrow> essence x \<noteq> essence y) \<and> \<not> (\<forall>p. \<not> fromPerson spirit p)"
proof -
 note readings = unbegotten_has_two_readings[where father=father and son=son and spirit=spirit and begotten=begotten and fromPerson=fromPerson, OF onlySon distinct procession]
 show ?thesis using readings generation commonNature procession by blast
qed

lemma the_two_fathers_or_two_sons_difficulty_attaches_to_exclusive_personal_titles_and_not_to_simple_negation:
  fixes father son spirit :: "'person"
    and underived begotten :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes paternal: "underived father"
    and filial: "begotten son"
    and distinctFather: "spirit \<noteq> father"
    and distinctSon: "spirit \<noteq> son"
    and onlyFather: "\<forall>p. underived p \<longrightarrow> p = father"
    and onlySon: "\<forall>p. begotten p \<longrightarrow> p = son"
    and procession: "fromPerson spirit father"
  shows "(underived father \<and> begotten son \<and> \<not> underived spirit \<and> \<not> begotten spirit) \<and> fromPerson spirit father \<and> \<not> (\<forall>p. \<not> begotten p \<longrightarrow> underived p)"
proof -
 note readings = unbegotten_has_two_readings[where father=father and son=son and spirit=spirit and begotten=begotten and fromPerson=fromPerson, OF onlySon distinctSon procession]
 show ?thesis using readings paternal filial distinctFather onlyFather procession by blast
qed

lemma the_spirit_of_truth_can_be_personally_distinct_from_christ_while_christ_works_signs_through_his_own_spirit:
  fixes christ spirit truth :: "'person"
    and sign :: "'work"
    and spiritOf foreignTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and worksThrough :: "'person \<Rightarrow> 'person \<Rightarrow> 'work \<Rightarrow> bool"
    and manifestsDivinity :: "'work \<Rightarrow> 'person \<Rightarrow> bool"
  assumes distinction: "spirit \<noteq> christ"
    and title: "spiritOf spirit truth"
    and identity: "truth = christ"
    and own: "\<forall>p q. spiritOf p q \<longrightarrow> \<not> foreignTo p q"
    and deed: "worksThrough christ spirit sign"
    and showing: "\<forall>w p q. worksThrough p q w \<longrightarrow> spiritOf q p \<longrightarrow> manifestsDivinity w p"
  shows "(spirit \<noteq> christ \<and> spiritOf spirit christ \<and> \<not> foreignTo spirit christ) \<and> (manifestsDivinity sign christ \<and> \<not> (\<forall>p q w. worksThrough p q w \<longrightarrow> q \<noteq> p \<longrightarrow> foreignTo q p))"
  using assms by metis

lemma the_spirits_distribution_of_his_own_gifts_names_him_as_giver_while_the_two_sources_are_named_in_a_separate_clause:
  fixes father son spirit :: "'person"
    and grace :: "'gift"
    and source :: "'person \<Rightarrow> bool"
    and owns willsToGive gives :: "'person \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes fatherClause: "source father"
    and sonClause: "source son"
    and distinct: "son \<noteq> father"
    and proper: "owns spirit grace"
    and free: "willsToGive spirit grace"
    and distribution: "\<forall>p g. owns p g \<longrightarrow> willsToGive p g \<longrightarrow> gives p g"
  shows "(source father \<and> source son \<and> \<not> (\<forall>p. source p \<longrightarrow> p = father)) \<and> (owns spirit grace \<and> gives spirit grace) \<and> (\<exists>who. owns who grace \<and> willsToGive who grace \<and> gives who grace)"
proof -
 note scope = affirming_one_source_does_not_encode_its_exclusivity[where father=father and son=son and source=source, OF fatherClause sonClause distinct]
 show ?thesis using scope sonClause proper free distribution by blast
qed

lemma proceeding_from_both_persons_in_the_second_homily_is_compatible_with_the_equality_it_ascribes_to_the_spirit:
  fixes father son spirit :: "'person"
    and spiritOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and source :: "'person \<Rightarrow> bool"
    and rank :: "'person \<Rightarrow> nat"
  assumes fromFather: "source father"
    and fromSon: "source son"
    and distinct: "father \<noteq> son"
    and firstTitle: "spiritOf spirit father"
    and secondTitle: "spiritOf spirit son"
    and firstEquality: "rank spirit = rank father"
    and secondEquality: "rank spirit = rank son"
  shows "(source father \<and> source son \<and> rank father = rank son) \<and> (\<not> (\<forall>p. source p \<longrightarrow> rank spirit < rank p)) \<and> (\<exists>alternative::'person \<Rightarrow> bool. alternative father \<and> \<not> alternative son \<and> spiritOf spirit father \<and> spiritOf spirit son)"
proof -
 note alt = the_pauline_titles_can_hold_in_a_model_restricting_procession_to_the_father[where father=father and son=son and spirit=spirit and spiritOf=spiritOf, OF firstTitle secondTitle distinct]
 have equal: "rank father = rank son" using firstEquality secondEquality by simp
 have noRank: "\<not> (\<forall>p. source p \<longrightarrow> rank spirit < rank p)" using fromSon secondEquality by force
 show ?thesis using alt fromFather fromSon equal noRank by blast
qed

lemma the_closing_call_for_every_tongue_to_confess_the_formula_does_not_turn_selected_testimonies_into_unanimous_assent:
  fixes witness dissenter :: "'speaker"
    and cited professes calledToConfess :: "'speaker \<Rightarrow> bool"
  assumes selection: "cited witness"
    and testimony: "\<forall>p. cited p \<longrightarrow> professes p"
    and objection: "\<not> professes dissenter"
    and charge: "\<forall>p. calledToConfess p"
  shows "(\<exists>p. cited p \<and> professes p \<and> calledToConfess p) \<and> (\<exists>p. calledToConfess p \<and> \<not> professes p \<and> \<not> cited p) \<and> (\<not> (\<forall>p. professes p)) \<and> witness \<noteq> dissenter"
  using assms by metis

lemma in_hilarys_argument_searching_the_divine_depths_excludes_the_spirit_from_the_class_of_created_and_foreign_powers:
  fixes spirit creature :: "'agent"
    and searches alien created :: "'agent \<Rightarrow> bool"
  assumes paul: "searches spirit"
    and intimacy: "\<forall>x. searches x \<longrightarrow> \<not> alien x"
    and division: "\<forall>x. created x \<longrightarrow> alien x"
    and createdCase: "created creature"
  shows "(searches spirit \<and> \<not> alien spirit \<and> \<not> created spirit) \<and> (alien creature \<and> \<not> searches creature) \<and> spirit \<noteq> creature"
  using assms by metis

lemma hilarys_experience_of_rebirth_supplies_a_case_of_affirming_a_reality_while_its_manner_is_unknown:
  fixes rebirth origin :: "'fact"
    and affirms understandsMode :: "'fact \<Rightarrow> bool"
    and testimony :: "'fact \<Rightarrow> bool"
  assumes professed: "testimony rebirth"
    and confession: "testimony origin"
    and accept: "\<forall>x. testimony x \<longrightarrow> affirms x"
    and hiddenRebirth: "\<not> understandsMode rebirth"
    and hiddenOrigin: "\<not> understandsMode origin"
  shows "(affirms rebirth \<and> \<not> understandsMode rebirth) \<and> (affirms origin \<and> \<not> understandsMode origin) \<and> \<not> (\<forall>x. affirms x \<longrightarrow> understandsMode x)"
  using assms by metis

lemma the_shorter_citation_of_hilarys_prayer_retains_the_son_as_mediator_while_the_full_text_also_names_the_father_as_source:
  fixes spirit creature :: "'agent"
    and fromFather throughSon requested searches alien created :: "'agent \<Rightarrow> bool"
    and longText shortText :: "'agent \<Rightarrow> bool"
  assumes prayer: "requested spirit"
    and full: "longText spirit"
    and longSense: "\<forall>x. longText x \<longleftrightarrow> (fromFather x \<and> throughSon x)"
    and shortSense: "\<forall>x. shortText x \<longleftrightarrow> throughSon x"
    and paul: "searches spirit"
    and intimate: "\<forall>x. searches x \<longrightarrow> \<not> alien x"
    and division: "\<forall>x. created x \<longrightarrow> alien x"
    and createdCase: "created creature"
  shows "(requested spirit \<and> fromFather spirit \<and> throughSon spirit \<and> shortText spirit \<and> \<not> created spirit) \<and> (\<forall>x. longText x \<longrightarrow> shortText x) \<and> (\<exists>reading::'agent \<Rightarrow> bool. shortText spirit \<and> \<not> reading spirit \<and> (\<forall>x. (reading x \<and> throughSon x) \<longrightarrow> shortText x))"
proof -
 note contextual = in_hilarys_argument_searching_the_divine_depths_excludes_the_spirit_from_the_class_of_created_and_foreign_powers[where spirit=spirit and creature=creature and searches=searches and alien=alien and created=created, OF paul intimate division createdCase]
 have uncreated: "\<not> created spirit" using contextual by blast
 have fullClause: "fromFather spirit \<and> throughSon spirit" using longSense full by blast
 have shorter: "shortText spirit" using shortSense fullClause by blast
 have projection: "\<forall>x. longText x \<longrightarrow> shortText x" using longSense shortSense by blast
 have alternative: "\<exists>reading::'agent \<Rightarrow> bool. shortText spirit \<and> \<not> reading spirit \<and> (\<forall>x. (reading x \<and> throughSon x) \<longrightarrow> shortText x)"
  using shorter by (intro exI[of _ "\<lambda>x. False"]) simp
 show ?thesis using prayer fullClause uncreated shorter projection alternative by blast
qed

lemma the_spirit_proceeds_as_gift_while_lacking_both_the_only_begottens_nativity_and_the_created_recipients_adoptive_sonship:
  fixes son spirit recipient :: "'being"
    and natural adopted made sonTitle byGift :: "'being \<Rightarrow> bool"
  assumes nativity: "natural son"
    and grace: "adopted recipient"
    and creature: "\<forall>x. adopted x \<longrightarrow> made x"
    and twoUses: "\<forall>x. sonTitle x \<longleftrightarrow> (natural x \<or> adopted x)"
    and notBorn: "\<not> natural spirit"
    and uncreated: "\<not> made spirit"
    and given: "byGift spirit"
  shows "(sonTitle son \<and> sonTitle recipient \<and> made recipient) \<and> (byGift spirit \<and> \<not> natural spirit \<and> \<not> adopted spirit \<and> \<not> sonTitle spirit) \<and> spirit \<noteq> son \<and> spirit \<noteq> recipient"
  using assms by metis

lemma the_one_paternal_substance_does_not_supply_a_classifier_for_generation_among_those_who_proceed:
  fixes son spirit :: "'person"
    and paternalSubstance :: "'person \<Rightarrow> 'nature"
    and born proceeds :: "'person \<Rightarrow> bool"
  assumes common: "paternalSubstance son = paternalSubstance spirit"
    and nativity: "born son"
    and gift: "proceeds spirit"
    and notBorn: "\<not> born spirit"
    and inclusion: "\<forall>x. born x \<longrightarrow> proceeds x"
  shows "(proceeds son \<and> proceeds spirit \<and> son \<noteq> spirit) \<and> \<not> (\<forall>x. proceeds x \<longrightarrow> born x) \<and> \<not> (\<exists>classify::'nature \<Rightarrow> bool. \<forall>x. proceeds x \<longrightarrow> (born x \<longleftrightarrow> classify (paternalSubstance x)))"
proof -
 note modes = divine_birth_is_a_proper_subclass_of_broad_procession[where spirit=spirit and born=born and proceeds=proceeds, OF inclusion gift notBorn]
 have sonP: "proceeds son" using modes nativity by blast
 have distinct: "son \<noteq> spirit" using nativity notBorn by blast
 have impossible: "\<not> (\<exists>classify. \<forall>x. proceeds x \<longrightarrow> (born x \<longleftrightarrow> classify (paternalSubstance x)))"
 proof
  assume "\<exists>classify. \<forall>x. proceeds x \<longrightarrow> (born x \<longleftrightarrow> classify (paternalSubstance x))"
  then obtain classify where correct: "\<And>x. proceeds x \<Longrightarrow> born x \<longleftrightarrow> classify (paternalSubstance x)" by blast
  have "classify (paternalSubstance son)" using correct[OF sonP] nativity by blast
  then have "classify (paternalSubstance spirit)" by (simp only: common)
  then show False using correct[OF gift] notBorn by blast
 qed
 show ?thesis using modes sonP gift distinct impossible by blast
qed

lemma isaiahs_question_about_the_sons_generation_can_be_extended_to_the_spirits_procession_while_the_distribution_of_the_titles_is_known:
  fixes son spirit :: "'person"
    and generation procession :: "'mode"
    and born proceeds :: "'person \<Rightarrow> bool"
    and verseAsks undisclosable analogyAsks :: "'mode \<Rightarrow> bool"
  assumes nativity: "born son"
    and gift: "proceeds spirit"
    and notBorn: "\<not> born spirit"
    and inclusion: "\<forall>x. born x \<longrightarrow> proceeds x"
    and different: "generation \<noteq> procession"
    and prophet: "verseAsks generation"
    and verseScope: "\<forall>m. verseAsks m \<longrightarrow> m = generation"
    and hiddenGeneration: "undisclosable generation"
    and hiddenProcession: "undisclosable procession"
    and extend: "\<forall>m. verseAsks generation \<longrightarrow> undisclosable generation \<longrightarrow> undisclosable m \<longrightarrow> analogyAsks m"
  shows "(born son \<and> proceeds son \<and> proceeds spirit \<and> \<not> born spirit \<and> \<not> (\<forall>x. proceeds x \<longrightarrow> born x)) \<and> (verseAsks generation \<and> \<not> verseAsks procession \<and> analogyAsks procession) \<and> undisclosable generation \<and> undisclosable procession"
proof -
 note modes = divine_birth_is_a_proper_subclass_of_broad_procession[where spirit=spirit and born=born and proceeds=proceeds, OF inclusion gift notBorn]
 have sonP: "proceeds son" using modes nativity by blast
 have noVerse: "\<not> verseAsks procession" using verseScope different by blast
 have other: "analogyAsks procession" using extend prophet hiddenGeneration hiddenProcession by blast
 show ?thesis using modes nativity sonP gift notBorn prophet noVerse other hiddenGeneration hiddenProcession by blast
qed

lemma the_two_inscribed_shields_at_peters_basilica_and_the_third_at_pauls_cannot_be_one_and_the_same_witness:
  fixes leftShield rightShield paulShield :: "'shield"
    and peter paul :: "'basilica"
    and greek latin :: "'language"
    and site :: "'shield \<Rightarrow> 'basilica"
    and lettering :: "'shield \<Rightarrow> 'language"
  assumes location: "site leftShield = peter \<and> site rightShield = peter \<and> site paulShield = paul"
    and languages: "lettering leftShield = greek \<and> lettering rightShield = latin"
    and differentSite: "peter \<noteq> paul"
    and differentLanguage: "greek \<noteq> latin"
  shows "(leftShield \<noteq> rightShield \<and> leftShield \<noteq> paulShield \<and> rightShield \<noteq> paulShield) \<and> \<not> (\<forall>s. site s = peter) \<and> \<not> (\<forall>s. site s = peter \<longrightarrow> lettering s = greek)"
  using assms by metis

lemma the_roman_inscription_and_a_conciliar_prohibition_bear_on_two_different_steps_in_the_argument_from_the_creed:
  fixes addedFormula incompatibleTeaching :: "'formula"
    and additional contrary censured :: "'formula \<Rightarrow> bool"
  assumes additionalText: "additional addedFormula"
    and hypothesis: "\<not> contrary addedFormula"
    and rule: "\<forall>f. censured f \<longrightarrow> contrary f"
    and other: "contrary incompatibleTeaching \<and> censured incompatibleTeaching"
  shows "(\<exists>f. additional f \<and> \<not> censured f) \<and> \<not> (\<forall>f. additional f \<longrightarrow> censured f) \<and> (\<exists>f. contrary f \<and> censured f)"
proof -
 note supplement = addition_alone_is_insufficient_on_the_contrary_teaching_rule[where addition=addedFormula and further=additional and contrary=contrary and censuredByRule=censured, OF additionalText hypothesis rule]
 show ?thesis using supplement other by blast
qed

lemma the_two_genitives_and_the_confession_of_manifestation_through_the_son_leave_the_step_to_origin_from_the_son_explicit:
  fixes father son spirit :: "'person"
    and spiritOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and manifestedThrough givenThrough :: "'person \<Rightarrow> bool"
  assumes fatherTitle: "spiritOf spirit father"
    and sonTitle: "spiritOf spirit son"
    and persons: "father \<noteq> son"
    and communication: "manifestedThrough son \<and> givenThrough son"
  shows "(\<exists>origin::'person \<Rightarrow> bool. origin father \<and> \<not> origin son \<and> manifestedThrough son \<and> givenThrough son) \<and> (\<forall>reading::'person \<Rightarrow> bool. (\<forall>p. spiritOf spirit p \<longrightarrow> reading p) \<longrightarrow> reading father \<and> reading son)"
proof -
 obtain origin where model: "origin father \<and> \<not> origin son"
   using the_pauline_titles_can_hold_in_a_model_restricting_procession_to_the_father[where father=father and son=son and spirit=spirit and spiritOf=spiritOf, OF fatherTitle sonTitle persons] by blast
 have possible: "\<exists>origin::'person \<Rightarrow> bool. origin father \<and> \<not> origin son \<and> manifestedThrough son \<and> givenThrough son"
   using model communication by blast
 show ?thesis using possible fatherTitle sonTitle by blast
qed

lemma the_creeds_three_negations_concerning_the_spirit_leave_procession_as_a_relation_distinct_from_generation:
  fixes father son spirit :: "'person"
    and made created begotten :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes sonClause: "begotten son \<and> \<not> made son \<and> \<not> created son"
    and spiritClause: "\<not> begotten spirit \<and> \<not> made spirit \<and> \<not> created spirit"
    and procession: "fromPerson spirit father \<and> fromPerson spirit son"
  shows "(son \<noteq> spirit \<and> \<not> made son \<and> \<not> created spirit) \<and> (fromPerson spirit father \<and> fromPerson spirit son) \<and> \<not> (\<forall>p q. fromPerson p q \<longrightarrow> begotten p \<or> made p \<or> created p)"
  using assms by metis

lemma belonging_to_christ_requires_his_spirit_in_romans_without_yet_settling_the_origin_sense_of_the_genitive:
  fixes believer son :: "'person"
    and belongs hasSpirit sourceA sourceB :: "'person \<Rightarrow> bool"
  assumes paul: "\<forall>p. \<not> hasSpirit p \<longrightarrow> \<not> belongs p"
    and christian: "belongs believer"
    and first: "sourceA son"
    and second: "\<not> sourceB son"
  shows "hasSpirit believer \<and> sourceA son \<and> \<not> sourceB son \<and> (\<forall>p. belongs p \<longrightarrow> hasSpirit p)"
using assms by auto

lemma the_two_senders_and_the_one_express_procession_clause_leave_the_sons_origin_role_to_a_further_premise:
  fixes father son :: "'person"
    and sends namedInOrigin :: "'person \<Rightarrow> bool"
  assumes words: "sends father \<and> sends son"
    and clause: "namedInOrigin father \<and> \<not> namedInOrigin son"
  shows "(\<exists>p. sends p \<and> \<not> namedInOrigin p) \<and> (\<exists>p. sends p \<and> namedInOrigin p) \<and> \<not> (\<forall>p. sends p \<longrightarrow> namedInOrigin p)"
using assms by auto

lemma the_professions_of_the_318_and_the_150_distinguish_naming_the_spirit_worshipping_with_him_and_naming_a_source:
  fixes shorter fuller :: "'creed"
    and father son spirit :: "'person"
    and confesses worshipsWith namesSource :: "'creed \<Rightarrow> 'person \<Rightarrow> bool"
  assumes faith: "confesses shorter spirit \<and> confesses fuller spirit"
    and short: "\<not> namesSource shorter father"
    and long: "namesSource fuller father \<and> \<not> namesSource fuller son"
    and worship: "worshipsWith fuller father \<and> worshipsWith fuller son"
  shows "shorter \<noteq> fuller \<and> (\<exists>p. worshipsWith fuller p \<and> \<not> namesSource fuller p) \<and> \<not> (\<forall>creed. confesses creed spirit \<longrightarrow> namesSource creed father)"
using assms by auto

lemma a_supplement_that_preserves_what_was_held_and_a_replacement_that_destroys_it_are_distinct_changes_of_teaching:
  fixes visit reversal :: "'teaching"
    and held lacking :: "'claim"
    and before :: "'claim \<Rightarrow> bool"
    and after :: "'teaching \<Rightarrow> 'claim \<Rightarrow> bool"
    and supplements adds condemned :: "'teaching \<Rightarrow> bool"
  assumes paul: "supplements visit"
    and more: "\<forall>t. supplements t \<longrightarrow> adds t"
    and lawful: "\<not> condemned visit"
    and old: "before held"
    and newClaim: "\<not> before lacking"
    and kept: "after visit held \<and> after visit lacking"
    and lost: "\<not> after reversal held"
  shows "(adds visit \<and> \<not> (\<forall>t. adds t \<longrightarrow> condemned t)) \<and> (\<exists>p. \<not> before p \<and> after visit p) \<and> (\<exists>p. before p \<and> after visit p \<and> \<not> after reversal p) \<and> visit \<noteq> reversal"
proof -
 note first = pauls_intended_supplement_to_faith_rejects_a_prohibition_of_every_addition[where visit=visit and supplements=supplements and adds=adds and condemned=condemned, OF paul more lawful]
 show ?thesis using first newClaim old kept lost by blast
qed

lemma naming_the_father_as_the_source_of_what_the_son_has_is_compatible_with_the_son_having_the_received_power:
  fixes father son :: "'person"
    and source named :: "'person \<Rightarrow> bool"
    and receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes paternal: "source father"
    and gift: "receivesFrom son father"
    and theology: "\<forall>p. receivesFrom p father \<longrightarrow> source p"
    and wording: "named father \<and> \<not> named son"
    and apart: "son \<noteq> father"
  shows "(source father \<and> source son \<and> \<not> named son) \<and> \<not> (\<forall>p. source p \<longrightarrow> p = father) \<and> (\<exists>p. source p \<and> \<not> named p)"
proof -
 have filial: "source son" using theology gift by blast
 note notAlone = affirming_one_source_does_not_encode_its_exclusivity[where father=father and son=son and source=source, OF paternal filial apart]
 show ?thesis using notAlone paternal filial wording by blast
qed

lemma two_interpretations_can_agree_on_the_spirits_coming_through_the_son_while_differing_on_what_counts_as_cause:
  fixes father son :: "'person"
    and through causeA causeB :: "'person \<Rightarrow> bool"
  assumes shared: "through son"
    and paternal: "causeA father \<and> causeB father"
    and single: "\<forall>p. causeA p \<longrightarrow> p = father"
    and different: "son \<noteq> father"
    and wider: "causeB son"
  shows "(through son \<and> causeA father \<and> \<not> causeA son) \<and> (through son \<and> causeB father \<and> causeB son) \<and> \<not> (\<forall>p. causeA p \<longleftrightarrow> causeB p)"
using assms by auto

lemma didymuss_denial_of_independent_speech_appeals_to_one_divine_will_and_does_not_make_the_spirit_an_ignorant_hearer:
  fixes father son spirit :: "'person"
    and claim :: "'truth"
    and originOfSpeech :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and wills :: "'person \<Rightarrow> 'truth \<Rightarrow> bool"
    and spoken known newlyLearns :: "'truth \<Rightarrow> bool"
  assumes origins: "originOfSpeech spirit father \<and> originOfSpeech spirit son"
    and shared: "\<forall>c. wills spirit c \<longleftrightarrow> wills son c \<and> wills father c"
    and uttered: "spoken claim"
    and truth: "\<forall>c. spoken c \<longrightarrow> known c"
    and learns: "\<forall>c. newlyLearns c \<longrightarrow> \<not> known c"
  shows "(originOfSpeech spirit father \<and> originOfSpeech spirit son) \<and> \<not> (\<exists>c. wills spirit c \<and> (\<not> wills son c \<or> \<not> wills father c)) \<and> \<not> newlyLearns claim"
proof -
 note existing = hearing_from_the_son_does_not_require_a_passage_from_ignorance_to_knowledge[where spoken=claim and utteredBySon=spoken and knownToSpirit=known and learnsAsPreviouslyUnknown=newlyLearns, OF uttered truth learns]
 show ?thesis using existing origins shared by blast
qed

lemma the_second_homilys_warning_about_corrupting_conversation_concerns_the_hearer_without_proving_a_reference_to_both_sources:
  fixes first second :: "'reading"
    and discourse :: "'speech"
    and harmful threatens :: "'speech \<Rightarrow> bool"
    and confessesSonAsSource :: "'reading \<Rightarrow> bool"
  assumes company: "harmful discourse"
    and warning: "\<forall>s. harmful s \<longrightarrow> threatens s"
    and affirmed: "confessesSonAsSource first"
    and openReading: "\<not> confessesSonAsSource second"
  shows "(confessesSonAsSource first \<and> threatens discourse) \<and> (\<exists>r. threatens discourse \<and> \<not> confessesSonAsSource r) \<and> \<not> (\<forall>r. threatens discourse \<longrightarrow> confessesSonAsSource r)"
using assms by auto

lemma being_born_when_the_spirit_proceeds_does_not_require_either_a_prior_generation_or_an_earlier_procession_without_the_son:
  fixes now :: "'time"
    and born paternal filial :: "'time \<Rightarrow> bool"
  assumes birth: "\<forall>t. born t"
    and procession: "\<forall>t. paternal t"
    and communication: "\<forall>t. born t \<longrightarrow> paternal t \<longrightarrow> filial t"
  shows "(born now \<and> paternal now) \<and> \<not> (\<exists>t. born t \<and> \<not> paternal t) \<and> \<not> (\<exists>t. paternal t \<and> \<not> born t) \<and> \<not> (\<exists>t. paternal t \<and> \<not> filial t)"
proof -
 note together = no_interval_between_spirations[where born=born and fatherSpirates=paternal and sonSpirates=filial, OF birth communication]
 show ?thesis using together birth procession by blast
qed

lemma the_three_distinct_relative_titles_do_not_rank_the_whole_spirit_received_from_father_and_son:
  fixes father son spirit :: "'person"
    and first second :: "'person"
    and word gift principal :: "'person \<Rightarrow> bool"
    and possesses :: "'person \<Rightarrow> 'perfection \<Rightarrow> bool"
  assumes roles: "word son \<and> gift spirit \<and> principal father"
    and onlyGift: "\<forall>p. gift p \<longrightarrow> p = spirit"
    and apart: "son \<noteq> spirit"
    and origin: "first = spirit \<and> second = spirit"
  shows "(word son \<and> \<not> gift son \<and> gift spirit \<and> principal father) \<and> \<not> (\<exists>p. possesses first p \<and> \<not> possesses second p)"
proof -
 note equal = one_entire_terminus_of_procession[where fromFather=first and fromSon=second and whole=spirit and possesses=possesses, OF origin[THEN conjunct1] origin[THEN conjunct2]]
 have other: "\<not> gift son" using onlyGift[rule_format, of son] apart by blast
 show ?thesis using roles other equal by blast
qed

lemma lombards_shorter_third_excerpt_and_the_explanation_to_cyril_differ_on_whether_the_son_is_named_in_its_procession_clause:
  fixes shorter fuller :: "'witness"
    and father son :: "'person"
    and mentions :: "'witness \<Rightarrow> 'person \<Rightarrow> bool"
  assumes short: "mentions shorter father \<and> \<not> mentions shorter son"
    and long: "mentions fuller father \<and> mentions fuller son"
  shows "(mentions shorter father \<and> mentions fuller father) \<and> (mentions fuller son \<and> \<not> mentions shorter son) \<and> shorter \<noteq> fuller \<and> \<not> (\<forall>w. mentions w father \<longrightarrow> \<not> mentions w son)"
using assms by auto

lemma proper_paternal_origin_can_distinguish_the_unreceived_power_without_excluding_an_equally_full_received_one:
  fixes father son :: "'person"
    and power underived :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes paternal: "power father \<and> underived father"
    and gift: "fromPerson son father"
    and has: "\<forall>p q. fromPerson p q \<longrightarrow> power p"
    and receivedCase: "\<forall>p q. fromPerson p q \<longrightarrow> \<not> underived p"
  shows "(power father \<and> power son) \<and> (underived father \<and> \<not> underived son) \<and> \<not> (\<forall>p. power p \<longrightarrow> underived p)"
using assms by auto

lemma hilarys_distinct_uses_of_through_for_sending_and_being_do_not_entail_inferiority_in_the_mediator:
  fixes father son :: "'person"
    and throughSending throughBeing :: "'person \<Rightarrow> bool"
    and receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and degree :: "'person \<Rightarrow> nat"
  assumes words: "throughSending son \<and> throughBeing son"
    and source: "receivesFrom son father"
    and equality: "degree son = degree father"
  shows "(throughSending son \<and> throughBeing son \<and> receivesFrom son father) \<and> \<not> (\<forall>p. throughSending p \<longrightarrow> degree p < degree father) \<and> \<not> (\<forall>p. throughBeing p \<longrightarrow> degree p < degree father)"
using assms by (auto simp add: not_less)

lemma the_life_given_in_begetting_and_the_received_spirative_power_both_exclude_a_preexisting_son_without_the_gift:
  fixes existsSon lives hasPower :: "'time \<Rightarrow> bool"
    and lifeFromFather powerFromFather :: "bool"
  assumes existence: "\<forall>t. existsSon t"
    and life: "\<forall>t. existsSon t \<longrightarrow> lives t"
    and power: "\<forall>t. existsSon t \<longrightarrow> hasPower t"
    and source: "lifeFromFather \<and> powerFromFather"
  shows "(lifeFromFather \<and> powerFromFather) \<and> \<not> (\<exists>t. existsSon t \<and> \<not> lives t) \<and> \<not> (\<exists>t. \<not> hasPower t)"
proof -
 have always: "\<forall>t. hasPower t" using existence power by blast
 note permanent = reception_of_spirative_power_does_not_require_a_temporal_acquisition[where sonHasPower=hasPower and fromFather=powerFromFather, OF source[THEN conjunct2] always]
 show ?thesis using permanent source life by blast
qed

lemma the_father_can_be_the_author_of_the_sons_spirative_power_without_the_son_becoming_an_unreceived_second_author:
  fixes father son :: "'person"
    and source named independent :: "'person \<Rightarrow> bool"
    and receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes paternal: "source father"
    and gift: "receivesFrom son father"
    and communicates: "\<forall>p. receivesFrom p father \<longrightarrow> source p"
    and wording: "named father \<and> \<not> named son"
    and apart: "son \<noteq> father"
    and underived: "\<forall>p q. independent p \<longrightarrow> \<not> receivesFrom p q"
  shows "(source father \<and> source son \<and> \<not> named son) \<and> \<not> independent son \<and> \<not> (\<forall>p. source p \<longrightarrow> independent p)"
proof -
 note distinction = naming_the_father_as_the_source_of_what_the_son_has_is_compatible_with_the_son_having_the_received_power[where father=father and son=son and source=source and named=named and receivesFrom=receivesFrom, OF paternal gift communicates wording apart]
 have dependent: "\<not> independent son" using underived[rule_format, of son father] gift by blast
 show ?thesis using distinction[THEN conjunct1] dependent by blast
qed

lemma the_excluded_parental_pair_rules_out_the_spirits_birth_given_the_argument_that_it_would_be_from_both:
  fixes bornAtAll bornOfBoth sonOfBoth parentalPair proceeds :: "bool"
  assumes extent: "bornAtAll \<longrightarrow> bornOfBoth"
    and sonship: "bornOfBoth \<longrightarrow> sonOfBoth"
    and parents: "sonOfBoth \<longrightarrow> parentalPair"
    and exclusion: "\<not> parentalPair"
    and origin: "proceeds"
  shows "\<not> bornAtAll \<and> \<not> sonOfBoth \<and> proceeds \<and> \<not> (proceeds \<longrightarrow> bornAtAll)"
proof -
 note excluded = calling_the_spirit_a_son_of_both_would_require_the_excluded_parental_pair[OF sonship parents exclusion]
 show ?thesis using excluded extent parents exclusion origin by blast
qed

lemma the_sons_two_johannine_verbs_support_broad_procession_without_making_its_only_instance_the_spirit:
  fixes son spirit :: "'person"
    and born proceeds entersWorld :: "'person \<Rightarrow> bool"
  assumes john: "proceeds son \<and> entersWorld son"
    and filial: "born son"
    and spiritual: "proceeds spirit \<and> \<not> born spirit"
    and generation: "\<forall>p. born p \<longrightarrow> proceeds p"
  shows "(\<exists>p. proceeds p \<and> entersWorld p \<and> born p) \<and> son \<noteq> spirit \<and> \<not> (\<forall>p. proceeds p \<longrightarrow> p = spirit) \<and> \<not> (\<forall>p. proceeds p \<longrightarrow> born p)"
proof -
 note ext = divine_birth_is_a_proper_subclass_of_broad_procession[OF generation spiritual[THEN conjunct1] spiritual[THEN conjunct2]]
 have distinct: "son \<noteq> spirit" using filial spiritual by auto
 show ?thesis using ext[THEN conjunct2] john filial distinct by blast
qed

lemma the_paternal_authority_clause_in_the_full_reply_explains_the_sons_received_part_in_the_procession:
  fixes father son :: "'person"
    and source named independent :: "'person \<Rightarrow> bool"
    and receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and complete abbreviated :: "'person \<Rightarrow> bool"
  assumes paternal: "source father"
    and gift: "receivesFrom son father"
    and communicates: "\<forall>p. receivesFrom p father \<longrightarrow> source p"
    and wording: "named father \<and> \<not> named son"
    and apart: "son \<noteq> father"
    and underived: "\<forall>p q. independent p \<longrightarrow> \<not> receivesFrom p q"
    and witness: "complete father \<and> \<not> abbreviated father"
  shows "(source father \<and> source son \<and> \<not> independent son) \<and> (\<exists>p. complete p \<and> \<not> abbreviated p) \<and> \<not> (\<forall>p. source p \<longrightarrow> independent p)"
proof -
 note prev = the_father_can_be_the_author_of_the_sons_spirative_power_without_the_son_becoming_an_unreceived_second_author[where father=father and son=son and independent=independent, OF paternal gift communicates wording apart underived]
 show ?thesis using prev witness by blast
qed

lemma the_nonhuman_biped_and_the_spirit_exhibit_the_same_failure_of_conversion_in_two_different_domains:
  fixes spirit :: "'person"
    and other :: "'animal"
    and born proceeds :: "'person \<Rightarrow> bool"
    and human biped :: "'animal \<Rightarrow> bool"
  assumes generation: "\<forall>p. born p \<longrightarrow> proceeds p"
    and spiritual: "proceeds spirit \<and> \<not> born spirit"
    and humanForm: "\<forall>x. human x \<longrightarrow> biped x"
    and otherCase: "biped other \<and> \<not> human other"
  shows "((\<forall>p. born p \<longrightarrow> proceeds p) \<and> \<not> (\<forall>p. proceeds p \<longrightarrow> born p)) \<and> ((\<forall>x. human x \<longrightarrow> biped x) \<and> \<not> (\<forall>x. biped x \<longrightarrow> human x))"
proof -
 note div = divine_birth_is_a_proper_subclass_of_broad_procession[OF generation spiritual[THEN conjunct1] spiritual[THEN conjunct2]]
 show ?thesis using div humanForm otherCase by blast
qed

lemma the_rules_on_origin_and_birth_distinguish_the_spirit_from_each_of_the_other_two_under_different_tests:
  fixes father son spirit :: "'person"
    and begotten :: "'person \<Rightarrow> bool"
    and fromPerson inPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes origin: "fromPerson spirit father"
    and indwelling: "inPerson spirit father"
    and paternal: "\<forall>q. \<not> fromPerson father q"
    and filial: "begotten son"
    and unborn: "\<not> begotten spirit"
  shows "(spirit \<noteq> father \<and> spirit \<noteq> son) \<and> inPerson spirit father \<and> \<not> (\<forall>p. inPerson p father \<longrightarrow> p = father) \<and> \<not> (\<forall>p. fromPerson p father \<longrightarrow> begotten p)"
using assms by auto

lemma the_heavens_and_the_earth_defeat_the_converse_from_being_made_to_being_born_even_when_some_creatures_are_both:
  fixes earth human animal :: "'being"
    and made born reborn :: "'being \<Rightarrow> bool"
  assumes earthCase: "made earth \<and> \<not> born earth"
    and humanCase: "made human \<and> born human \<and> reborn human"
    and animalCase: "made animal \<and> born animal \<and> \<not> reborn animal"
  shows "(\<exists>x. made x \<and> \<not> born x) \<and> (\<exists>x. made x \<and> born x \<and> reborn x) \<and> (\<exists>x. made x \<and> born x \<and> \<not> reborn x) \<and> \<not> (\<forall>x. made x \<longrightarrow> born x) \<and> \<not> (\<forall>x. made x \<longrightarrow> born x \<longrightarrow> reborn x)"
using assms by auto

lemma lack_of_a_biblical_technical_title_does_not_exclude_its_customary_use_for_the_person_from_no_one:
  fixes father spirit :: "'person"
    and written customary underived born :: "'person \<Rightarrow> bool"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes usage: "\<forall>p. customary p \<longleftrightarrow> underived p"
    and paternal: "underived father"
    and biblical: "\<not> written father"
    and other: "\<not> born spirit \<and> fromPerson spirit father"
    and receivedOrigin: "\<forall>p q. fromPerson p q \<longrightarrow> \<not> underived p"
  shows "(customary father \<and> \<not> written father) \<and> (\<not> born spirit \<and> \<not> customary spirit) \<and> \<not> (\<forall>p. customary p \<longrightarrow> written p) \<and> \<not> (\<forall>p. \<not> born p \<longrightarrow> customary p)"
proof -
 have custom: "customary father" using usage[rule_format, of father] paternal by blast
 have excluded: "\<not> customary spirit" using usage[rule_format, of spirit] receivedOrigin[rule_format, of spirit father] other by blast
 show ?thesis using custom excluded other biblical by blast
qed

lemma agreement_on_distinct_persons_does_not_amount_to_a_concession_of_common_substance_in_the_exchange_with_maximinus:
  fixes son spirit :: "'person"
    and augustinian opposed :: "'person \<Rightarrow> 'nature"
  assumes persons: "son \<noteq> spirit"
    and same: "augustinian son = augustinian spirit"
    and different: "opposed son \<noteq> opposed spirit"
  shows "son \<noteq> spirit \<and> (\<exists>interpretation::'person \<Rightarrow> 'nature. interpretation son = interpretation spirit) \<and> (\<exists>interpretation::'person \<Rightarrow> 'nature. interpretation son \<noteq> interpretation spirit) \<and> augustinian \<noteq> opposed"
using assms by auto

lemma joint_origin_and_joint_sending_exclude_the_supposed_stage_in_which_only_the_son_reaches_the_creature:
  fixes father son :: "'person"
    and source sendsToCreature :: "'person \<Rightarrow> bool"
    and receives :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes sources: "source father \<and> source son"
    and mission: "sendsToCreature father \<and> sendsToCreature son"
    and order: "receives son father"
    and apart: "father \<noteq> son"
  shows "receives son father \<and> \<not> (\<forall>p. sendsToCreature p \<longrightarrow> p = son) \<and> \<not> (\<forall>p. source p \<longrightarrow> p = father) \<and> (\<exists>p. source p \<and> sendsToCreature p)"
using assms by auto

lemma the_identical_spirit_at_breath_and_pentecost_does_not_depend_on_settling_the_reason_for_the_two_occasions:
  fixes earth heaven :: "'occasion"
    and spirit :: "'gift"
    and favored alternative :: "'account"
    and givenAt :: "'occasion \<Rightarrow> 'gift"
    and linksTwoLoves :: "'account \<Rightarrow> bool"
  assumes distinct: "earth \<noteq> heaven"
    and first: "givenAt earth = spirit"
    and second: "givenAt heaven = spirit"
    and oneReading: "linksTwoLoves favored"
    and otherReading: "\<not> linksTwoLoves alternative"
  shows "(\<exists>x y. x \<noteq> y \<and> givenAt x = givenAt y) \<and> favored \<noteq> alternative \<and> \<not> (\<forall>interpretation. givenAt earth = givenAt heaven \<longrightarrow> linksTwoLoves interpretation)"
proof -
 note stable = two_givings_of_the_spirit_need_not_be_two_personal_gifts[OF distinct first second]
 show ?thesis using stable first second oneReading otherReading by auto
qed

lemma bedes_account_of_temporal_sending_combines_two_senders_with_the_spirits_own_willing_coming:
  fixes father son spirit :: "'person"
    and will :: "'person \<Rightarrow> 'will"
    and sends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and comesWillingly :: "'person \<Rightarrow> bool"
  assumes mission: "sends father spirit \<and> sends son spirit"
    and common: "will father = will son \<and> will son = will spirit"
    and self: "comesWillingly spirit"
  shows "(sends father spirit \<and> sends son spirit \<and> comesWillingly spirit) \<and> will father = will spirit \<and> \<not> (\<forall>p q. sends p q \<longrightarrow> \<not> comesWillingly q)"
using assms by auto

lemma the_gift_named_in_baptism_is_identified_on_earth_and_at_pentecost_even_when_signs_and_recipients_differ:
  fixes spirit :: "'gift"
    and earth pentecost :: "'occasion"
    and giftAt :: "'occasion \<Rightarrow> 'gift"
    and baptismallyNamed createdEffect given :: "'gift \<Rightarrow> bool"
  assumes identity: "giftAt earth = spirit \<and> giftAt pentecost = spirit"
    and profession: "baptismallyNamed spirit"
    and divinity: "\<forall>g. baptismallyNamed g \<longrightarrow> \<not> createdEffect g"
    and earthly: "given (giftAt earth)"
    and apart: "earth \<noteq> pentecost"
  shows "(\<exists>x y. x \<noteq> y \<and> giftAt x = giftAt y) \<and> given spirit \<and> \<not> (\<forall>g. given g \<longrightarrow> createdEffect g)"
proof -
 have personal: "given spirit" using identity earthly by simp
 note stable = two_givings_of_the_spirit_need_not_be_two_personal_gifts[OF apart identity[THEN conjunct1] identity[THEN conjunct2]]
 note exclusion = the_personal_gift_excludes_a_created_effects_only_account[where given=given and createdEffect=createdEffect and spirit=spirit, OF personal divinity[rule_format, OF profession]]
 show ?thesis using stable personal exclusion by blast
qed

lemma ambroses_universal_presence_and_restricted_participation_do_not_assign_the_same_extension_to_power_and_sanctifying_communion:
  fixes justPerson other :: "'recipient"
    and present just participates :: "'recipient \<Rightarrow> bool"
  assumes power: "\<forall>p. present p"
    and restriction: "\<forall>p. participates p \<longrightarrow> just p"
    and reception: "participates justPerson"
    and otherCase: "\<not> just other"
  shows "(present justPerson \<and> participates justPerson \<and> just justPerson) \<and> (present other \<and> \<not> participates other) \<and> justPerson \<noteq> other \<and> \<not> (\<forall>p. present p \<longrightarrow> participates p)"
using assms by auto

lemma different_created_spirits_and_an_undivided_spirit_of_god_are_compatible_with_the_apostles_and_prophets_receiving_one_gift:
  fixes angel otherAngel divineSpirit :: "'spirit"
    and apostle prophet :: "'recipient"
    and spirit titled :: "'spirit \<Rightarrow> bool"
    and received :: "'recipient \<Rightarrow> 'spirit"
  assumes angels: "spirit angel \<and> spirit otherAngel \<and> angel \<noteq> otherAngel"
    and unique: "\<forall>x. titled x \<longleftrightarrow> x = divineSpirit"
    and one: "titled (received apostle) \<and> titled (received prophet)"
  shows "received apostle = received prophet \<and> \<not> (\<forall>x y. spirit x \<longrightarrow> spirit y \<longrightarrow> x = y) \<and> (\<forall>x y. titled x \<longrightarrow> titled y \<longrightarrow> x = y)"
using assms by auto

lemma a_gift_equal_to_its_divine_giver_falsifies_inferiority_from_being_given_or_sent:
  fixes father son spirit :: "'person"
    and degree :: "'person \<Rightarrow> nat"
    and sends gives :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes mission: "sends father spirit \<and> sends son spirit"
    and donation: "gives son spirit"
    and equality: "degree father = degree son \<and> degree son = degree spirit"
  shows "(degree spirit = degree father \<and> degree spirit = degree son) \<and> \<not> (\<forall>p q. sends p q \<longrightarrow> degree q < degree p) \<and> \<not> (\<forall>p q. gives p q \<longrightarrow> degree q < degree p)"
proof -
 have opposed: "\<not> degree spirit < degree son" using equality by simp
 have eqs: "degree spirit = degree father \<and> degree spirit = degree son" using equality by auto
 show ?thesis using opposed eqs mission donation by blast
qed

lemma simons_request_for_reception_at_his_hands_does_not_grant_the_minister_authority_to_give_the_spirit:
  fixes minister recipient :: "'agent"
    and receivesSpirit divine :: "'agent \<Rightarrow> bool"
    and petitions bestows laysHands :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes prayer: "petitions minister recipient"
    and gift: "receivesSpirit recipient"
    and authority: "\<forall>p q. bestows p q \<longrightarrow> divine p"
    and human: "\<not> divine minister"
    and sign: "laysHands minister recipient"
  shows "(\<exists>p. petitions minister p \<and> receivesSpirit p \<and> \<not> bestows minister p) \<and> (\<exists>p q. laysHands p q \<and> receivesSpirit q \<and> \<not> bestows p q)"
proof -
 note petition = minister_petitions_for_the_personal_gift[where minister=minister and recipient=recipient and receivesSpirit=receivesSpirit and divine=divine and petitions=petitions and bestows=bestows, OF prayer gift authority human]
 have excluded: "\<not> bestows minister recipient" using human authority[rule_format, of minister recipient] by blast
 show ?thesis using petition sign gift excluded by blast
qed

lemma christs_reception_and_outpouring_have_different_grounds_while_the_human_recipient_can_invoke_the_divine_giver:
  fixes christ minister :: "'agent"
    and human divine :: "'nature"
    and receivesAs poursAs :: "'agent \<Rightarrow> 'nature \<Rightarrow> bool"
    and invokes :: "'agent \<Rightarrow> bool"
  assumes christology: "receivesAs christ human \<and> poursAs christ divine"
    and humanCase: "receivesAs minister human \<and> invokes minister"
    and restriction: "\<not> poursAs minister divine"
  shows "(receivesAs christ human \<and> poursAs christ divine) \<and> (\<exists>p. receivesAs p human \<and> invokes p \<and> \<not> poursAs p divine) \<and> \<not> (\<forall>p. receivesAs p human \<longrightarrow> poursAs p divine) \<and> christ \<noteq> minister"
using assms by auto

lemma the_galatians_receiving_the_spirit_upon_pauls_preaching_can_be_attributed_to_ministry_without_the_apostle_sending_him:
  fixes paul god :: "'agent"
    and galatian :: "'hearer"
    and preaches gives sends :: "'agent \<Rightarrow> 'hearer \<Rightarrow> bool"
    and accepts sign :: "'hearer \<Rightarrow> bool"
  assumes preaching: "preaches paul galatian"
    and believer: "accepts galatian"
    and manifest: "\<forall>h. preaches paul h \<longrightarrow> accepts h \<longrightarrow> sign h"
    and divineGift: "gives god galatian"
    and authority: "\<forall>p h. sends p h \<longrightarrow> p = god"
    and distinct: "paul \<noteq> god"
  shows "(preaches paul galatian \<and> sign galatian \<and> gives god galatian) \<and> \<not> sends paul galatian \<and> \<not> (\<forall>p h. preaches p h \<longrightarrow> sign h \<longrightarrow> sends p h)"
proof -
 have visible: "sign galatian" using manifest[rule_format, OF preaching believer] .
 have excluded: "\<not> sends paul galatian" using distinct authority[rule_format, of paul galatian] by blast
 show ?thesis using preaching visible divineGift excluded by blast
qed

lemma the_risen_sons_breath_and_the_healing_power_in_luke_are_two_witnesses_whose_signs_and_effects_remain_distinct:
  fixes father son patient :: "'person"
    and breath :: "'sign"
    and fromSource healed :: "'person \<Rightarrow> bool"
    and makes signifies :: "'person \<Rightarrow> 'sign \<Rightarrow> bool"
  assumes ofFather: "fromSource father"
    and visible: "makes son breath"
    and interpretive: "signifies son breath"
    and meaning: "\<forall>p s. makes p s \<longrightarrow> signifies p s \<longrightarrow> fromSource p"
    and distinct: "son \<noteq> father"
    and effect: "healed patient"
    and recipient: "\<not> fromSource patient"
  shows "(fromSource father \<and> fromSource son) \<and> \<not> (\<forall>p. fromSource p \<longrightarrow> p = father) \<and> (\<exists>p. healed p \<and> \<not> fromSource p)"
proof -
 note origin = the_sons_breathing_as_a_sign_of_procession_adds_a_premise_to_the_wording_about_the_father[OF ofFather visible interpretive meaning distinct]
 show ?thesis using origin effect recipient by blast
qed

end
