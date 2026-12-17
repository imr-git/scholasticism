theory Lombard_Three_Incarnation_Accounts_Arguments
  imports Lombard_Hypostasis_And_Nature_Arguments
begin

lemma assumption_at_the_beginning_of_human_existence_excludes_antecedent_human_merit:
  fixes humanExists inUnion meritsUnion :: "'time \<Rightarrow> bool"
  assumes immediate: "\<forall>t. humanExists t \<longrightarrow> inUnion t"
    and antecedent: "\<forall>t. meritsUnion t \<longrightarrow> humanExists t \<and> \<not> inUnion t"
  shows "\<not> (\<exists>t. meritsUnion t)"
  by (rule the_presence_of_union_throughout_the_assumed_human_life_excludes_antecedent_merit_for_the_union[where humanExists=humanExists and united=inUnion and earnsUnion=meritsUnion, OF immediate antecedent])

lemma the_same_person_can_be_simple_before_and_composite_after_on_the_second_account:
  fixes prior after :: "'time"
    and word :: "'person"
    and subject :: "'time \<Rightarrow> 'person"
    and composite :: "'time \<Rightarrow> 'person \<Rightarrow> bool"
  assumes beforeSubject: "subject prior = word"
    and afterSubject: "subject after = word"
    and simple: "\<not> composite prior word"
    and assumed: "composite after word"
  shows "subject prior = subject after \<and> \<not> composite prior (subject prior) \<and> composite after (subject after)"
  using assms by metis

lemma the_habit_analogy_selects_change_in_the_assumed_without_change_in_the_assumer:
  fixes wisdom food ring garment :: "'example"
    and addedChanged recipientChanged :: "'example \<Rightarrow> bool"
  assumes wisdomCase: "\<not> addedChanged wisdom \<and> recipientChanged wisdom"
    and foodCase: "addedChanged food \<and> recipientChanged food"
    and ringCase: "\<not> addedChanged ring \<and> \<not> recipientChanged ring"
    and garmentCase: "addedChanged garment \<and> \<not> recipientChanged garment"
  shows "(addedChanged garment \<and> \<not> recipientChanged garment) \<and> \<not> (addedChanged wisdom \<and> \<not> recipientChanged wisdom) \<and> \<not> (addedChanged food \<and> \<not> recipientChanged food) \<and> \<not> (addedChanged ring \<and> \<not> recipientChanged ring)"
  using assms by metis

lemma agreement_on_personal_unity_leaves_the_reported_accounts_of_composition_distinct:
  fixes second third :: "'account"
    and one composite :: "'account \<Rightarrow> bool"
  assumes unity: "one second \<and> one third"
    and composition: "composite second"
    and clothing: "\<not> composite third"
  shows "second \<noteq> third \<and> \<not> (\<forall>a. one a \<longrightarrow> composite a) \<and> \<not> (\<forall>a. one a \<longrightarrow> \<not> composite a)"
proof -
  have both: "(\<not> (\<forall>a. one a \<longrightarrow> composite a)) \<and> (\<not> (\<forall>a. one a \<longrightarrow> \<not> composite a))"
    by (rule one_person_does_not_adjudicate_the_three_accounts[where compositeView=second and clothingView=third and onePerson=one and compositePerson=composite, OF conjunct1[OF unity] conjunct2[OF unity] composition clothing])
  show ?thesis using both composition clothing by auto
qed

lemma the_sons_equality_and_inferiority_are_indexed_to_distinct_natures:
  fixes divine human :: "'nature"
    and son father :: "'person"
    and equalAs lessAs :: "'person \<Rightarrow> 'person \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes equality: "equalAs son father divine"
    and lowly: "lessAs son father human"
    and strict: "\<forall>n. lessAs son father n \<longrightarrow> \<not> equalAs son father n"
  shows "divine \<noteq> human \<and> (\<exists>p. equalAs p father divine \<and> lessAs p father human)"
  using assms by metis

lemma the_eternal_words_appearance_in_a_humanity_need_not_make_the_divine_nature_visible:
  fixes word :: "'person"
    and human divine :: "'nature"
    and appearsIn :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes manifest: "appearsIn word human"
    and invisible: "\<not> appearsIn word divine"
  shows "human \<noteq> divine \<and> \<not> (\<forall>x y. appearsIn word x \<longrightarrow> appearsIn word y)"
  using assms by metis

lemma on_the_first_account_predication_of_divinity_of_the_man_does_not_make_the_divine_nature_a_constituent_part:
  fixes word human :: "'person"
    and soul flesh godhead :: "'part"
    and partOf :: "'part \<Rightarrow> 'person \<Rightarrow> bool"
  assumes subject: "human = word"
    and constituents: "\<forall>x. partOf x human \<longleftrightarrow> x = soul \<or> x = flesh"
    and notSoul: "godhead \<noteq> soul"
    and notFlesh: "godhead \<noteq> flesh"
  shows "partOf soul word \<and> partOf flesh word \<and> \<not> partOf godhead word"
  using assms by metis

lemma being_clothed_with_humanity_in_the_two_testimonies_does_not_make_the_word_cease_to_be_divine:
  fixes before after :: "'stage"
    and divine hasHumanFlesh hasRationalSoul :: "'stage \<Rightarrow> bool"
  assumes prior: "divine before"
    and remaining: "divine after"
    and flesh: "hasHumanFlesh after"
    and soul: "hasRationalSoul after"
  shows "(divine before \<and> divine after) \<and> (hasHumanFlesh after \<and> hasRationalSoul after) \<and> \<not> (\<forall>t. hasHumanFlesh t \<longrightarrow> \<not> divine t)"
  using assms by metis

lemma the_human_and_divine_titles_name_one_son_despite_their_different_temporal_conditions:
  fixes word flesh :: "'title"
    and son :: "'person"
    and early late :: "'stage"
    and names :: "'title \<Rightarrow> 'person"
    and divineAs humanAs :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes wordNames: "names word = son"
    and fleshNames: "names flesh = son"
    and divinity: "\<forall>t. divineAs son t"
    and prior: "\<not> humanAs son early"
    and incarnation: "humanAs son late"
  shows "names word = names flesh \<and> (divineAs (names flesh) early \<and> \<not> humanAs (names flesh) early) \<and> (divineAs (names word) late \<and> humanAs (names word) late) \<and> early \<noteq> late"
  using assms by metis

lemma the_reality_of_two_distinguishable_constituents_can_be_affirmed_of_one_subject:
  fixes subject :: "'subject"
    and first second :: "'aspect"
    and constitutes realIn :: "'aspect \<Rightarrow> 'subject \<Rightarrow> bool"
    and mark :: "'aspect \<Rightarrow> bool"
  assumes components: "constitutes first subject \<and> constitutes second subject"
    and maxim: "\<forall>x s. constitutes x s \<longrightarrow> realIn x s"
    and opposed: "mark first \<and> \<not> mark second"
  shows "(realIn first subject \<and> realIn second subject) \<and> first \<noteq> second \<and> \<not> (\<forall>x y. realIn x subject \<longrightarrow> realIn y subject \<longrightarrow> x = y)"
  using assms by metis

lemma the_completeness_of_the_humanity_assumed_requires_both_flesh_and_a_rational_soul:
  fixes word :: "'person"
    and realHuman hasFlesh hasRationalSoul completeHuman divine empties :: "'person \<Rightarrow> bool"
  assumes humanity: "realHuman word"
    and flesh: "hasFlesh word"
    and soul: "hasRationalSoul word"
    and full: "\<forall>p. completeHuman p \<longleftrightarrow> hasFlesh p \<and> hasRationalSoul p"
    and godhead: "divine word"
    and servant: "empties word"
  shows "(realHuman word \<and> completeHuman word \<and> divine word) \<and> (\<forall>p. \<not> hasRationalSoul p \<longrightarrow> \<not> completeHuman p) \<and> \<not> (\<forall>p. empties p \<longrightarrow> \<not> divine p)"
  using assms by metis

lemma descent_through_the_mother_and_equality_of_nature_with_the_father_belong_to_one_son_under_different_respects:
  fixes father mary son :: "'person"
    and paternal maternal :: "'nature"
    and davidic fromMaleSeed :: "'person \<Rightarrow> bool"
    and takesFlesh :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and shares :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and created :: "'nature \<Rightarrow> bool"
  assumes ancestry: "davidic mary"
    and birth: "takesFlesh son mary"
    and transmission: "\<forall>x y. takesFlesh x y \<longrightarrow> davidic y \<longrightarrow> davidic x"
    and virginal: "\<not> fromMaleSeed son"
    and maryHuman: "shares mary maternal"
    and fromMother: "\<forall>x y. takesFlesh x y \<longrightarrow> shares y maternal \<longrightarrow> shares x maternal"
    and fromFather: "shares father paternal \<and> shares son paternal"
    and different: "created maternal \<and> \<not> created paternal"
  shows "(davidic son \<and> \<not> (\<forall>p. davidic p \<longrightarrow> fromMaleSeed p)) \<and> (shares mary maternal \<and> shares son maternal) \<and> (shares father paternal \<and> shares son paternal) \<and> maternal \<noteq> paternal"
proof -
 have david: "davidic son \<and> \<not> (\<forall>p. davidic p \<longrightarrow> fromMaleSeed p)"
  by (rule davidic_material_descent_is_compatible_with_absence_of_a_human_father_at_conception[where mary=mary and child=son and davidic=davidic and fromMaleSeed=fromMaleSeed and takesFlesh=takesFlesh, OF ancestry birth transmission virginal])
 show ?thesis using david maryHuman fromMother birth fromFather different by metis
qed

lemma the_flesh_and_soul_named_by_hilary_do_not_make_the_word_a_substitute_for_the_human_soul:
  fixes soul flesh :: "'part"
    and son :: "'person"
    and humanConstituent :: "'part \<Rightarrow> 'person \<Rightarrow> bool"
    and givesBodilyLife :: "'part \<Rightarrow> bool"
    and wordInPlaceOfSoul :: "bool"
  assumes humanParts: "humanConstituent flesh son \<and> humanConstituent soul son"
    and animates: "givesBodilyLife soul"
    and replacement: "wordInPlaceOfSoul \<longrightarrow> \<not> (\<exists>x. humanConstituent x son \<and> givesBodilyLife x)"
  shows "(humanConstituent flesh son \<and> (\<exists>x. humanConstituent x son \<and> givesBodilyLife x)) \<and> \<not> wordInPlaceOfSoul"
  using assms by metis

lemma converse_present_predications_about_the_one_son_do_not_convert_a_new_human_predicate_into_a_new_divine_one:
  fixes word man :: "'title"
    and son :: "'person"
    and before incarnate :: "'stage"
    and names :: "'title \<Rightarrow> 'person"
    and divine human :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes divineTitle: "names word = son"
    and humanTitle: "names man = son"
    and eternal: "\<forall>t. divine son t"
    and prior: "\<not> human son before"
    and assumed: "human son incarnate"
  shows "(names word = names man \<and> names man = names word) \<and> (\<not> human (names word) before \<and> human (names word) incarnate) \<and> \<not> (\<not> divine (names man) before \<and> divine (names man) incarnate)"
proof -
 have one: "names word = names man \<and> (divine (names man) before \<and> \<not> human (names man) before) \<and> (divine (names word) incarnate \<and> human (names word) incarnate)"
   using the_human_and_divine_titles_name_one_son_despite_their_different_temporal_conditions[where word=word and flesh=man and son=son and early=before and late=incarnate and names=names and divineAs=divine and humanAs=human, OF divineTitle humanTitle eternal prior assumed] by blast
 show ?thesis using one by auto
qed

lemma the_third_schools_argument_from_a_hypothetical_female_assumption_requires_its_claim_of_absurdity:
  fixes school commentator :: "'reading"
    and allowsEssential allowsFemaleAssumption acceptsConsequent :: "'reading \<Rightarrow> bool"
  assumes possibility: "allowsFemaleAssumption school \<and> allowsFemaleAssumption commentator"
    and conditional: "\<forall>r. allowsEssential r \<longrightarrow> allowsFemaleAssumption r \<longrightarrow> acceptsConsequent r"
    and rejected: "\<not> acceptsConsequent school"
    and alternative: "allowsEssential commentator"
  shows "\<not> allowsEssential school \<and> acceptsConsequent commentator \<and> \<not> (\<forall>r. allowsFemaleAssumption r \<longrightarrow> \<not> allowsEssential r)"
  using assms by blast

lemma a_possible_female_assumption_does_not_make_the_divine_nature_sexually_differentiated:
  fixes word :: "'person"
    and humanity divinity :: "'nature"
    and belongsTo :: "'nature \<Rightarrow> 'person \<Rightarrow> bool"
    and female :: "'nature \<Rightarrow> bool"
  assumes human: "belongsTo humanity word"
    and divine: "belongsTo divinity word"
    and hypothesis: "female humanity"
    and immaterial: "\<not> female divinity"
  shows "(\<exists>n. belongsTo n word \<and> female n) \<and> (\<exists>n. belongsTo n word \<and> \<not> female n) \<and> humanity \<noteq> divinity \<and> \<not> (\<forall>n m. belongsTo n word \<longrightarrow> belongsTo m word \<longrightarrow> female n \<longrightarrow> female m)"
  using assms by metis

lemma the_garment_fits_the_same_pattern_in_augustines_third_case_and_lombards_fourth:
  fixes wisdom food ring garment :: "'example"
    and added recipient :: "'example \<Rightarrow> bool"
    and augustine lombard :: "'example \<Rightarrow> nat"
  assumes wisdomCase: "\<not> added wisdom \<and> recipient wisdom"
    and foodCase: "added food \<and> recipient food"
    and ringCase: "\<not> added ring \<and> \<not> recipient ring"
    and garmentCase: "added garment \<and> \<not> recipient garment"
    and patristic: "augustine garment = 3 \<and> augustine ring = 4"
    and scholastic: "lombard garment = 4 \<and> lombard ring = 3"
  shows "(added garment \<and> \<not> recipient garment) \<and> \<not> (added ring \<and> \<not> recipient ring) \<and> augustine garment = lombard ring \<and> augustine garment \<noteq> lombard garment"
proof -
 have fitting: "(added garment \<and> \<not> recipient garment) \<and> \<not> (added ring \<and> \<not> recipient ring)"
   using the_habit_analogy_selects_change_in_the_assumed_without_change_in_the_assumer[where wisdom=wisdom and food=food and ring=ring and garment=garment and addedChanged=added and recipientChanged=recipient, OF wisdomCase foodCase ringCase garmentCase] by blast
 show ?thesis using fitting patristic scholastic by simp
qed

lemma a_grammatical_change_from_word_became_flesh_to_god_man_preserves_the_single_person_without_conversion:
  fixes letter sentences :: "'text"
    and verbal nominal :: "'reading"
    and wording :: "'text \<Rightarrow> 'reading"
    and onePerson convertsToFlesh :: "'text \<Rightarrow> bool"
  assumes original: "wording letter = verbal"
    and reported: "wording sentences = nominal"
    and distinct: "verbal \<noteq> nominal"
    and person: "onePerson letter \<and> onePerson sentences"
    and stability: "\<not> convertsToFlesh letter \<and> \<not> convertsToFlesh sentences"
  shows "wording letter \<noteq> wording sentences \<and> (onePerson letter \<and> \<not> convertsToFlesh letter) \<and> (onePerson sentences \<and> \<not> convertsToFlesh sentences) \<and> \<not> (\<forall>x y. onePerson x \<longrightarrow> onePerson y \<longrightarrow> wording x = wording y)"
  using assms by metis

lemma the_same_spirit_can_remit_a_christians_fault_and_preserve_christ_from_ever_contracting_fault:
  fixes christ christian :: "'person"
    and spirit :: "'giver"
    and source :: "'person \<Rightarrow> 'giver"
    and everSinned forgiven :: "'person \<Rightarrow> bool"
  assumes conception: "source christ = spirit"
    and newBirth: "source christian = spirit"
    and innocence: "\<not> everSinned christ"
    and remission: "forgiven christian"
    and priorFault: "\<forall>p. forgiven p \<longrightarrow> everSinned p"
  shows "(source christ = source christian \<and> \<not> everSinned christ \<and> forgiven christian) \<and> christ \<noteq> christian \<and> \<not> (\<forall>x y. source x = source y \<longrightarrow> (everSinned x \<longleftrightarrow> everSinned y))"
  using assms by metis

end
