theory Lombard_Created_Vestige_Arguments
  imports Lombard_Trinitarian_Witness_Arguments
begin

lemma the_work_beyond_every_created_power_has_an_uncreated_maker:
  fixes work :: "'being"
    and created :: "'being \<Rightarrow> bool"
    and makes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes produced: "\<exists>p. makes p work"
    and limit: "\<forall>p. created p \<longrightarrow> \<not> makes p work"
  shows "\<exists>p. makes p work \<and> \<not> created p"
  using assms by metis

lemma a_mutable_being_differs_from_its_immutable_ground:
  fixes work :: "'being"
    and mutable immutable :: "'being \<Rightarrow> bool"
    and grounds :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes change: "mutable work"
    and origin: "\<forall>b. mutable b \<longrightarrow> (\<exists>a. immutable a \<and> grounds a b)"
    and opposed: "\<forall>a. immutable a \<longrightarrow> \<not> mutable a"
  shows "\<exists>a. grounds a work \<and> immutable a \<and> a \<noteq> work"
  using assms by metis

lemma maker_of_body_and_spirit_exceeds_both:
  fixes maker spirit body :: "'being"
    and better :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes spiritual: "better spirit body"
    and productive: "better maker spirit"
    and transitive: "\<forall>a b c. better a b \<longrightarrow> better b c \<longrightarrow> better a c"
  shows "better maker spirit \<and> better maker body"
  using assms by metis

lemma changing_formed_thing_differs_from_its_first_exemplar:
  fixes item :: "'being"
    and receivesForm varies immutable :: "'being \<Rightarrow> bool"
    and exemplarOf :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes beauty: "receivesForm item"
    and degrees: "varies item"
    and exemplar: "\<forall>x. receivesForm x \<longrightarrow> (\<exists>e. exemplarOf e x \<and> immutable e)"
    and fixity: "\<forall>e. immutable e \<longrightarrow> \<not> varies e"
  shows "\<exists>e. exemplarOf e item \<and> e \<noteq> item"
  using assms by metis

lemma recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge:
  fixes observer :: "'person"
    and seesVestige instructed inspired sufficient :: "'person \<Rightarrow> bool"
  assumes works: "seesVestige observer"
    and untaught: "\<not> instructed observer"
    and unaided: "\<not> inspired observer"
    and revelation: "\<forall>p. sufficient p \<longrightarrow> instructed p \<or> inspired p"
  shows "\<exists>p. seesVestige p \<and> \<not> sufficient p"
  using assms by metis

lemma capacity_preserves_the_image_after_lost_participation:
  fixes fallen :: "'mind"
    and capable participates image :: "'mind \<Rightarrow> bool"
  assumes retained: "capable fallen"
    and loss: "\<not> participates fallen"
    and criterion: "\<forall>m. capable m \<longrightarrow> image m"
  shows "\<exists>m. image m \<and> \<not> participates m"
  using assms by metis

lemma distinct_faculties_can_belong_to_one_mind:
  fixes memory understanding :: "'faculty"
    and self :: "'mind"
    and bearer :: "'faculty \<Rightarrow> 'mind"
  assumes different: "memory \<noteq> understanding"
    and one: "bearer memory = self"
    and two: "bearer understanding = self"
  shows "\<exists>f g. f \<noteq> g \<and> bearer f = bearer g"
  using assms by metis

lemma self_memory_requires_memory_to_reach_the_present:
  fixes self :: "'object"
    and remembered present past :: "'object \<Rightarrow> bool"
  assumes remembers: "remembered self"
    and current: "present self"
    and notPast: "\<not> past self"
  shows "(\<exists>x. remembered x \<and> present x) \<and> \<not> (\<forall>x. remembered x \<longrightarrow> past x)"
  using assms by metis

lemma separable_color_cannot_be_a_natural_power_in_the_stated_sense:
  fixes color :: "'feature"
    and uncolored :: "'state"
    and mindExists :: "'state \<Rightarrow> bool"
    and present :: "'feature \<Rightarrow> 'state \<Rightarrow> bool"
    and inseparablePower :: "'feature \<Rightarrow> bool"
  assumes subject: "mindExists uncolored"
    and absence: "\<not> present color uncolored"
    and natural: "\<forall>f t. inseparablePower f \<longrightarrow> mindExists t \<longrightarrow> present f t"
  shows "\<not> inseparablePower color"
  using assms by metis

lemma one_human_bearer_cannot_represent_each_divine_person_by_identity:
  fixes self :: "'mind"
    and father son :: "'person"
    and assigned :: "'mind \<Rightarrow> 'person"
  assumes distinct: "father \<noteq> son"
  shows "\<not> (assigned self = father \<and> assigned self = son)"
  using assms by metis

lemma self_love_requires_the_self_knowledge_it_embraces:
  fixes self :: "'mind"
    and lovesItself knowsItself generatesKnowledge :: "'mind \<Rightarrow> bool"
  assumes love: "lovesItself self"
    and known: "\<forall>m. lovesItself m \<longrightarrow> knowsItself m"
    and origin: "\<forall>m. knowsItself m \<longrightarrow> generatesKnowledge m"
  shows "knowsItself self \<and> generatesKnowledge self"
  using assms by metis

lemma adequate_self_knowledge_and_love_share_the_minds_measure:
  fixes mindMeasure knowledgeMeasure loveMeasure :: "nat"
  assumes adequacy: "knowledgeMeasure = mindMeasure"
    and correspondence: "loveMeasure = knowledgeMeasure"
  shows "loveMeasure = mindMeasure \<and> knowledgeMeasure = loveMeasure"
  using assms by metis

lemma one_person_or_divided_natures_contradicts_the_confession:
  fixes onePerson threePersons diverseNatures oneGod :: "bool"
  assumes faith: "threePersons \<and> oneGod"
    and singularity: "onePerson \<longrightarrow> \<not> threePersons"
    and division: "diverseNatures \<longrightarrow> \<not> oneGod"
  shows "\<not> onePerson \<and> \<not> diverseNatures"
  using assms by metis

lemma a_complete_first_principle_cannot_require_a_supplementary_perfection:
  fixes first second :: "'principle"
    and has :: "'principle \<Rightarrow> 'perfection \<Rightarrow> bool"
    and needed :: "'principle \<Rightarrow> 'principle \<Rightarrow> bool"
  assumes full: "\<forall>k. has first k"
    and contribution: "\<forall>a b. needed a b \<longrightarrow> (\<exists>k. has b k \<and> \<not> has a k)"
  shows "\<not> needed first second"
  using assms by metis

lemma several_ways_of_discerning_the_creator_do_not_count_several_creators:
  fixes duration orderliness :: "'evidence"
    and maker :: "'being"
    and discloses :: "'evidence \<Rightarrow> 'being"
  assumes different: "duration \<noteq> orderliness"
    and eternity: "discloses duration = maker"
    and wisdom: "discloses orderliness = maker"
  shows "\<exists>x y. x \<noteq> y \<and> discloses x = discloses y"
  using assms by metis

lemma generation_without_self_generation_distinguishes_father_and_son:
  fixes father son :: "'person"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes generation: "begets father son"
    and noSelf: "\<forall>p. \<not> begets p p"
  shows "father \<noteq> son \<and> \<not> (\<exists>p. p = father \<and> p = son)"
  using assms by metis

lemma one_created_thing_can_supply_three_distinct_respects_of_a_vestige:
  fixes creature :: "'creature"
    and unity form order :: "'aspect"
    and displays :: "'creature \<Rightarrow> 'aspect \<Rightarrow> bool"
  assumes one: "displays creature unity"
    and formed: "displays creature form"
    and ordered: "displays creature order"
    and uf: "unity \<noteq> form"
    and fo: "form \<noteq> order"
    and uo: "unity \<noteq> order"
  shows "\<exists>c a b d. displays c a \<and> displays c b \<and> displays c d \<and> a \<noteq> b \<and> b \<noteq> d \<and> a \<noteq> d"
  using assms by metis

lemma the_rational_observer_can_recognize_an_invisible_perfection_through_evidence_in_a_created_work:
  fixes observer :: "'human"
    and effect :: "'work"
    and power :: "'perfection"
    and rational :: "'human \<Rightarrow> bool"
    and accessible :: "'human \<Rightarrow> 'work \<Rightarrow> bool"
    and manifests :: "'work \<Rightarrow> 'perfection \<Rightarrow> bool"
    and canDiscern :: "'human \<Rightarrow> 'perfection \<Rightarrow> bool"
  assumes capacity: "rational observer"
    and evidence: "accessible observer effect"
    and manifestation: "manifests effect power"
    and reading: "\<forall>p w x. rational p \<longrightarrow> accessible p w \<longrightarrow> manifests w x \<longrightarrow> canDiscern p x"
  shows "canDiscern observer power \<and> (\<exists>w. accessible observer w \<and> manifests w power)"
  using assms by metis

lemma self_knowledge_of_understanding_and_willing_gives_memory_of_both_kinds_of_act:
  fixes understands wills :: "'object \<Rightarrow> bool"
    and understandingOf willingOf :: "'object \<Rightarrow> 'act"
    and knowsAct remembersAct :: "'act \<Rightarrow> bool"
  assumes awarenessOfUnderstanding: "\<forall>x. understands x \<longrightarrow> knowsAct (understandingOf x)"
    and awarenessOfWilling: "\<forall>x. wills x \<longrightarrow> knowsAct (willingOf x)"
    and retention: "\<forall>a. knowsAct a \<longrightarrow> remembersAct a"
  shows "(\<forall>x. understands x \<longrightarrow> remembersAct (understandingOf x)) \<and> (\<forall>x. wills x \<longrightarrow> remembersAct (willingOf x))"
  using assms by metis

lemma absence_of_understanding_on_the_stated_class_excludes_both_remembrance_and_willing:
  fixes intelligible understands ignorant remembers wills :: "'object \<Rightarrow> bool"
  assumes ignorance: "\<forall>x. intelligible x \<longrightarrow> \<not> understands x \<longrightarrow> ignorant x"
    and limits: "\<forall>x. ignorant x \<longrightarrow> \<not> remembers x \<and> \<not> wills x"
  shows "\<forall>x. intelligible x \<longrightarrow> (remembers x \<or> wills x) \<longrightarrow> understands x"
  using assms by metis

lemma the_wills_command_of_remembering_and_understanding_extends_to_the_use_of_both_faculties:
  fixes understands remembers :: "'object \<Rightarrow> bool"
    and understandingOf rememberingOf :: "'object \<Rightarrow> 'act"
    and uses underCommand :: "'act \<Rightarrow> bool"
  assumes useOfIntellect: "\<forall>x. understands x \<longrightarrow> uses (understandingOf x)"
    and useOfMemory: "\<forall>x. remembers x \<longrightarrow> uses (rememberingOf x)"
    and command: "\<forall>a. uses a \<longrightarrow> underCommand a"
  shows "(\<forall>x. understands x \<longrightarrow> underCommand (understandingOf x)) \<and> (\<forall>x. remembers x \<longrightarrow> underCommand (rememberingOf x))"
  using assms by metis

lemma the_powers_by_which_one_mind_remembers_contemplates_and_loves_can_reach_one_divine_object:
  fixes memory intellect will :: "'faculty"
    and mind :: "'mind"
    and god :: "'good"
    and bearer :: "'faculty \<Rightarrow> 'mind"
    and object :: "'faculty \<Rightarrow> 'good"
  assumes powers: "memory \<noteq> intellect"
    and oneSubject: "bearer memory = mind \<and> bearer intellect = mind \<and> bearer will = mind"
    and sharedEnd: "object memory = god \<and> object intellect = god \<and> object will = god"
  shows "(\<exists>f g. f \<noteq> g \<and> bearer f = bearer g) \<and> (object memory = object intellect \<and> object intellect = object will) \<and> \<not> (\<forall>f g. object f = object g \<longrightarrow> f = g) \<and> bearer will = mind"
proof -
 have faculties: "\<exists>f g. f \<noteq> g \<and> bearer f = bearer g"
    by (rule distinct_faculties_can_belong_to_one_mind[where memory=memory and understanding=intellect and self=mind and bearer=bearer]; use powers oneSubject in blast)
 show ?thesis using faculties powers oneSubject sharedEnd by metis
qed

lemma the_confession_with_which_augustine_begins_inquiry_exceeds_the_vestige_and_precedes_the_completion_of_understanding:
  fixes observer believer :: "'person"
    and seesVestige instructed inspired sufficient assents beginsKnowledge complete faceToFace :: "'person \<Rightarrow> bool"
  assumes works: "seesVestige observer"
    and untaught: "\<not> instructed observer"
    and unaided: "\<not> inspired observer"
    and revelation: "\<forall>p. sufficient p \<longrightarrow> instructed p \<or> inspired p"
    and faith: "assents believer"
    and beginning: "\<forall>p. assents p \<longrightarrow> beginsKnowledge p"
    and completion: "\<forall>p. complete p \<longrightarrow> faceToFace p"
    and present: "\<not> faceToFace believer"
  shows "(\<exists>p. seesVestige p \<and> \<not> sufficient p) \<and> (assents believer \<and> beginsKnowledge believer \<and> \<not> complete believer) \<and> \<not> (\<forall>p. assents p \<longrightarrow> complete p)"
proof -
 note sign = recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge[where observer=observer and seesVestige=seesVestige and instructed=instructed and inspired=inspired and sufficient=sufficient, OF works untaught unaided revelation]
 have unfinished: "\<not> complete believer" using present completion by blast
 show ?thesis using sign faith beginning unfinished by blast
qed

lemma excluding_self_generation_distinguishes_two_persons_while_the_spirits_proper_procession_supplies_the_other_two_distinctions:
  fixes father son spirit :: "'person"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and begetter born proceeding :: "'person \<Rightarrow> bool"
  assumes generation: "begets father son"
    and noSelf: "\<forall>p. \<not> begets p p"
    and paternal: "begetter father"
    and filial: "born son"
    and pneumatic: "proceeding spirit"
    and marks: "\<forall>p. proceeding p \<longrightarrow> \<not> begetter p \<and> \<not> born p"
  shows "(father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit) \<and> \<not> (\<exists>p. p = father \<and> p = son) \<and> (\<not> begetter spirit \<and> \<not> born spirit)"
proof -
 note first = generation_without_self_generation_distinguishes_father_and_son[where father=father and son=son and begets=begets, OF generation noSelf]
 have proper: "\<not> begetter spirit \<and> \<not> born spirit" using marks pneumatic by blast
 show ?thesis using first proper paternal filial by blast
qed

lemma three_relative_descriptions_of_one_mind_do_not_identify_the_powers_by_which_it_remembers_understands_and_wills:
  fixes memory intellect will :: "'faculty"
    and mind :: "'mind"
    and bearer :: "'faculty \<Rightarrow> 'mind"
    and role :: "'faculty \<Rightarrow> 'respect"
  assumes one: "bearer memory = mind"
    and two: "bearer intellect = mind"
    and three: "bearer will = mind"
    and mi: "role memory \<noteq> role intellect"
    and mw: "role memory \<noteq> role will"
    and iw: "role intellect \<noteq> role will"
  shows "(bearer memory = bearer intellect \<and> bearer intellect = bearer will) \<and> (memory \<noteq> intellect \<and> memory \<noteq> will \<and> intellect \<noteq> will) \<and> (\<exists>f g. f \<noteq> g \<and> bearer f = bearer g) \<and> \<not> (\<exists>assign::'mind \<Rightarrow> 'respect. assign (bearer memory) = role memory \<and> assign (bearer intellect) = role intellect \<and> assign (bearer will) = role will)"
proof -
 have apart: "memory \<noteq> intellect" using mi by auto
 note contrast = distinct_faculties_can_belong_to_one_mind[where memory=memory and understanding=intellect and self=mind and bearer=bearer, OF apart one two]
 have same: "bearer memory = bearer intellect \<and> bearer intellect = bearer will" using one two three by simp
 have differs: "memory \<noteq> intellect \<and> memory \<noteq> will \<and> intellect \<noteq> will" using mi mw iw by auto
 have no: "\<not> (\<exists>assign. assign (bearer memory) = role memory \<and> assign (bearer intellect) = role intellect \<and> assign (bearer will) = role will)" using mi one two by auto
 show ?thesis using same differs contrast no by simp
qed

lemma adding_self_remembrance_to_the_argument_from_self_love_requires_a_separate_premise_about_knowledge:
  fixes loves knows remembers :: "'state \<Rightarrow> bool"
  assumes love: "\<forall>s. loves s \<longrightarrow> knows s"
  shows "((\<forall>s. (loves s \<or> remembers s) \<longrightarrow> knows s) \<longleftrightarrow> (\<forall>s. remembers s \<longrightarrow> knows s)) \<and> (\<forall>s. \<not> knows s \<longrightarrow> \<not> loves s) \<and> (\<forall>s. remembers s \<longrightarrow> \<not> knows s \<longrightarrow> \<not> (\<forall>t. (loves t \<or> remembers t) \<longrightarrow> knows t))"
  using assms by metis

lemma the_capacity_to_know_or_love_another_extends_beyond_the_bearer_in_a_different_sense_from_a_colour_belonging_to_two_bodies:
  fixes self other :: "'being"
    and color love knowledge :: "'quality"
    and inheres reaches :: "'quality \<Rightarrow> 'being \<Rightarrow> bool"
  assumes distinct: "self \<noteq> other"
    and particular: "inheres color self"
    and oneBearer: "\<forall>x y. inheres color x \<longrightarrow> inheres color y \<longrightarrow> x = y"
    and selfLoved: "reaches love self"
    and anotherLoved: "reaches love other"
    and selfKnown: "reaches knowledge self"
    and anotherKnown: "reaches knowledge other"
  shows "(inheres color self \<and> \<not> inheres color other) \<and> (reaches love self \<and> reaches love other \<and> reaches knowledge self \<and> reaches knowledge other) \<and> \<not> (\<forall>x y. reaches love x \<longrightarrow> reaches love y \<longrightarrow> x = y) \<and> \<not> (\<forall>x y. reaches knowledge x \<longrightarrow> reaches knowledge y \<longrightarrow> x = y)"
  using assms by metis

lemma the_goodness_from_which_things_are_made_and_preserved_can_give_distinct_measures_for_remaining_in_good:
  fixes volitional other :: "'creature"
    and made preserved byWill byCapacity :: "'creature \<Rightarrow> bool"
    and stays wills can :: "'creature \<Rightarrow> nat"
    and supremelyGood :: "bool"
  assumes work: "made volitional \<and> preserved other"
    and source: "\<forall>x. made x \<or> preserved x \<longrightarrow> supremelyGood"
    and twoCases: "byWill volitional \<and> byCapacity other"
    and willMeasure: "\<forall>x. byWill x \<longrightarrow> stays x = wills x"
    and capacityMeasure: "\<forall>x. byCapacity x \<longrightarrow> stays x = can x"
  shows "(supremelyGood \<and> stays volitional = wills volitional \<and> stays other = can other) \<and> ((wills volitional \<noteq> can volitional) \<longrightarrow> \<not> (\<forall>x. stays x = can x)) \<and> ((wills other \<noteq> can other) \<longrightarrow> \<not> (\<forall>x. stays x = wills x))"
  using assms by metis

lemma the_gifts_origin_from_father_and_son_and_his_equal_immutability_with_them_have_distinct_consequences:
  fixes father son spirit :: "'person"
    and degree :: "'person \<Rightarrow> nat"
    and fromSomeone :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and divine worthyOfWorship :: "'person \<Rightarrow> bool"
  assumes gift: "fromSomeone spirit father \<and> fromSomeone spirit son"
    and equal: "degree spirit = degree father \<and> degree spirit = degree son"
    and divinity: "divine father \<and> divine son \<and> divine spirit"
    and fatherHonored: "worthyOfWorship father"
    and worship: "\<forall>p q. divine p \<longrightarrow> divine q \<longrightarrow> degree p = degree q \<longrightarrow> worthyOfWorship q \<longrightarrow> worthyOfWorship p"
  shows "(fromSomeone spirit father \<and> fromSomeone spirit son \<and> worthyOfWorship spirit) \<and> (degree father = degree son \<and> worthyOfWorship son) \<and> \<not> (\<forall>p q. fromSomeone p q \<longrightarrow> degree p < degree q)"
proof -
 have honored: "worthyOfWorship spirit" and other: "worthyOfWorship son" using equal divinity fatherHonored worship by metis+
 have noLower: "\<not> degree spirit < degree father" using equal by simp
 show ?thesis using gift equal honored other noLower by metis
qed

lemma inferring_goodness_from_created_preservation_does_not_by_itself_supply_sufficient_knowledge_of_the_personal_trinity:
  fixes observer :: "'person"
    and creature :: "'creature"
    and made kept :: "'creature \<Rightarrow> bool"
    and good :: "bool"
    and sees instructed inspired sufficient :: "'person \<Rightarrow> bool"
  assumes preservation: "kept creature"
    and divineGoodness: "\<forall>x. made x \<or> kept x \<longrightarrow> good"
    and work: "sees observer"
    and withoutTeaching: "\<not> instructed observer"
    and withoutInspiration: "\<not> inspired observer"
    and needs: "\<forall>viewer. sufficient viewer \<longrightarrow> instructed viewer \<or> inspired viewer"
  shows "good \<and> (\<exists>viewer. sees viewer \<and> \<not> sufficient viewer) \<and> \<not> (\<forall>viewer. sees viewer \<longrightarrow> good \<longrightarrow> sufficient viewer)"
proof -
 have goodness: good using preservation divineGoodness by blast
 note counterexample = recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge[where observer=observer and seesVestige=sees and instructed=instructed and inspired=inspired and sufficient=sufficient, OF work withoutTeaching withoutInspiration needs]
 show ?thesis using counterexample goodness by blast
qed

lemma the_readings_of_pauls_creature_as_a_knower_and_as_a_temporal_start_leave_the_act_of_understanding_to_the_rational_observer:
  fixes reader :: "'human"
    and world :: "'work"
    and perfection :: "'perfection"
    and greater shares rational :: "'human \<Rightarrow> bool"
    and accessible :: "'human \<Rightarrow> 'work \<Rightarrow> bool"
    and manifests :: "'work \<Rightarrow> 'perfection \<Rightarrow> bool"
    and canDiscern :: "'human \<Rightarrow> 'perfection \<Rightarrow> bool"
    and sinceCreation :: "'work \<Rightarrow> bool"
  assumes grounds: "greater reader \<or> shares reader"
    and observer: "\<forall>p. (greater p \<or> shares p) \<longrightarrow> rational p"
    and witness: "accessible reader world \<and> manifests world perfection"
    and temporal: "sinceCreation world"
    and understanding: "\<forall>p w x. rational p \<longrightarrow> accessible p w \<longrightarrow> manifests w x \<longrightarrow> canDiscern p x"
  shows "(rational reader \<and> canDiscern reader perfection) \<and> (\<exists>w. sinceCreation w \<and> accessible reader w \<and> manifests w perfection)"
proof -
 note result = the_rational_observer_can_recognize_an_invisible_perfection_through_evidence_in_a_created_work[where observer=reader and effect=world and power=perfection and rational=rational and accessible=accessible and manifests=manifests and canDiscern=canDiscern]
 show ?thesis using result grounds observer witness temporal understanding by blast
qed

lemma a_visible_work_beyond_human_art_alone_does_not_yet_exclude_a_maker_among_other_creatures:
  fixes other :: "'being"
    and heaven art :: "'work"
    and creature humanAgent :: "'being \<Rightarrow> bool"
    and makes destroys :: "'being \<Rightarrow> 'work \<Rightarrow> bool"
  assumes artMaker: "creature other \<and> makes other art"
    and humanLimit: "\<forall>x. humanAgent x \<longrightarrow> \<not> makes x art"
    and world: "\<exists>p. makes p heaven"
    and limits: "\<forall>p. creature p \<longrightarrow> \<not> makes p heaven \<and> \<not> destroys p heaven"
  shows "(\<exists>p. makes p heaven \<and> \<not> creature p) \<and> (\<forall>p. creature p \<longrightarrow> \<not> destroys p heaven) \<and> (\<exists>w. (\<forall>p. humanAgent p \<longrightarrow> \<not> makes p w) \<and> (\<exists>p. creature p \<and> makes p w))"
  using assms by metis

lemma excluding_bodies_and_mutable_spirits_does_not_make_the_simple_source_an_effect_of_one_of_its_own_creatures:
  fixes creator soul :: "'being"
    and body mutable immutable simple made :: "'being \<Rightarrow> bool"
    and grounds :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes cause: "immutable creator \<and> simple creator \<and> grounds creator soul"
    and subject: "mutable soul"
    and excludeBody: "\<forall>x. body x \<longrightarrow> \<not> simple x"
    and opposed: "\<forall>x. immutable x \<longrightarrow> \<not> mutable x"
    and dependence: "\<forall>x. made x \<longrightarrow> mutable x"
  shows "(\<not> body creator \<and> \<not> mutable creator \<and> \<not> made creator) \<and> (grounds creator soul \<and> creator \<noteq> soul) \<and> (\<forall>x. body x \<or> mutable x \<longrightarrow> x \<noteq> creator)"
  using assms by metis

lemma the_masters_spirit_and_augustines_life_preserve_a_comparison_with_body_without_identifying_every_living_body_as_an_incorporeal_spirit:
  fixes creator spirit plant :: "'being"
    and living incorporeal corporeal :: "'being \<Rightarrow> bool"
    and better :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes cases: "living spirit \<and> incorporeal spirit \<and> living plant \<and> corporeal plant"
    and limits: "\<forall>x. corporeal x \<longrightarrow> \<not> incorporeal x"
    and relative: "better spirit plant"
    and source: "better creator spirit"
    and order: "\<forall>x y z. better x y \<longrightarrow> better y z \<longrightarrow> better x z"
  shows "(better creator spirit \<and> better creator plant) \<and> (\<exists>x. living x \<and> \<not> incorporeal x) \<and> \<not> (\<forall>x. living x \<longrightarrow> incorporeal x)"
proof -
 note above = maker_of_body_and_spirit_exceeds_both[where maker=creator and spirit=spirit and body=plant and better=better, OF relative source order]
 show ?thesis using above cases limits by blast
qed

lemma the_absence_of_all_form_would_preclude_both_sensible_and_intelligible_instances_while_their_forms_can_differ_in_degree:
  fixes body soul :: "'being"
    and existsAs hasForm varies immutable :: "'being \<Rightarrow> bool"
    and sensed understood :: "'being \<Rightarrow> bool"
    and exemplar :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes works: "existsAs body \<and> existsAs soul"
    and powers: "sensed body \<and> understood soul"
    and absence: "\<forall>x. \<not> hasForm x \<longrightarrow> \<not> existsAs x"
    and degrees: "varies body \<and> varies soul"
    and source: "\<forall>x. hasForm x \<longrightarrow> (\<exists>y. exemplar y x \<and> immutable y)"
    and fixity: "\<forall>x. immutable x \<longrightarrow> \<not> varies x"
  shows "(sensed body \<and> understood soul \<and> hasForm body \<and> hasForm soul) \<and> (\<exists>a. exemplar a body \<and> a \<noteq> body) \<and> (\<exists>a. exemplar a soul \<and> a \<noteq> soul)"
proof -
 have both: "hasForm body" "hasForm soul" using absence works by blast+
 note ex = changing_formed_thing_differs_from_its_first_exemplar[where receivesForm=hasForm and varies=varies and immutable=immutable and exemplarOf=exemplar]
 show ?thesis using ex both powers degrees source fixity by blast
qed

lemma four_discoveries_from_the_works_can_belong_to_one_simple_creator_without_being_four_parts_of_its_essence:
  fixes duration magnitude arrangement governance :: "'evidence"
    and creator :: "'being"
    and discloses :: "'evidence \<Rightarrow> 'being"
    and eternal omnipotent wise good :: "'being \<Rightarrow> bool"
  assumes testimonies: "discloses duration = creator \<and> discloses magnitude = creator \<and> discloses arrangement = creator \<and> discloses governance = creator"
    and evidence: "duration \<noteq> arrangement"
    and first: "eternal (discloses duration)"
    and second: "omnipotent (discloses magnitude)"
    and third: "wise (discloses arrangement)"
    and fourth: "good (discloses governance)"
  shows "(eternal creator \<and> omnipotent creator \<and> wise creator \<and> good creator) \<and> (\<exists>x y. x \<noteq> y \<and> discloses x = discloses y)"
proof -
 note distinction = several_ways_of_discerning_the_creator_do_not_count_several_creators[where duration=duration and orderliness=arrangement and maker=creator and discloses=discloses]
 show ?thesis using distinction testimonies evidence first second third fourth by metis
qed

lemma creation_by_the_word_and_reconciliation_in_the_gift_join_the_three_distinct_relations_to_the_same_created_beneficiary:
  fixes person :: "'creature"
    and creator :: "'origin"
    and word :: "'form"
    and grace :: "'gift"
    and createdBy returnsTo :: "'creature \<Rightarrow> 'origin \<Rightarrow> bool"
    and madeThrough followsLikeness :: "'creature \<Rightarrow> 'form \<Rightarrow> bool"
    and benefits restored :: "'creature \<Rightarrow> 'gift \<Rightarrow> bool"
    and united preserved :: "'creature \<Rightarrow> bool"
  assumes creation: "createdBy person creator \<and> madeThrough person word"
    and returnRule: "\<forall>p. createdBy p creator \<longrightarrow> benefits p grace \<longrightarrow> returnsTo p creator"
    and formation: "\<forall>p. madeThrough p word \<longrightarrow> restored p grace \<longrightarrow> followsLikeness p word"
    and mercy: "benefits person grace \<and> restored person grace"
    and peace: "\<forall>p. followsLikeness p word \<longrightarrow> restored p grace \<longrightarrow> united p \<and> preserved p"
  shows "(createdBy person creator \<and> returnsTo person creator) \<and> (madeThrough person word \<and> followsLikeness person word) \<and> (restored person grace \<and> united person \<and> preserved person)"
  using assms by metis

lemma failure_at_the_third_sign_can_coexist_with_real_earlier_recognition_without_yielding_sufficient_knowledge_of_the_personal_trinity:
  fixes reader :: "'observer"
    and first second third :: "'sign"
    and performs :: "'sign \<Rightarrow> bool"
    and sees instructed inspired sufficient :: "'observer \<Rightarrow> bool"
  assumes signs: "performs first \<and> performs second \<and> \<not> performs third"
    and trace: "sees reader"
    and noTeaching: "\<not> instructed reader"
    and noInspiration: "\<not> inspired reader"
    and limits: "\<forall>p. sufficient p \<longrightarrow> instructed p \<or> inspired p"
  shows "(third \<noteq> first \<and> third \<noteq> second) \<and> \<not> (\<forall>s. performs s) \<and> (\<exists>p. sees p \<and> \<not> sufficient p)"
proof -
 note limit = recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge[where observer=reader and seesVestige=sees and instructed=instructed and inspired=inspired and sufficient=sufficient, OF trace noTeaching noInspiration limits]
 show ?thesis using signs limit by metis
qed

lemma the_painted_panel_can_bear_the_name_image_without_becoming_its_painting_and_the_human_can_bear_it_without_becoming_the_divine_trinity:
  fixes panel painting human mentalImage :: "'item"
    and bears :: "'item \<Rightarrow> 'item \<Rightarrow> bool"
    and depicts calledImage :: "'item \<Rightarrow> bool"
  assumes instances: "bears panel painting \<and> bears human mentalImage"
    and images: "depicts painting \<and> depicts mentalImage"
    and transfer: "\<forall>x y. bears x y \<longrightarrow> depicts y \<longrightarrow> calledImage x"
    and distinction: "panel \<noteq> painting \<and> human \<noteq> mentalImage"
  shows "(calledImage panel \<and> calledImage human) \<and> (\<exists>x y. bears x y \<and> depicts y \<and> calledImage x \<and> x \<noteq> y) \<and> \<not> (\<forall>x y. bears x y \<longrightarrow> calledImage x \<longrightarrow> x = y)"
  using assms by metis

lemma self_presence_and_the_remembering_of_each_retained_content_make_memory_an_object_to_itself_in_the_stated_sense:
  fixes memory :: "'object"
    and inMemory remembered present past :: "'object \<Rightarrow> bool"
  assumes selfPresence: "inMemory memory \<and> present memory \<and> \<not> past memory"
    and test: "\<forall>x. \<not> remembered x \<longrightarrow> \<not> inMemory x"
  shows "(remembered memory \<and> (\<forall>x. inMemory x \<longrightarrow> remembered x)) \<and> \<not> (\<forall>x. remembered x \<longrightarrow> past x)"
proof -
 have retained: "\<And>x. inMemory x \<Longrightarrow> remembered x" using test by blast
 have personal: "remembered memory" using selfPresence retained by blast
 note presentCase = self_memory_requires_memory_to_reach_the_present[where self=memory and remembered=remembered and present=present and past=past]
 show ?thesis using presentCase personal retained selfPresence by blast
qed

lemma the_mind_alone_is_parent_of_its_own_knowledge_because_it_is_both_knower_and_known:
  fixes mind other :: "'being"
    and selfAct otherAct :: "'act"
    and knower known :: "'act \<Rightarrow> 'being"
    and parent :: "'being \<Rightarrow> 'act \<Rightarrow> bool"
  assumes own: "knower selfAct = mind \<and> known selfAct = mind"
    and elsewhere: "knower otherAct = mind \<and> known otherAct = other"
    and different: "mind \<noteq> other"
    and origins: "\<forall>p a. parent p a \<longleftrightarrow> p = knower a \<or> p = known a"
  shows "(\<forall>p. parent p selfAct \<longleftrightarrow> p = mind) \<and> (parent mind otherAct \<and> parent other otherAct) \<and> \<not> (\<forall>a p q. parent p a \<longrightarrow> parent q a \<longrightarrow> p = q)"
  using assms by metis

lemma the_mind_its_knowledge_and_its_love_can_be_present_in_one_another_without_collapsing_their_roles_of_origin:
  fixes mind knowledge love :: "'term"
    and inAct embraced sourceOf :: "'term \<Rightarrow> 'term \<Rightarrow> bool"
  assumes origin: "sourceOf mind knowledge"
    and opposed: "\<not> sourceOf knowledge mind"
    and locations: "inAct mind love \<and> inAct love knowledge \<and> inAct knowledge mind"
    and bond: "embraced love mind \<and> embraced love knowledge"
  shows "(sourceOf mind knowledge \<and> \<not> sourceOf knowledge mind) \<and> (inAct mind love \<and> inAct love knowledge \<and> inAct knowledge mind) \<and> (embraced love mind \<and> embraced love knowledge) \<and> \<not> (\<forall>x y. inAct x y \<longrightarrow> sourceOf x y)"
  using assms by metis

lemma the_comparison_from_a_wise_first_maker_to_generated_wisdom_and_love_requires_the_analogical_assignments:
  fixes philosopher :: "'mind"
    and oneMaker wise lovesWisdom :: "bool"
    and sees taught inspired full :: "'mind \<Rightarrow> bool"
  assumes creator: "oneMaker"
    and wisdom: "oneMaker \<longrightarrow> wise"
    and love: "wise \<longrightarrow> lovesWisdom"
    and trace: "sees philosopher"
    and untaught: "\<not> taught philosopher"
    and unaided: "\<not> inspired philosopher"
    and condition: "\<forall>p. full p \<longrightarrow> taught p \<or> inspired p"
  shows "(oneMaker \<and> wise \<and> lovesWisdom) \<and> (\<exists>p. sees p \<and> \<not> full p) \<and> \<not> (\<forall>p. sees p \<longrightarrow> wise \<longrightarrow> lovesWisdom \<longrightarrow> full p)"
proof -
 note limit = recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge[where observer=philosopher and seesVestige=sees and instructed=taught and inspired=inspired and sufficient=full, OF trace untaught unaided condition]
 show ?thesis using limit creator wisdom love by blast
qed

lemma the_mind_can_name_the_whole_rational_soul_or_what_is_highest_in_it_without_making_every_natural_power_the_whole_soul:
  fixes soul highest :: "'being"
    and wide strict :: "'sense"
    and denotes :: "'sense \<Rightarrow> 'being"
    and inheres :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes usage: "denotes wide = soul \<and> denotes strict = highest"
    and seat: "inheres highest soul"
    and proper: "highest \<noteq> soul"
  shows "(inheres (denotes strict) (denotes wide) \<and> denotes strict \<noteq> denotes wide) \<and> strict \<noteq> wide \<and> \<not> (\<forall>s. denotes s = soul)"
  using assms by metis

lemma self_recollection_understanding_and_love_can_disclose_an_image_through_the_capacity_for_the_maker_beyond_the_mere_presence_of_reflexive_acts:
  fixes fallen :: "'mind"
    and remembersSelf knowsSelf lovesSelf canRememberMaker canKnowMaker canLoveMaker capable participates image :: "'mind \<Rightarrow> bool"
  assumes reflexive: "remembersSelf fallen \<and> knowsSelf fallen \<and> lovesSelf fallen"
    and divineCapacity: "canRememberMaker fallen \<and> canKnowMaker fallen \<and> canLoveMaker fallen"
    and scope: "\<forall>p. canRememberMaker p \<longrightarrow> canKnowMaker p \<longrightarrow> canLoveMaker p \<longrightarrow> capable p"
    and loss: "\<not> participates fallen"
    and criterion: "\<forall>p. capable p \<longrightarrow> image p"
  shows "(remembersSelf fallen \<and> knowsSelf fallen \<and> lovesSelf fallen) \<and> (capable fallen \<and> image fallen) \<and> (\<exists>p. image p \<and> \<not> participates p)"
proof -
 have ability: "capable fallen" using divineCapacity scope by blast
 note retained = capacity_preserves_the_image_after_lost_participation[where fallen=fallen and capable=capable and participates=participates and image=image, OF ability loss criterion]
 show ?thesis using reflexive ability criterion retained by blast
qed

lemma the_power_to_discern_from_the_makers_works_leaves_open_whether_every_rational_observer_actually_did_so:
  fixes learner witness :: "'person"
    and work :: "'work"
    and wisdom :: "'perfection"
    and rational :: "'person \<Rightarrow> bool"
    and accessible :: "'person \<Rightarrow> 'work \<Rightarrow> bool"
    and manifests :: "'work \<Rightarrow> 'perfection \<Rightarrow> bool"
    and able actual :: "'person \<Rightarrow> 'perfection \<Rightarrow> bool"
  assumes persons: "rational learner \<and> rational witness"
    and access: "accessible learner work \<and> accessible witness work"
    and sign: "manifests work wisdom"
    and capacity: "\<forall>h w k. rational h \<longrightarrow> accessible h w \<longrightarrow> manifests w k \<longrightarrow> able h k"
    and cases: "actual witness wisdom \<and> \<not> actual learner wisdom"
  shows "(able learner wisdom \<and> able witness wisdom \<and> actual witness wisdom) \<and> \<not> (\<forall>h. able h wisdom \<longrightarrow> actual h wisdom) \<and> learner \<noteq> witness"
proof -
 note evidence = the_rational_observer_can_recognize_an_invisible_perfection_through_evidence_in_a_created_work[where effect=work and power=wisdom and rational=rational and accessible=accessible and manifests=manifests and canDiscern=able]
 show ?thesis using evidence persons access sign capacity cases by metis
qed

lemma generated_wisdom_and_the_love_of_that_wisdom_complete_the_personal_reading_only_with_the_extra_appropriations:
  fixes father son spirit :: "'person"
    and wisdomOf loveOf :: "'person \<Rightarrow> 'person"
    and generatedBy :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and loves :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and originOfLove :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes wisdom: "generatedBy (wisdomOf father) father"
    and affection: "loves father (wisdomOf father)"
    and comparison: "\<forall>x. loves x (wisdomOf x) \<longrightarrow> originOfLove (loveOf x) x (wisdomOf x)"
    and titles: "wisdomOf father = son \<and> loveOf father = spirit"
    and noGenerationOfSelf: "\<forall>x. \<not> generatedBy x x"
  shows "(generatedBy son father \<and> son \<noteq> father) \<and> (loves father son \<and> originOfLove spirit father son)"
  using assms by metis

lemma a_bodys_position_and_a_minds_delight_exemplify_the_same_respect_of_order_through_different_characteristics:
  fixes body soul :: "'being"
    and form order :: "'aspect"
    and figure art position delight :: "'feature"
    and exhibits :: "'being \<Rightarrow> 'feature \<Rightarrow> bool"
    and indicates :: "'feature \<Rightarrow> 'aspect"
    and displays :: "'being \<Rightarrow> 'aspect \<Rightarrow> bool"
  assumes instances: "exhibits body figure \<and> exhibits soul art \<and> exhibits body position \<and> exhibits soul delight"
    and assignments: "indicates figure = form \<and> indicates art = form \<and> indicates position = order \<and> indicates delight = order"
    and reading: "\<forall>x f. exhibits x f \<longrightarrow> displays x (indicates f)"
    and distinct: "position \<noteq> delight"
  shows "(displays body form \<and> displays soul form) \<and> (displays body order \<and> displays soul order) \<and> (\<exists>x y. x \<noteq> y \<and> indicates x = order \<and> indicates y = order)"
  using assms by metis

lemma the_three_faculties_belong_to_the_human_while_identifying_the_trinity_as_a_proper_part_of_god_contradicts_the_professed_identity:
  fixes human :: "'person"
    and memory understanding :: "'faculty"
    and belongs :: "'faculty \<Rightarrow> 'person"
    and god trinity :: "'reality"
    and properPart :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes faculties: "memory \<noteq> understanding \<and> belongs memory = human \<and> belongs understanding = human"
    and confession: "trinity = god"
    and proper: "\<forall>x y. properPart x y \<longrightarrow> x \<noteq> y"
  shows "(\<exists>x y. x \<noteq> y \<and> belongs x = human \<and> belongs y = human) \<and> (trinity = god \<and> \<not> properPart trinity god)"
  using assms by metis

lemma the_fathers_truth_is_worshipped_with_him_and_supplies_the_form_of_what_is_made_through_him:
  fixes father son :: "'person"
    and workItem :: "'creature"
    and fromFather made :: "'creature \<Rightarrow> bool"
    and through hasForm :: "'creature \<Rightarrow> 'person \<Rightarrow> bool"
    and like worshipWith :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes work: "made workItem"
    and creation: "\<forall>c. made c \<longrightarrow> fromFather c \<and> through c son"
    and exemplar: "\<forall>c. fromFather c \<longrightarrow> through c son \<longrightarrow> hasForm c son"
    and likeness: "like son father"
    and adoration: "\<forall>x. like x father \<longrightarrow> worshipWith x father"
  shows "worshipWith son father \<and> (\<forall>c. made c \<longrightarrow> hasForm c son) \<and> (\<exists>c. fromFather c \<and> hasForm c son)"
  using assms by metis

end
