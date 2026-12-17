theory Lombard_Rib_And_Immortality_Arguments
  imports Lombard_Image_Soul_And_Paradise_Arguments
begin

lemma a_common_ancestor_supplies_the_ground_of_the_duty_of_mutual_love:
  fixes ancestor :: "'person"
    and human :: "'person \<Rightarrow> bool"
    and descends owesLove :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes origin: "\<forall>p. human p \<longrightarrow> descends p ancestor"
    and kinship: "\<forall>x y p. descends x p \<longrightarrow> descends y p \<longrightarrow> owesLove x y"
  shows "\<forall>x y. human x \<longrightarrow> human y \<longrightarrow> owesLove x y"
  using assms by metis

lemma an_external_majority_of_material_would_displace_the_rib_as_principal_source:
  fixes rib exterior :: "'material"
    and added :: "bool"
    and more :: "'material \<Rightarrow> 'material \<Rightarrow> bool"
    and principal :: "'material \<Rightarrow> bool"
  assumes scripture: "principal rib"
    and greatness: "added \<longrightarrow> more exterior rib"
    and criterion: "\<forall>x y. more x y \<longrightarrow> \<not> principal y"
  shows "\<not> added"
  using assms by metis

lemma angelic_ministry_with_the_rib_does_not_make_the_angel_creator:
  fixes service :: "'act"
    and rib :: "'material"
    and uses :: "'act \<Rightarrow> 'material \<Rightarrow> bool"
    and fromNothing minister :: "'act \<Rightarrow> bool"
  assumes ribSupplied: "uses service rib"
    and creation: "\<forall>a. fromNothing a \<longrightarrow> (\<forall>material. \<not> uses a material)"
    and agency: "minister service"
  shows "minister service \<and> \<not> fromNothing service"
proof (rule conjI)
  show "minister service" by (rule agency)
  have used: "\<exists>m. uses service m" using ribSupplied by blast
  show "\<not> fromNothing service"
    by (rule seed_mediation_is_not_creation_from_nothing[where sign=service and uses=uses and createsFromNothing=fromNothing, OF used creation])
qed

lemma a_divinely_ordered_effect_can_exceed_the_course_fixed_in_created_causes:
  fixes formation :: "'effect"
    and ordered receptive seminal ordinary :: "'effect \<Rightarrow> bool"
  assumes decree: "ordered formation"
    and capacity: "receptive formation"
    and hidden: "\<not> seminal formation"
    and course: "\<forall>e. ordinary e \<longrightarrow> seminal e"
  shows "(ordered formation \<and> receptive formation) \<and> \<not> ordinary formation"
  using assms by metis

lemma derivation_of_the_body_does_not_entail_derivation_of_the_soul:
  fixes eve :: "'human"
    and derivedBody derivedSoul immediate :: "'human \<Rightarrow> bool"
  assumes rib: "derivedBody eve"
    and created: "immediate eve"
    and fresh: "\<forall>p. immediate p \<longrightarrow> \<not> derivedSoul p"
  shows "\<not> (\<forall>p. derivedBody p \<longrightarrow> derivedSoul p)"
  using assms by metis

lemma bodily_need_for_food_does_not_entail_the_postlapsarian_necessity_of_death:
  fixes innocent risen needsFood dies :: "'course \<Rightarrow> bool"
  assumes survival: "\<exists>c. innocent c \<and> \<not> dies c"
    and animal: "\<forall>c. innocent c \<longrightarrow> needsFood c"
    and spiritual: "\<forall>c. risen c \<longrightarrow> \<not> needsFood c"
  shows "(\<exists>c. needsFood c \<and> \<not> dies c) \<and> \<not> (\<exists>c. risen c \<and> needsFood c)"
  using assms by metis

lemma survival_without_the_tree_is_the_test_of_its_necessity:
  fixes uncommanded eats survives dies :: "'course \<Rightarrow> bool"
  assumes life: "\<forall>c. (\<not> dies c) \<longleftrightarrow> survives c"
  shows "(\<forall>c. uncommanded c \<longrightarrow> survives c \<longrightarrow> eats c) \<longleftrightarrow> \<not> (\<exists>c. uncommanded c \<and> \<not> dies c \<and> \<not> eats c)"
using life by blast

lemma preserving_health_for_a_time_is_distinct_from_perfecting_it_irrevocably:
  fixes first :: "'state"
    and nourished maintained canDie confirmed :: "'state \<Rightarrow> bool"
  assumes ordinary: "nourished first"
    and nutrition: "\<forall>s. nourished s \<longrightarrow> maintained s"
    and mutable: "canDie first"
    and confirmation: "\<forall>s. confirmed s \<longrightarrow> \<not> canDie s"
  shows "maintained first \<and> \<not> confirmed first"
  using assms by metis

lemma the_side_is_the_fitting_sign_when_rule_and_servitude_are_both_excluded:
  fixes head foot side selected :: "'part"
    and rule servitude :: "'part \<Rightarrow> bool"
  assumes alternatives: "selected = head \<or> selected = foot \<or> selected = side"
    and headSign: "rule head"
    and footSign: "servitude foot"
    and companion: "\<not> rule selected \<and> \<not> servitude selected"
  shows "selected = side"
  using assms by metis

lemma many_created_effects_can_have_one_principal_source_while_their_created_principles_remain_dependent:
  fixes grain fruit :: "'effect"
    and divine seed :: "'cause"
    and principal :: "'effect \<Rightarrow> 'cause"
    and priorTo :: "'cause \<Rightarrow> 'cause \<Rightarrow> bool"
  assumes different: "grain \<noteq> fruit"
    and single: "\<forall>e. principal e = divine"
    and dependent: "priorTo divine seed"
    and first: "\<forall>c. \<not> priorTo c divine"
  shows "(grain \<noteq> fruit \<and> principal grain = principal fruit) \<and> seed \<noteq> divine \<and> \<not> (\<forall>c. \<not> priorTo c seed)"
  using assms by metis

lemma redemption_and_cleansing_distinguish_the_two_signs_from_christs_side:
  fixes blood water :: "'sign"
    and redemption cleansing :: "'effect"
    and signifies :: "'sign \<Rightarrow> 'effect"
  assumes effects: "signifies blood = redemption \<and> signifies water = cleansing"
    and different: "redemption \<noteq> cleansing"
  shows "signifies blood \<noteq> signifies water \<and> blood \<noteq> water"
  using assms by metis

lemma the_opened_side_signifies_the_church_through_two_distinct_sacramental_effects:
  fixes christsSide :: "'source"
    and blood water :: "'sign"
    and redemption cleansing :: "'effect"
    and flowsFrom :: "'sign \<Rightarrow> 'source"
    and signifies :: "'sign \<Rightarrow> 'effect"
    and formsChurchThrough :: "'source \<Rightarrow> 'sign \<Rightarrow> bool"
  assumes oneSide: "flowsFrom blood = christsSide \<and> flowsFrom water = christsSide"
    and effects: "signifies blood = redemption \<and> signifies water = cleansing"
    and different: "redemption \<noteq> cleansing"
    and sacraments: "formsChurchThrough christsSide blood \<and> formsChurchThrough christsSide water"
  shows "flowsFrom blood = flowsFrom water \<and> blood \<noteq> water \<and> (\<exists>first second. first \<noteq> second \<and> formsChurchThrough christsSide first \<and> formsChurchThrough christsSide second \<and> signifies first \<noteq> signifies second)"
proof -
 have distinction: "signifies blood \<noteq> signifies water \<and> blood \<noteq> water"
   by (rule redemption_and_cleansing_distinguish_the_two_signs_from_christs_side[where blood=blood and water=water and redemption=redemption and cleansing=cleansing and signifies=signifies, OF effects different])
 show ?thesis using distinction oneSide sacraments by metis
qed

lemma the_first_couple_and_their_posterity_have_one_human_root_on_the_masters_reading_of_genesis:
  fixes adam eve :: "'person"
    and human :: "'person \<Rightarrow> bool"
    and lineage :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes first: "human adam"
    and self: "lineage adam adam"
    and rib: "lineage eve adam"
    and posterity: "\<forall>p. human p \<longrightarrow> p = adam \<or> p = eve \<or> lineage p adam \<or> lineage p eve"
    and through: "\<forall>p q r. lineage p q \<longrightarrow> lineage q r \<longrightarrow> lineage p r"
    and noPrior: "\<forall>q. lineage adam q \<longrightarrow> q = adam"
  shows "(\<forall>p. human p \<longrightarrow> lineage p adam) \<and> (\<forall>q. (\<forall>p. human p \<longrightarrow> lineage p q) \<longrightarrow> q = adam)"
  using assms by metis

lemma the_granted_principle_of_human_generation_does_not_make_either_adam_or_the_tempter_a_second_creator:
  fixes god adam tempter :: "'being"
    and human creature desiresRival :: "'being \<Rightarrow> bool"
    and lineage creates :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes humanRoot: "\<forall>b. human b \<longrightarrow> lineage b adam"
    and created: "creature adam \<and> creature tempter"
    and firstCause: "\<forall>b. creature b \<longrightarrow> creates god b"
    and noSelf: "\<forall>b. \<not> creates b b"
    and aspiration: "desiresRival tempter"
  shows "(\<forall>b. human b \<longrightarrow> lineage b adam) \<and> (creates god adam \<and> creates god tempter) \<and> (\<not> (\<forall>b. creature b \<longrightarrow> creates adam b)) \<and> (desiresRival tempter \<and> \<not> (\<forall>b. creature b \<longrightarrow> creates tempter b)) \<and> (adam \<noteq> god \<and> tempter \<noteq> god)"
  using assms by metis

lemma the_shared_lineage_of_the_first_couple_and_their_children_extends_the_duty_of_love_across_both_lines:
  fixes adam eve :: "'person"
    and human :: "'person \<Rightarrow> bool"
    and lineage :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and owesLove :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes first: "human adam"
    and self: "lineage adam adam"
    and rib: "lineage eve adam"
    and posterity: "\<forall>p. human p \<longrightarrow> p = adam \<or> p = eve \<or> lineage p adam \<or> lineage p eve"
    and through: "\<forall>p q r. lineage p q \<longrightarrow> lineage q r \<longrightarrow> lineage p r"
    and noPrior: "\<forall>q. lineage adam q \<longrightarrow> q = adam"
    and kinship: "\<forall>p q root. lineage p root \<longrightarrow> lineage q root \<longrightarrow> owesLove p q"
  shows "(\<forall>q. (\<forall>p. human p \<longrightarrow> lineage p q) \<longrightarrow> q = adam) \<and> (\<forall>p q. human p \<longrightarrow> human q \<longrightarrow> owesLove p q)"
proof -
 note family = the_first_couple_and_their_posterity_have_one_human_root_on_the_masters_reading_of_genesis[where adam=adam and eve=eve and human=human and lineage=lineage, OF first self rib posterity through noPrior]
 have root: "\<forall>p. human p \<longrightarrow> lineage p adam" using family by blast
 note obligation = a_common_ancestor_supplies_the_ground_of_the_duty_of_mutual_love[where ancestor=adam and human=human and descends=lineage and owesLove=owesLove, OF root kinship]
 show ?thesis using family obligation by blast
qed

lemma being_able_to_avoid_death_and_being_unable_to_die_under_an_obedience_condition_have_different_modal_force:
  fixes obedient dies :: "'course \<Rightarrow> bool"
  assumes openCase: "\<exists>x. obedient x"
  shows "((\<forall>x. obedient x \<longrightarrow> \<not> dies x) \<longrightarrow> (\<exists>x. obedient x \<and> \<not> dies x)) \<and> ((\<exists>x. obedient x \<and> \<not> dies x) \<longrightarrow> (\<exists>x. obedient x \<and> dies x) \<longrightarrow> ((\<exists>x y. obedient x \<and> \<not> dies x \<and> obedient y \<and> dies y \<and> x \<noteq> y) \<and> \<not> (\<forall>x. obedient x \<longrightarrow> \<not> dies x))) \<and> ((\<forall>x. obedient x \<longrightarrow> \<not> dies x) \<longrightarrow> \<not> (\<exists>x. obedient x \<and> dies x))"
  using assms by metis

lemma the_risen_christ_eating_to_show_his_flesh_does_not_restore_the_original_need_for_bodily_replenishment:
  fixes first risenChrist :: "'state"
    and innocent risen needsFood dies eats showsFlesh :: "'state \<Rightarrow> bool"
  assumes original: "innocent first \<and> \<not> dies first"
    and animal: "\<forall>x. innocent x \<longrightarrow> needsFood x"
    and finality: "\<forall>x. risen x \<longrightarrow> \<not> needsFood x"
    and resurrection: "risen risenChrist"
    and meal: "eats risenChrist"
    and manifest: "showsFlesh risenChrist"
  shows "(needsFood first \<and> \<not> dies first) \<and> (eats risenChrist \<and> showsFlesh risenChrist \<and> \<not> needsFood risenChrist) \<and> \<not> (\<forall>x. eats x \<longrightarrow> needsFood x)"
proof -
 have originalCase: "\<exists>x. innocent x \<and> \<not> dies x" using original by blast
 note classes = bodily_need_for_food_does_not_entail_the_postlapsarian_necessity_of_death[where innocent=innocent and risen=risen and needsFood=needsFood and dies=dies, OF originalCase animal finality]
 have noNeed: "\<not> needsFood risenChrist" using classes resurrection by blast
 show ?thesis using original animal meal manifest noNeed by blast
qed

lemma the_commanded_final_eating_in_bedes_account_marks_a_transition_which_ordinary_food_does_not_produce:
  fixes initial completed :: "'stage"
    and nourished maintained canDie confirmed needsFood commandedEating :: "'stage \<Rightarrow> bool"
  assumes ordinary: "nourished initial"
    and support: "\<forall>t. nourished t \<longrightarrow> maintained t"
    and exposure: "canDie initial"
    and irrevocable: "\<forall>t. confirmed t \<longrightarrow> \<not> canDie t"
    and prior: "needsFood initial"
    and command: "commandedEating completed"
    and completion: "\<forall>t. commandedEating t \<longrightarrow> confirmed t"
    and full: "\<forall>t. confirmed t \<longrightarrow> \<not> needsFood t"
  shows "(maintained initial \<and> needsFood initial \<and> \<not> confirmed initial) \<and> (confirmed completed \<and> \<not> needsFood completed \<and> \<not> canDie completed) \<and> initial \<noteq> completed"
proof -
 note original = preserving_health_for_a_time_is_distinct_from_perfecting_it_irrevocably[where first=initial and nourished=nourished and maintained=maintained and canDie=canDie and confirmed=confirmed, OF ordinary support exposure irrevocable]
 have last: "confirmed completed" using completion command by blast
 show ?thesis using original prior last full irrevocable by blast
qed

lemma augustines_appeal_to_elijah_discerns_an_extraordinary_power_of_nourishing_food_without_deducing_the_duration_of_the_trees_effect:
  fixes bread tree :: "'food"
    and bodily speciallyStrengthens :: "'food \<Rightarrow> bool"
    and ordinaryDuration actualDuration :: "'food \<Rightarrow> nat"
  assumes foods: "bodily bread \<and> bodily tree"
    and testimony: "actualDuration bread = 40"
    and usual: "ordinaryDuration bread < 40"
    and special: "\<forall>f. ordinaryDuration f < actualDuration f \<longrightarrow> speciallyStrengthens f"
    and treeCase: "speciallyStrengthens tree"
  shows "(bodily bread \<and> speciallyStrengthens bread \<and> actualDuration bread = 40) \<and> \<not> (\<forall>f. bodily f \<longrightarrow> actualDuration f \<le> ordinaryDuration f) \<and> (bodily tree \<and> speciallyStrengthens tree)"
proof -
 have longer: "ordinaryDuration bread < actualDuration bread" using testimony usual by simp
 have gift: "speciallyStrengthens bread" using special longer by blast
 have noBound: "\<not> actualDuration bread \<le> ordinaryDuration bread" using longer by simp
 show ?thesis using foods testimony treeCase gift noBound by blast
qed

lemma the_possibility_given_to_the_first_creation_and_the_determination_in_the_divine_counsel_quantify_over_different_courses:
  fixes actual alternative :: "'course"
    and admissible fixedByCounsel fromSide :: "'course \<Rightarrow> bool"
  assumes first: "admissible actual \<and> fromSide actual"
    and other: "admissible alternative \<and> \<not> fromSide alternative"
    and chosen: "fixedByCounsel actual"
    and determinate: "\<forall>h. fixedByCounsel h \<longrightarrow> fromSide h"
    and consistent: "\<forall>h. fixedByCounsel h \<longrightarrow> admissible h"
  shows "(\<exists>h. admissible h \<and> fromSide h) \<and> \<not> (\<forall>h. admissible h \<longrightarrow> fromSide h) \<and> (\<exists>h. fixedByCounsel h \<and> fromSide h) \<and> (\<forall>h. fixedByCounsel h \<longrightarrow> admissible h \<and> fromSide h) \<and> \<not> fixedByCounsel alternative"
  using assms by metis

lemma sustaining_the_nature_and_governing_it_to_an_extraordinary_sign_answer_different_questions_about_the_same_subject:
  fixes blossoming growth :: "'effect"
    and staff tree :: "'subject"
    and dependsOn :: "'effect \<Rightarrow> 'subject \<Rightarrow> bool"
    and subsists :: "'subject \<Rightarrow> bool"
    and ordered receptive seminal ordinary sign :: "'effect \<Rightarrow> bool"
  assumes objects: "dependsOn blossoming staff \<and> dependsOn growth tree"
    and sustaining: "\<forall>e b. dependsOn e b \<longrightarrow> subsists b"
    and decree: "ordered blossoming"
    and capacity: "receptive blossoming"
    and exceptional: "\<not> seminal blossoming"
    and course: "\<forall>e. ordinary e \<longrightarrow> seminal e"
    and natural: "ordinary growth"
    and meaning: "sign blossoming"
  shows "(subsists staff \<and> subsists tree) \<and> (sign blossoming \<and> ordered blossoming \<and> \<not> ordinary blossoming \<and> ordinary growth) \<and> \<not> (\<forall>e b. dependsOn e b \<longrightarrow> subsists b \<longrightarrow> ordinary e) \<and> blossoming \<noteq> growth"
proof -
 note limits = a_divinely_ordered_effect_can_exceed_the_course_fixed_in_created_causes[where formation=blossoming and ordered=ordered and receptive=receptive and seminal=seminal and ordinary=ordinary, OF decree capacity exceptional course]
 have holds: "subsists staff" "subsists tree" using objects sustaining by blast+
 show ?thesis using limits holds objects meaning natural by blast
qed

lemma the_causes_hidden_in_worldly_descent_and_the_hidden_cause_of_the_sign_of_grace_need_different_premises:
  fixes levi formation :: "'effect"
    and ordained naturallyRooted ordinary heraldsGrace hidden :: "'effect \<Rightarrow> bool"
  assumes example: "ordinary levi \<and> hidden levi"
    and createdCause: "\<forall>e. ordinary e \<longrightarrow> naturallyRooted e"
    and sign: "heraldsGrace formation \<and> hidden formation"
    and unusual: "\<not> naturallyRooted formation"
    and governed: "ordained formation"
  shows "(hidden levi \<and> naturallyRooted levi) \<and> (hidden formation \<and> heraldsGrace formation \<and> ordained formation \<and> \<not> ordinary formation) \<and> levi \<noteq> formation \<and> \<not> (\<forall>e. hidden e \<longrightarrow> naturallyRooted e)"
  using assms by metis

lemma a_farmer_can_serve_the_growth_of_a_tree_he_did_not_create_and_the_conditional_angelic_ministry_has_the_same_limit:
  fixes farming attendance :: "'activity"
    and seed rib :: "'material"
    and uses :: "'activity \<Rightarrow> 'material \<Rightarrow> bool"
    and fromNothing ministry :: "'activity \<Rightarrow> bool"
    and fulfilled :: "'activity \<Rightarrow> bool"
  assumes crop: "uses farming seed"
    and service: "ministry farming"
    and creator: "\<forall>a. fromNothing a \<longrightarrow> (\<forall>m. \<not> uses a m)"
    and possibleHelp: "fulfilled attendance \<longrightarrow> uses attendance rib \<and> ministry attendance"
  shows "(ministry farming \<and> \<not> fromNothing farming) \<and> (fulfilled attendance \<longrightarrow> ministry attendance \<and> \<not> fromNothing attendance) \<and> \<not> (\<forall>a. ministry a \<longrightarrow> fromNothing a)"
proof -
 note farmer = angelic_ministry_with_the_rib_does_not_make_the_angel_creator[where service=farming and rib=seed and uses=uses and fromNothing=fromNothing and minister=ministry, OF crop creator service]
 have angels: "fulfilled attendance \<longrightarrow> ministry attendance \<and> \<not> fromNothing attendance"
 proof
  assume present: "fulfilled attendance"
  have used: "uses attendance rib" and served: "ministry attendance" using present possibleHelp by blast+
  show "ministry attendance \<and> \<not> fromNothing attendance" by (rule angelic_ministry_with_the_rib_does_not_make_the_angel_creator[where service=attendance and rib=rib and uses=uses and fromNothing=fromNothing and minister=ministry, OF used creator served])
 qed
 show ?thesis using farmer angels by blast
qed

lemma creation_at_infusion_excludes_both_precreation_at_a_common_beginning_and_propagation_alongside_the_body:
  fixes child :: "'person"
    and beginning :: "nat"
    and formed infused created :: "'person \<Rightarrow> nat"
    and derivedBody derivedSoul immediate :: "'person \<Rightarrow> bool"
  assumes later: "beginning < formed child"
    and ordered: "\<forall>p. formed p \<le> infused p"
    and simultaneous: "\<forall>p. created p = infused p"
    and body: "derivedBody child"
    and source: "immediate child"
    and fresh: "\<forall>p. immediate p \<longrightarrow> \<not> derivedSoul p"
  shows "(created child = infused child \<and> formed child \<le> created child \<and> beginning < created child) \<and> \<not> (\<forall>p. created p = beginning) \<and> \<not> derivedSoul child \<and> \<not> (\<forall>p. derivedBody p \<longrightarrow> derivedSoul p)"
proof -
 have inf: "created child = infused child" using simultaneous by blast
 have ready: "formed child \<le> created child" using ordered inf by simp
 have after: "beginning < created child" using later ready by simp
 note distinct = derivation_of_the_body_does_not_entail_derivation_of_the_soul[where eve=child and derivedBody=derivedBody and derivedSoul=derivedSoul and immediate=immediate, OF body source fresh]
 have different: "created child \<noteq> beginning" using after by simp
 have notCommon: "\<not> (\<forall>p. created p = beginning)" using different by blast
 show ?thesis using inf ready after notCommon distinct source fresh by blast
qed

lemma the_distributive_word_in_the_psalm_applies_both_to_individual_creation_and_in_another_reading_to_different_gifts_in_one_body:
  fixes first second :: "'person"
    and soul :: "'person \<Rightarrow> 'soul"
    and gift :: "'person \<Rightarrow> 'gift"
    and createdIndividually :: "'soul \<Rightarrow> bool"
    and inOneBody :: "'person \<Rightarrow> bool"
  assumes persons: "first \<noteq> second"
    and individual: "\<forall>p. createdIndividually (soul p)"
    and ownSoul: "\<forall>p r. soul p = soul r \<longrightarrow> p = r"
    and membership: "inOneBody first \<and> inOneBody second"
    and distribution: "gift first \<noteq> gift second"
  shows "(createdIndividually (soul first) \<and> createdIndividually (soul second) \<and> soul first \<noteq> soul second) \<and> (inOneBody first \<and> inOneBody second \<and> gift first \<noteq> gift second) \<and> \<not> (\<forall>p r. inOneBody p \<longrightarrow> inOneBody r \<longrightarrow> gift p = gift r)"
  using assms by metis

lemma knowing_all_the_persons_together_does_not_require_that_their_souls_were_created_at_one_time:
  fixes older younger :: "'person"
    and formed :: "'person \<Rightarrow> nat"
    and knownTogether :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and knowsActs :: "'person \<Rightarrow> bool"
  assumes order: "formed older < formed younger"
    and allKnown: "\<forall>p r. knownTogether p r"
    and works: "\<forall>p. knowsActs p"
  shows "(knownTogether older younger \<and> knowsActs older \<and> knowsActs younger) \<and> older \<noteq> younger \<and> \<not> (\<forall>p r. knownTogether p r \<longrightarrow> formed p = formed r) \<and> \<not> (\<exists>moment. \<forall>p. formed p = moment)"
proof -
 have different: "formed older \<noteq> formed younger" using order by simp
 have persons: "older \<noteq> younger" using different by metis
 have known: "knownTogether older younger" using allKnown by blast
 have unequalTimes: "\<not> (\<forall>p r. knownTogether p r \<longrightarrow> formed p = formed r)" using known different by blast
 have notCommon: "\<not> (\<exists>moment. \<forall>p. formed p = moment)" using different by metis
 show ?thesis using known works persons unequalTimes notCommon by blast
qed

lemma divine_formation_of_the_child_and_the_fault_attributed_to_the_parents_action_have_distinct_objects:
  fixes parent child :: "'person"
    and adultery formation :: "'deed"
    and responsible :: "'person \<Rightarrow> 'deed \<Rightarrow> bool"
    and authorOfNature endorsesFault :: "'deed \<Rightarrow> bool"
    and blame :: "'person \<Rightarrow> bool"
  assumes parental: "responsible parent adultery"
    and childsOrigin: "\<not> responsible child adultery"
    and culpability: "\<forall>p. blame p \<longleftrightarrow> responsible p adultery"
    and forming: "authorOfNature formation"
    and distinction: "\<not> endorsesFault formation"
  shows "(blame parent \<and> \<not> blame child \<and> parent \<noteq> child) \<and> (authorOfNature formation \<and> \<not> endorsesFault formation) \<and> \<not> (\<forall>a. authorOfNature a \<longrightarrow> endorsesFault a)"
  using assms by metis

lemma the_amount_of_material_supplied_and_the_role_of_the_material_through_which_the_rest_is_assimilated_give_different_tests_of_principality:
  fixes rib outside :: "'material"
    and added :: "bool"
    and more via :: "'material \<Rightarrow> 'material \<Rightarrow> bool"
    and principal :: "'material \<Rightarrow> bool"
  assumes scripture: "principal rib"
    and proportion: "added \<longrightarrow> more outside rib"
    and through: "added \<longrightarrow> via outside rib"
  shows "((\<forall>x y. more x y \<longrightarrow> \<not> principal y) \<longrightarrow> \<not> added) \<and> (added \<longrightarrow> (more outside rib \<and> via outside rib \<and> principal rib) \<and> \<not> (\<forall>x y. more x y \<longrightarrow> \<not> principal y))"
proof -
 have quantity: "(\<forall>x y. more x y \<longrightarrow> \<not> principal y) \<longrightarrow> \<not> added"
 proof
   assume criterion: "\<forall>x y. more x y \<longrightarrow> \<not> principal y"
   show "\<not> added"
    by (rule an_external_majority_of_material_would_displace_the_rib_as_principal_source[where rib=rib and exterior=outside and added=added and more=more and principal=principal, OF scripture proportion criterion])
 qed
 show ?thesis using quantity scripture proportion through by blast
qed

lemma the_feeding_from_five_loaves_supplies_the_masters_analogy_while_the_identification_of_a_material_mechanism_needs_its_own_premise:
  fixes formation feeding :: "'event"
    and master commentator :: "'reading"
    and increase :: "'event \<Rightarrow> bool"
    and accepts :: "'reading \<Rightarrow> 'event \<Rightarrow> bool"
    and addsMatter :: "'reading \<Rightarrow> 'event \<Rightarrow> bool"
  assumes increases: "increase formation \<and> increase feeding"
    and agreements: "accepts master feeding \<and> accepts commentator feeding"
    and masterComparison: "\<forall>e. increase e \<longrightarrow> (e = formation \<or> e = feeding) \<longrightarrow> \<not> addsMatter master e"
    and possibleExplanation: "addsMatter commentator feeding"
  shows "(\<not> addsMatter master formation \<and> \<not> addsMatter master feeding) \<and> master \<noteq> commentator \<and> \<not> (\<forall>r s. accepts r feeding \<longrightarrow> accepts s feeding \<longrightarrow> (addsMatter r feeding \<longleftrightarrow> addsMatter s feeding))"
  using assms by metis

lemma an_uninterrupted_sleep_can_support_the_absence_of_pain_without_settling_which_account_of_the_removal_explains_it:
  fixes miracle natural :: "'account"
    and wakes feelsPain :: "bool"
    and attributesMiraculousRelief explainsPainlessRemoval :: "'account \<Rightarrow> bool"
  assumes rest: "\<not> wakes"
    and sign: "feelsPain \<longrightarrow> wakes"
    and mastersReply: "attributesMiraculousRelief miracle \<and> explainsPainlessRemoval miracle"
    and other: "\<not> attributesMiraculousRelief natural \<and> explainsPainlessRemoval natural"
  shows "\<not> feelsPain \<and> miracle \<noteq> natural \<and> \<not> (\<forall>r. explainsPainlessRemoval r \<longrightarrow> attributesMiraculousRelief r) \<and> \<not> (\<forall>r. explainsPainlessRemoval r \<longrightarrow> \<not> attributesMiraculousRelief r)"
  using assms by metis

end
