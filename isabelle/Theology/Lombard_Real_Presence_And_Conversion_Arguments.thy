theory Lombard_Real_Presence_And_Conversion_Arguments
  imports Lombard_Eucharistic_Signs_And_Participation_Arguments
begin

lemma unique_visible_human_location_is_consistent_with_presence_under_another_appearance:
  fixes heaven altar :: "'place"
    and visibleHuman sacramental :: "'place \<Rightarrow> bool"
  assumes distinct: "altar \<noteq> heaven"
    and localization: "\<forall>p. visibleHuman p \<longrightarrow> p = heaven"
    and hidden: "sacramental altar"
  shows "\<not> visibleHuman altar \<and> \<not> (\<forall>p. sacramental p \<longrightarrow> visibleHuman p)"
  using assms by metis

lemma a_sign_can_take_its_objects_name_without_becoming_a_second_visible_body:
  fixes species body :: "'reality"
    and designation :: "'reality \<Rightarrow> 'name"
    and pointsTo :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes different: "species \<noteq> body"
    and sign: "pointsTo species body"
    and trope: "\<forall>x y. pointsTo x y \<longrightarrow> designation x = designation y"
  shows "designation species = designation body \<and> species \<noteq> body"
  using assms by metis

lemma a_divine_act_beyond_the_ordinary_order_refutes_an_ordinary_limit_on_divine_power:
  fixes conception :: "'event"
    and divinelyEffected ordinary :: "'event \<Rightarrow> bool"
  assumes agency: "divinelyEffected conception"
    and exception: "\<not> ordinary conception"
  shows "\<not> (\<forall>x. divinelyEffected x \<longrightarrow> ordinary x)"
  using assms by metis

lemma the_enduring_appearance_after_consecration_does_not_make_bread_and_body_contemporaneous_substances:
  fixes before after :: "'stage"
    and breadSubstance breadAppearance bodyPresent :: "'stage \<Rightarrow> bool"
  assumes original: "breadSubstance before"
    and appearance: "breadAppearance after"
    and conversion: "bodyPresent after"
    and exclusion: "\<forall>t. bodyPresent t \<longrightarrow> \<not> breadSubstance t"
  shows "breadSubstance before \<and> \<not> (\<forall>t. breadAppearance t \<longrightarrow> breadSubstance t)"
  using assms by metis

lemma a_formation_of_christs_body_at_every_consecration_does_not_follow_from_the_change_of_bread:
  fixes consecration :: "'rite"
    and converts alreadyFormed newlyForms :: "'rite \<Rightarrow> bool"
  assumes change: "converts consecration"
    and incarnation: "alreadyFormed consecration"
    and newFormation: "\<forall>r. newlyForms r \<longrightarrow> \<not> alreadyFormed r"
  shows "converts consecration \<and> \<not> newlyForms consecration"
  using assms by metis

lemma two_distinct_species_do_not_double_the_person_present:
  fixes bread wine :: "'species"
    and christ :: "'person"
    and present :: "'species \<Rightarrow> 'person"
  assumes distinct: "bread \<noteq> wine"
    and first: "present bread = christ"
    and second: "present wine = christ"
  shows "\<not> (\<forall>x y. present x = present y \<longrightarrow> x = y)"
proof -
  have shared: "bread \<noteq> wine \<and> present bread = present wine"
    by (rule two_species_refer_to_the_same_present_christ[where bread=bread and wine=wine and christ=christ and present=present, OF distinct first second])
  show ?thesis using shared by blast
qed

lemma the_duty_to_mix_water_with_wine_is_distinct_from_nullity_after_an_ignorant_omission:
  fixes omission :: "'case"
    and valid mixed required :: "'case \<Rightarrow> bool"
  assumes report: "valid omission"
    and missing: "\<not> mixed omission"
    and duty: "required omission"
  shows "required omission \<and> \<not> (\<forall>c. valid c \<longrightarrow> mixed c)"
  using assms by metis

lemma the_number_of_consecrations_at_distinct_places_does_not_count_distinct_bodies:
  fixes first second :: "'place"
    and bodyAt :: "'place \<Rightarrow> 'body"
    and oneBody :: "'body"
  assumes sites: "first \<noteq> second"
    and firstAltar: "bodyAt first = oneBody"
    and secondAltar: "bodyAt second = oneBody"
  shows "\<exists>x y. x \<noteq> y \<and> bodyAt x = bodyAt y"
  using assms by metis

lemma changing_from_passibility_to_impassibility_does_not_increase_sacramental_efficacy:
  fixes supper later :: "'stage"
    and passible :: "'stage \<Rightarrow> bool"
    and efficacy :: "'stage \<Rightarrow> nat"
  assumes thenPassible: "passible supper"
    and nowImpassible: "\<not> passible later"
    and samePower: "efficacy supper = efficacy later"
  shows "supper \<noteq> later \<and> \<not> (efficacy supper < efficacy later)"
  using assms by auto

lemma the_power_to_create_supports_the_possibility_of_conversion_under_ambroses_comparison:
  fixes create convert :: "'work"
    and noHarder :: "'work \<Rightarrow> 'work \<Rightarrow> bool"
    and powerOfWord :: "'work \<Rightarrow> bool"
  assumes creative: "powerOfWord create"
    and comparison: "noHarder convert create"
    and power: "\<forall>x y. noHarder x y \<longrightarrow> powerOfWord y \<longrightarrow> powerOfWord x"
  shows "powerOfWord convert \<and> \<not> (powerOfWord create \<and> \<not> powerOfWord convert)"
  using assms by metis

lemma the_unseen_body_can_intervene_between_the_visible_sign_and_ecclesial_unity:
  fixes species body unity :: "'reality"
    and pointsTo :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and seen :: "'reality \<Rightarrow> bool"
  assumes indicates: "pointsTo species body"
    and ecclesial: "pointsTo body unity"
    and appearance: "seen species"
    and hidden: "\<not> seen body"
  shows "(\<exists>r. pointsTo species r \<and> pointsTo r unity) \<and> species \<noteq> body \<and> \<not> (\<forall>x y. seen x \<longrightarrow> pointsTo x y \<longrightarrow> seen y)"
proof
  show "\<exists>r. pointsTo species r \<and> pointsTo r unity"
    by (rule the_body_can_be_a_reality_of_one_sign_and_itself_a_sign_of_unity[where body=body, OF indicates ecclesial])
  show "species \<noteq> body \<and> \<not> (\<forall>x y. seen x \<longrightarrow> pointsTo x y \<longrightarrow> seen y)"
    using appearance hidden indicates by blast
qed

lemma the_visibility_of_the_species_leaves_the_eucharistic_reality_an_unseen_object_of_faith:
  fixes species body :: "'object"
    and seen believed demonstrated faithCanMerit :: "'object \<Rightarrow> bool"
    and grounds :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes appearance: "seen species"
    and hidden: "\<not> seen body"
    and institution: "grounds species body"
    and response: "\<forall>x y. seen x \<longrightarrow> grounds x y \<longrightarrow> believed y"
    and experience: "\<forall>x. demonstrated x \<longrightarrow> seen x"
    and rule: "\<forall>x. demonstrated x \<longrightarrow> \<not> faithCanMerit x"
  shows "(believed body \<and> \<not> seen body) \<and> species \<noteq> body \<and> \<not> demonstrated body \<and> (\<forall>x. faithCanMerit x \<longrightarrow> \<not> demonstrated x)"
  using seeing_a_sign_can_support_belief_in_something_the_senses_do_not_reach[where sign=species and mystery=body and visible=seen and believed=believed and grounds=grounds, OF appearance hidden institution response] experience rule by blast

lemma the_dipped_morsel_given_to_judas_does_not_supply_the_proposed_sacramental_precedent:
  fixes supper morsel :: "'occasion"
    and judasReceivesBody servedDipped :: "'occasion \<Rightarrow> bool"
  assumes withOthers: "judasReceivesBody supper"
    and dipped: "servedDipped morsel"
    and onlyBread: "\<not> judasReceivesBody morsel"
  shows "supper \<noteq> morsel \<and> (\<exists>x. servedDipped x \<and> \<not> judasReceivesBody x) \<and> \<not> (\<forall>x. servedDipped x \<longrightarrow> judasReceivesBody x)"
  using assms by metis

lemma what_was_bread_can_be_called_the_body_after_conversion_without_predicating_body_of_remaining_bread:
  fixes gift :: "'subject"
    and before after :: "'time"
    and isBread isBody :: "'subject \<Rightarrow> 'time \<Rightarrow> bool"
  assumes breadBefore: "isBread gift before"
    and bodyAfter: "isBody gift after"
    and ceases: "\<not> isBread gift after"
  shows "(\<exists>x. isBread x before \<and> isBody x after) \<and> \<not> (\<forall>x. isBody x after \<longrightarrow> isBread x after) \<and> before \<noteq> after"
  using assms by metis

lemma conversion_toward_an_already_formed_body_differs_from_supplying_new_material_for_its_formation:
  fixes conception consecration :: "'event"
    and formsBody convertsGift :: "'event \<Rightarrow> bool"
  assumes first: "formsBody conception"
    and now: "convertsGift consecration"
    and alreadyFormed: "\<not> formsBody consecration"
  shows "conception \<noteq> consecration \<and> \<not> (\<forall>e. convertsGift e \<longrightarrow> formsBody e)"
  using assms by metis

lemma visible_preparation_by_a_human_minister_does_not_alone_supply_the_invisible_consecrating_agency:
  fixes offering :: "'gift"
    and visiblyPrepared sanctified spiritWorks :: "'gift \<Rightarrow> bool"
  assumes preparation: "visiblyPrepared offering"
    and required: "\<forall>g. sanctified g \<longrightarrow> spiritWorks g"
  shows "visiblyPrepared offering \<and> (\<not> spiritWorks offering \<longrightarrow> \<not> sanctified offering)"
  using assms by metis

lemma replacement_and_coexistence_accounts_differ_on_whether_bread_remains_even_when_the_place_and_appearance_agree:
  fixes replacement coexistence :: "'account"
    and sameAppearance bodyHere breadHere :: "'account \<Rightarrow> bool"
  assumes appearance: "sameAppearance replacement \<and> sameAppearance coexistence"
    and presence: "bodyHere replacement \<and> bodyHere coexistence"
    and removed: "\<not> breadHere replacement"
    and retained: "breadHere coexistence"
  shows "replacement \<noteq> coexistence \<and> \<not> (\<forall>a. sameAppearance a \<longrightarrow> bodyHere a \<longrightarrow> breadHere a) \<and> \<not> (\<forall>a. sameAppearance a \<longrightarrow> bodyHere a \<longrightarrow> \<not> breadHere a)"
  using assms by metis

lemma the_body_taken_from_the_virgin_and_the_body_named_as_food_share_one_referent_on_the_ambrosian_reading:
  fixes bornOfVirgin offeredAsFood risen :: "'body"
    and sameChrist :: "'body \<Rightarrow> bool"
  assumes nativity: "sameChrist bornOfVirgin"
    and gift: "sameChrist offeredAsFood"
    and paschal: "sameChrist risen"
    and personalIdentity: "\<forall>a b. sameChrist a \<longrightarrow> sameChrist b \<longrightarrow> a = b"
  shows "offeredAsFood = bornOfVirgin \<and> offeredAsFood = risen"
  using assms by metis

lemma one_mode_of_sacramental_presentation_can_avoid_both_the_sight_occasioning_revulsion_and_the_occasion_for_ridicule:
  fixes sacramental :: "'mode"
    and showsRawFlesh visiblyAppearsToDrinkBlood groundsRevulsion groundsTaunt :: "'mode \<Rightarrow> bool"
  assumes concealment: "\<not> showsRawFlesh sacramental"
    and appearance: "\<not> visiblyAppearsToDrinkBlood sacramental"
    and sight: "\<forall>m. groundsRevulsion m \<longrightarrow> showsRawFlesh m"
    and charge: "\<forall>m. groundsTaunt m \<longrightarrow> visiblyAppearsToDrinkBlood m"
  shows "\<not> groundsRevulsion sacramental \<and> \<not> groundsTaunt sacramental"
  using assms by metis

lemma both_kinds_can_protect_body_and_soul_although_their_visible_significance_is_distinguished:
  fixes breadKind wineKind :: "'kind"
    and body soul :: "'part"
    and signifies protects :: "'kind \<Rightarrow> 'part \<Rightarrow> bool"
    and receivesWhole :: "'kind \<Rightarrow> bool"
  assumes firstSign: "signifies breadKind body"
    and secondSign: "signifies wineKind soul"
    and underBread: "receivesWhole breadKind"
    and underWine: "receivesWhole wineKind"
    and wholeEfficacy: "\<forall>k. receivesWhole k \<longrightarrow> protects k body \<and> protects k soul"
  shows "(signifies breadKind body \<and> signifies wineKind soul) \<and> (protects breadKind body \<and> protects breadKind soul) \<and> (protects wineKind body \<and> protects wineKind soul)"
  using assms by metis

lemma two_different_consecrated_species_do_not_repeat_the_blessing_of_one_and_the_same_species:
  fixes overBread overWine :: "'blessing"
    and kind :: "'blessing \<Rightarrow> 'kind"
    and bread wine :: "'kind"
  assumes first: "kind overBread = bread"
    and second: "kind overWine = wine"
    and distinct: "bread \<noteq> wine"
  shows "kind overBread \<noteq> kind overWine \<and> overBread \<noteq> overWine"
  using assms by metis

lemma unequal_quantities_of_the_species_can_be_received_while_the_whole_body_remains_one_for_both_recipients:
  fixes first second :: "'recipient"
    and portion :: "'recipient \<Rightarrow> nat"
    and receivedBody :: "'recipient \<Rightarrow> 'body"
    and christ :: "'body"
  assumes quantities: "portion first \<noteq> portion second"
    and firstWhole: "receivedBody first = christ"
    and secondWhole: "receivedBody second = christ"
  shows "receivedBody first = receivedBody second \<and> \<not> (\<forall>p q. receivedBody p = receivedBody q \<longrightarrow> portion p = portion q)"
  using assms by metis

lemma the_unmixed_wine_can_signify_the_blood_without_displaying_the_distinct_sign_of_the_people_joined_to_christ:
  fixes wineAlone mixedCup :: "'cup"
    and wine water signsBlood signifiesPeopleJoined :: "'cup \<Rightarrow> bool"
  assumes one: "wine wineAlone"
    and noWater: "\<not> water wineAlone"
    and both: "wine mixedCup \<and> water mixedCup"
    and blood: "\<forall>c. wine c \<longrightarrow> signsBlood c"
    and unionSign: "\<forall>c. signifiesPeopleJoined c \<longleftrightarrow> wine c \<and> water c"
  shows "(signsBlood wineAlone \<and> \<not> signifiesPeopleJoined wineAlone) \<and> signifiesPeopleJoined mixedCup"
  using assms by metis

lemma the_reported_exception_for_an_ignorant_omission_of_water_does_not_make_water_alone_sufficient:
  fixes accidentalWineOnly waterOnly :: "'case"
    and valid mixed required containsWine :: "'case \<Rightarrow> bool"
  assumes report: "valid accidentalWineOnly"
    and missing: "\<not> mixed accidentalWineOnly"
    and duty: "required accidentalWineOnly"
    and wineRequirement: "\<forall>c. valid c \<longrightarrow> containsWine c"
    and noWine: "\<not> containsWine waterOnly"
  shows "(required accidentalWineOnly \<and> \<not> (\<forall>c. valid c \<longrightarrow> mixed c)) \<and> \<not> valid waterOnly"
proof (rule conjI)
  show "required accidentalWineOnly \<and> \<not> (\<forall>c. valid c \<longrightarrow> mixed c)" by (rule the_duty_to_mix_water_with_wine_is_distinct_from_nullity_after_an_ignorant_omission[where omission=accidentalWineOnly and valid=valid and mixed=mixed and required=required, OF report missing duty])
  show "\<not> valid waterOnly" using wineRequirement noWine by blast
qed

lemma instruction_removes_the_specific_excuse_from_ignorance_while_leaving_the_question_of_validity_distinct:
  fixes earlier informed :: "'minister"
    and knowsRule ignorantlyOmits mayClaimIgnorance :: "'minister \<Rightarrow> bool"
  assumes ignorance: "ignorantlyOmits earlier"
    and leniency: "\<forall>p. ignorantlyOmits p \<longrightarrow> mayClaimIgnorance p"
    and instruction: "knowsRule informed"
    and excludes: "\<forall>p. knowsRule p \<longrightarrow> \<not> mayClaimIgnorance p"
  shows "mayClaimIgnorance earlier \<and> \<not> mayClaimIgnorance informed \<and> earlier \<noteq> informed"
  using assms by metis

lemma the_reality_of_the_eucharistic_body_under_a_visible_species_does_not_require_its_own_form_to_appear:
  fixes sacrifice :: "'offering"
    and species body :: "'reality"
    and constitutes realIn :: "'reality \<Rightarrow> 'offering \<Rightarrow> bool"
    and seen :: "'reality \<Rightarrow> bool"
  assumes elements: "constitutes species sacrifice \<and> constitutes body sacrifice"
    and maxim: "\<forall>x s. constitutes x s \<longrightarrow> realIn x s"
    and appearance: "seen species \<and> \<not> seen body"
  shows "(realIn species sacrifice \<and> realIn body sacrifice) \<and> species \<noteq> body \<and> \<not> (\<forall>x. realIn x sacrifice \<longrightarrow> seen x)"
proof -
 have two: "(realIn species sacrifice \<and> realIn body sacrifice) \<and> species \<noteq> body \<and> \<not> (\<forall>x y. realIn x sacrifice \<longrightarrow> realIn y sacrifice \<longrightarrow> x = y)"
  by (rule the_reality_of_two_distinguishable_constituents_can_be_affirmed_of_one_subject[where subject=sacrifice and first=species and second=body and constitutes=constitutes and realIn=realIn and mark=seen, OF elements maxim appearance])
 show ?thesis using two appearance by blast
qed

lemma the_institution_supplies_the_claim_of_actual_presence_distinct_from_ambroses_argument_for_its_possibility:
  fixes create convert :: "'work"
    and given body :: "'gift"
    and noHarder :: "'work \<Rightarrow> 'work \<Rightarrow> bool"
    and powerOfWord :: "'work \<Rightarrow> bool"
    and namedByChrist presentAs :: "'gift \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes creation: "powerOfWord create"
    and comparison: "noHarder convert create"
    and power: "\<forall>x y. noHarder x y \<longrightarrow> powerOfWord y \<longrightarrow> powerOfWord x"
    and institution: "namedByChrist given body"
    and veracity: "\<forall>x y. namedByChrist x y \<longrightarrow> presentAs x y"
  shows "(powerOfWord convert \<and> presentAs given body) \<and> \<not> (powerOfWord create \<and> \<not> powerOfWord convert)"
proof -
 note possible = the_power_to_create_supports_the_possibility_of_conversion_under_ambroses_comparison[where create=create and convert=convert and noHarder=noHarder and powerOfWord=powerOfWord, OF creation comparison power]
 show ?thesis using possible institution veracity by blast
qed

lemma the_amen_of_the_recipient_calls_for_interior_assent_to_the_changed_designation_after_blessing:
  fixes before after :: "'stage"
    and priorWord laterWord :: "'claim"
    and names :: "'stage \<Rightarrow> 'claim"
    and saysAmen interiorAssent faithfulResponse :: "'claim \<Rightarrow> bool"
  assumes former: "names before = priorWord"
    and latter: "names after = laterWord"
    and different: "priorWord \<noteq> laterWord"
    and response: "saysAmen laterWord"
    and profession: "\<forall>q. faithfulResponse q \<longleftrightarrow> saysAmen q \<and> interiorAssent q"
  shows "names before \<noteq> names after \<and> saysAmen laterWord \<and> (faithfulResponse laterWord \<longleftrightarrow> interiorAssent laterWord)"
  using assms by metis

lemma the_honoring_of_an_unseen_reality_under_a_visible_sign_requires_a_further_premise_to_identify_it_as_the_body:
  fixes sign body other :: "'object"
    and visible invisible honored :: "'object \<Rightarrow> bool"
    and pointsTo :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes species: "visible sign"
    and referent: "pointsTo sign body \<and> invisible body"
    and general: "\<forall>x y. visible x \<longrightarrow> pointsTo x y \<longrightarrow> invisible y \<longrightarrow> honored y"
    and another: "invisible other \<and> \<not> pointsTo sign other"
  shows "(honored body \<and> pointsTo sign body) \<and> \<not> (\<forall>y. invisible y \<longrightarrow> pointsTo sign y)"
  using assms by blast

lemma the_interior_truth_and_the_outward_figure_of_one_eucharistic_action_can_coexist_on_radbertuss_account:
  fixes celebration :: "'rite"
    and outwardFigure bodyBySpirit figure trueGift :: "'rite \<Rightarrow> bool"
  assumes outward: "outwardFigure celebration"
    and consecration: "bodyBySpirit celebration"
    and figureRule: "\<forall>x. outwardFigure x \<longrightarrow> figure x"
    and truthRule: "\<forall>x. bodyBySpirit x \<longrightarrow> trueGift x"
  shows "(figure celebration \<and> trueGift celebration) \<and> \<not> (\<forall>x. figure x \<longrightarrow> \<not> trueGift x)"
  using assms by blast

lemma the_continuity_of_appearance_taste_and_weight_excludes_formal_change_in_the_specified_sense_without_deciding_every_alternative:
  fixes actual formal substantial other :: "'mode"
    and sameSensible :: "'mode \<Rightarrow> bool"
  assumes continuity: "sameSensible actual"
    and formalChange: "\<not> sameSensible formal"
    and remaining: "actual = formal \<or> actual = substantial \<or> actual = other"
  shows "actual \<noteq> formal \<and> (actual = substantial \<or> actual = other) \<and> (actual \<noteq> other \<longrightarrow> actual = substantial)"
  using assms by blast

lemma the_invisible_priest_can_effect_a_change_in_the_visible_gift_without_being_what_is_seen:
  fixes priest gift :: "'entity"
    and hidden seen changed :: "'entity \<Rightarrow> bool"
    and effectsChange :: "'entity \<Rightarrow> 'entity \<Rightarrow> bool"
  assumes author: "hidden priest"
    and species: "seen gift"
    and agency: "effectsChange priest gift"
    and efficacy: "\<forall>x y. effectsChange x y \<longrightarrow> changed y"
    and visibility: "\<forall>x. hidden x \<longrightarrow> \<not> seen x"
  shows "(changed gift \<and> \<not> seen priest \<and> priest \<noteq> gift) \<and> \<not> (\<forall>x y. effectsChange x y \<longrightarrow> seen x)"
  using assms by blast

lemma the_visible_minister_and_the_unseen_angels_belong_to_one_celebration_without_becoming_one_minister:
  fixes priest angel :: "'minister"
    and celebration :: "'rite"
    and perceived :: "'minister \<Rightarrow> bool"
    and speaksAt attends :: "'minister \<Rightarrow> 'rite \<Rightarrow> bool"
  assumes priestly: "speaksAt priest celebration"
    and eachSpeaker: "\<forall>x s. speaksAt x s \<longrightarrow> attends x s"
    and choir: "attends angel celebration"
    and seen: "perceived priest"
    and unseen: "\<not> perceived angel"
  shows "(attends priest celebration \<and> attends angel celebration \<and> priest \<noteq> angel) \<and> \<not> (\<forall>x. attends x celebration \<longrightarrow> perceived x)"
  using assms by metis

lemma gregorys_incorruptible_living_victim_excludes_a_new_bodily_death_in_the_rite:
  fixes passion ritual :: "'occasion"
    and physicallyDies sacramentallyOffered risen :: "'occasion \<Rightarrow> bool"
  assumes historical: "physicallyDies passion"
    and romans: "\<forall>t. risen t \<longrightarrow> \<not> physicallyDies t"
    and now: "risen ritual"
    and offering: "sacramentallyOffered ritual"
  shows "(sacramentallyOffered ritual \<and> \<not> physicallyDies ritual) \<and> passion \<noteq> ritual \<and> \<not> (\<forall>t. sacramentallyOffered t \<longrightarrow> physicallyDies t)"
  using assms by metis

lemma the_offering_seen_at_the_altar_does_not_require_the_body_to_leave_its_heavenly_location:
  fixes heaven altar :: "'place"
    and visibleHuman sacramental speciesSeen remainsThere :: "'place \<Rightarrow> bool"
  assumes distinct: "altar \<noteq> heaven"
    and localization: "\<forall>p. visibleHuman p \<longrightarrow> p = heaven"
    and hidden: "sacramental altar"
    and perception: "speciesSeen altar"
    and continued: "remainsThere heaven"
  shows "(speciesSeen altar \<and> sacramental altar \<and> \<not> visibleHuman altar) \<and> remainsThere heaven \<and> \<not> (\<forall>p. speciesSeen p \<longrightarrow> visibleHuman p)"
proof -
 note limits = unique_visible_human_location_is_consistent_with_presence_under_another_appearance[where heaven=heaven and altar=altar and visibleHuman=visibleHuman and sacramental=sacramental, OF distinct localization hidden]
 show ?thesis using limits perception hidden continued by blast
qed

lemma the_ecclesial_reading_of_the_heavenly_altar_distinguishes_present_union_by_faith_from_future_union_by_vision:
  fixes present future :: "'stage"
    and joinedByFaith joinedInVision joined :: "'stage \<Rightarrow> bool"
  assumes pilgrimage: "joinedByFaith present"
    and unseen: "\<not> joinedInVision present"
    and hope: "joinedInVision future"
    and faithJoins: "\<forall>t. joinedByFaith t \<longrightarrow> joined t"
    and visionJoins: "\<forall>t. joinedInVision t \<longrightarrow> joined t"
  shows "(joined present \<and> joined future \<and> present \<noteq> future) \<and> \<not> (\<forall>t. joined t \<longrightarrow> joinedInVision t)"
  using assms by metis

lemma the_unsettled_mode_of_the_eucharistic_change_does_not_suspend_assent_or_make_every_proposed_mode_possible:
  fixes actual formal substantial other :: "'mode"
    and sameSensible :: "'mode \<Rightarrow> bool"
    and assentsToChange determinesAll :: "bool"
  assumes faith: "assentsToChange"
    and limit: "\<not> determinesAll"
    and continuity: "sameSensible actual"
    and formalChange: "\<not> sameSensible formal"
    and alternatives: "actual = formal \<or> actual = substantial \<or> actual = other"
  shows "(assentsToChange \<and> \<not> determinesAll \<and> actual \<noteq> formal) \<and> (actual = substantial \<or> actual = other) \<and> \<not> (assentsToChange \<longrightarrow> determinesAll)"
proof -
 note earlier = the_continuity_of_appearance_taste_and_weight_excludes_formal_change_in_the_specified_sense_without_deciding_every_alternative[where actual=actual and formal=formal and substantial=substantial and other=other and sameSensible=sameSensible, OF continuity formalChange alternatives]
 show ?thesis using earlier faith limit by blast
qed

lemma ambrosiasters_whole_person_argument_explains_the_double_benefit_of_the_chalice_before_distinguishing_the_two_significations:
  fixes breadKind cupKind :: "'kind"
    and bodyPart soulPart :: "'part"
    and signifies protects :: "'kind \<Rightarrow> 'part \<Rightarrow> bool"
    and receivesWhole :: "'kind \<Rightarrow> bool"
    and redeemsWhole :: "bool"
  assumes breadSign: "signifies breadKind bodyPart"
    and cupSign: "signifies cupKind soulPart"
    and underBread: "receivesWhole breadKind"
    and underCup: "receivesWhole cupKind"
    and redemption: "redeemsWhole"
    and universalScope: "redeemsWhole \<longrightarrow> (\<forall>k. receivesWhole k \<longrightarrow> protects k bodyPart \<and> protects k soulPart)"
    and distinctParts: "bodyPart \<noteq> soulPart"
  shows "(signifies cupKind soulPart \<and> protects cupKind bodyPart \<and> protects cupKind soulPart) \<and> (signifies breadKind bodyPart \<and> protects breadKind bodyPart \<and> protects breadKind soulPart) \<and> \<not> (\<forall>k p q. signifies k p \<longrightarrow> protects k q \<longrightarrow> q = p)"
proof -
 have effect: "\<forall>k. receivesWhole k \<longrightarrow> protects k bodyPart \<and> protects k soulPart" using universalScope redemption by blast
 note scope = both_kinds_can_protect_body_and_soul_although_their_visible_significance_is_distinguished[where breadKind=breadKind and wineKind=cupKind and body=bodyPart and soul=soulPart and signifies=signifies and protects=protects and receivesWhole=receivesWhole, OF breadSign cupSign underBread underCup effect]
 show ?thesis using scope distinctParts by blast
qed

lemma the_earlier_mosaic_sign_can_testify_to_the_later_gift_without_being_the_same_rite_as_its_fulfillment:
  fixes older later :: "'rite"
    and lifeGift :: "'good"
    and figures attests :: "'rite \<Rightarrow> 'good \<Rightarrow> bool"
    and alreadyManifests :: "'rite \<Rightarrow> 'good \<Rightarrow> bool"
    and forbidsTakingBlood :: "'rite \<Rightarrow> bool"
  assumes leviticus: "figures older lifeGift"
    and appears: "alreadyManifests later lifeGift"
    and earlier: "\<not> alreadyManifests older lifeGift"
    and testimony: "\<forall>r x. figures r x \<longrightarrow> attests r x"
    and manifestation: "\<forall>r x. alreadyManifests r x \<longrightarrow> attests r x"
    and discipline: "forbidsTakingBlood older"
  shows "(older \<noteq> later \<and> forbidsTakingBlood older) \<and> (attests older lifeGift \<and> attests later lifeGift) \<and> \<not> (\<forall>r s x. attests r x \<longrightarrow> attests s x \<longrightarrow> r = s)"
  using assms by metis

lemma the_manna_comparison_concerns_sufficiency_after_distribution_while_unequal_sacramental_portions_have_the_same_whole_referent:
  fixes first second :: "'recipient"
    and gathered allocated portion :: "'recipient \<Rightarrow> nat"
    and measure :: "nat"
    and receivedBody :: "'recipient \<Rightarrow> 'body"
    and christ :: "'body"
  assumes harvest: "gathered first \<noteq> gathered second"
    and shared: "allocated first = measure \<and> allocated second = measure"
    and amount: "portion first \<noteq> portion second"
    and firstWhole: "receivedBody first = christ"
    and secondWhole: "receivedBody second = christ"
  shows "(allocated first = allocated second \<and> gathered first \<noteq> gathered second) \<and> (receivedBody first = receivedBody second \<and> portion first \<noteq> portion second) \<and> \<not> (\<forall>p q. receivedBody p = receivedBody q \<longrightarrow> portion p = portion q)"
proof -
 note communion = unequal_quantities_of_the_species_can_be_received_while_the_whole_body_remains_one_for_both_recipients[where first=first and second=second and portion=portion and receivedBody=receivedBody and christ=christ, OF amount firstWhole secondWhole]
 show ?thesis using communion shared harvest amount by metis
qed

lemma a_predecessors_ignorance_in_the_water_only_case_does_not_supply_the_missing_wine_or_decide_the_wine_only_case:
  fixes predecessor informed :: "'minister"
    and waterOnly wineOnly :: "'case"
    and knowsRule ignorantlyOmits mayClaimIgnorance :: "'minister \<Rightarrow> bool"
    and served :: "'minister \<Rightarrow> 'case \<Rightarrow> bool"
    and containsWine valid :: "'case \<Rightarrow> bool"
  assumes ignorance: "ignorantlyOmits predecessor"
    and leniency: "\<forall>p. ignorantlyOmits p \<longrightarrow> mayClaimIgnorance p"
    and instruction: "knowsRule informed"
    and excludes: "\<forall>p. knowsRule p \<longrightarrow> \<not> mayClaimIgnorance p"
    and historical: "served predecessor waterOnly"
    and water: "\<not> containsWine waterOnly"
    and wine: "containsWine wineOnly"
    and necessity: "\<forall>x. valid x \<longrightarrow> containsWine x"
  shows "(mayClaimIgnorance predecessor \<and> \<not> mayClaimIgnorance informed \<and> predecessor \<noteq> informed) \<and> (waterOnly \<noteq> wineOnly \<and> \<not> valid waterOnly) \<and> \<not> (\<forall>p x. mayClaimIgnorance p \<longrightarrow> served p x \<longrightarrow> valid x)"
proof -
 note agents = instruction_removes_the_specific_excuse_from_ignorance_while_leaving_the_question_of_validity_distinct[where earlier=predecessor and informed=informed and knowsRule=knowsRule and ignorantlyOmits=ignorantlyOmits and mayClaimIgnorance=mayClaimIgnorance, OF ignorance leniency instruction excludes]
 show ?thesis using agents historical water wine necessity by metis
qed

lemma a_report_of_an_unmixed_practice_and_a_judgment_that_it_confects_are_separate_premises_of_the_greek_example:
  fixes reported prescribed :: "'case"
    and containsWine mixed valid prescribedMixture :: "'case \<Rightarrow> bool"
  assumes wine: "containsWine reported"
    and omission: "\<not> mixed reported"
    and canonicalForm: "mixed prescribed \<and> prescribedMixture prescribed"
    and validCase: "valid reported"
  shows "(reported \<noteq> prescribed \<and> containsWine reported \<and> \<not> mixed reported) \<and> (mixed prescribed \<and> prescribedMixture prescribed) \<and> (\<exists>x. valid x \<and> \<not> mixed x) \<and> \<not> (\<forall>x. valid x \<longrightarrow> mixed x)"
  using assms by metis

lemma chrysostoms_argument_against_water_instead_of_wine_does_not_rule_out_water_added_to_wine:
  fixes mixedCup waterOnly :: "'cup"
    and containsWine containsWater accordsWithFruitOfVine :: "'cup \<Rightarrow> bool"
  assumes wine: "containsWine mixedCup"
    and water: "containsWater mixedCup"
    and substitution: "containsWater waterOnly \<and> \<not> containsWine waterOnly"
    and vine: "\<forall>c. containsWine c \<longrightarrow> accordsWithFruitOfVine c"
    and presupposition: "\<forall>c. accordsWithFruitOfVine c \<longrightarrow> containsWine c"
  shows "(accordsWithFruitOfVine mixedCup \<and> containsWater mixedCup) \<and> (\<not> accordsWithFruitOfVine waterOnly \<and> mixedCup \<noteq> waterOnly) \<and> \<not> (\<forall>c. accordsWithFruitOfVine c \<longrightarrow> \<not> containsWater c)"
  using assms by metis

lemma water_needed_to_make_bread_and_water_prescribed_for_the_chalice_enter_the_comparison_under_different_respects:
  fixes wineOnly waterOnly flourOnly :: "'case"
    and valid mixed required containsWine isBread bakedFromFlourAndWater :: "'case \<Rightarrow> bool"
  assumes report: "valid wineOnly"
    and missing: "\<not> mixed wineOnly"
    and duty: "required wineOnly"
    and wineRequirement: "\<forall>c. valid c \<longrightarrow> containsWine c"
    and noWine: "\<not> containsWine waterOnly"
    and recipe: "\<forall>c. isBread c \<longrightarrow> bakedFromFlourAndWater c"
    and flour: "\<not> bakedFromFlourAndWater flourOnly"
  shows "(required wineOnly \<and> valid wineOnly \<and> \<not> mixed wineOnly) \<and> (\<not> valid waterOnly \<and> \<not> isBread flourOnly) \<and> \<not> (\<forall>c. valid c \<longrightarrow> mixed c)"
proof -
 note cases = the_reported_exception_for_an_ignorant_omission_of_water_does_not_make_water_alone_sufficient[where accidentalWineOnly=wineOnly and waterOnly=waterOnly and valid=valid and mixed=mixed and required=required and containsWine=containsWine, OF report missing duty wineRequirement noWine]
 show ?thesis using cases report missing recipe flour by blast
qed

lemma the_possibility_of_one_bodily_location_does_not_by_itself_entail_the_necessity_claim_in_the_scholastic_objection:
  fixes single alternative :: "'case"
    and admissible restrictedToOne :: "'case \<Rightarrow> bool"
  assumes first: "admissible single \<and> restrictedToOne single"
    and comparison: "admissible alternative \<and> \<not> restrictedToOne alternative"
  shows "(\<exists>c. admissible c \<and> restrictedToOne c) \<and> \<not> (\<forall>c. admissible c \<longrightarrow> restrictedToOne c) \<and> single \<noteq> alternative"
  using assms by metis

lemma the_universality_of_divine_truth_and_the_presence_of_the_true_body_at_celebrating_altars_have_different_conditions:
  fixes heaven altar elsewhere :: "'place"
    and visibleHuman sacramental divineTruth celebrates :: "'place \<Rightarrow> bool"
  assumes distinct: "altar \<noteq> heaven"
    and visible: "\<forall>p. visibleHuman p \<longrightarrow> p = heaven"
    and celebration: "celebrates altar"
    and rite: "\<forall>p. celebrates p \<longrightarrow> sacramental p"
    and divinity: "\<forall>p. divineTruth p"
    and outside: "\<not> celebrates elsewhere"
  shows "(divineTruth altar \<and> sacramental altar \<and> \<not> visibleHuman altar) \<and> (divineTruth elsewhere \<and> \<not> celebrates elsewhere) \<and> \<not> (\<forall>p. sacramental p \<longrightarrow> visibleHuman p) \<and> \<not> (\<forall>p. divineTruth p \<longrightarrow> celebrates p)"
proof -
 have atAltar: "sacramental altar" using rite celebration by blast
 note localized = unique_visible_human_location_is_consistent_with_presence_under_another_appearance[where heaven=heaven and altar=altar and visibleHuman=visibleHuman and sacramental=sacramental, OF distinct visible atAltar]
 show ?thesis using localized atAltar outside divinity by blast
qed

lemma one_life_giving_discourse_can_retain_its_character_when_the_hearer_who_reads_it_carnally_fails_to_benefit:
  fixes faithful carnal :: "'hearer"
    and words :: "'saying"
    and lifeGiving :: "'saying \<Rightarrow> bool"
    and spiritual receivesFruit :: "'hearer \<Rightarrow> 'saying \<Rightarrow> bool"
  assumes utterance: "lifeGiving words"
    and hears: "spiritual faithful words"
    and misreads: "\<not> spiritual carnal words"
    and benefit: "\<forall>h s. lifeGiving s \<longrightarrow> (receivesFruit h s \<longleftrightarrow> spiritual h s)"
  shows "(lifeGiving words \<and> receivesFruit faithful words \<and> \<not> receivesFruit carnal words) \<and> faithful \<noteq> carnal \<and> \<not> (\<forall>s. lifeGiving s \<longrightarrow> (\<forall>h. receivesFruit h s))"
  using assms by metis

lemma the_psalms_footstool_can_be_adored_before_communion_without_making_earth_considered_alone_the_end_of_worship:
  fixes word :: "'person"
    and adoration :: "'act"
    and target :: "'act \<Rightarrow> 'person"
    and creator merelyCreated :: "'person \<Rightarrow> bool"
    and idolatrousOnTheseGrounds :: "'act \<Rightarrow> bool"
    and believer :: "'person"
    and receives adoresBefore :: "'person \<Rightarrow> bool"
  assumes directed: "target adoration = word"
    and deity: "creator word"
    and division: "\<forall>p. creator p \<longrightarrow> \<not> merelyCreated p"
    and objection: "\<forall>x. idolatrousOnTheseGrounds x \<longrightarrow> merelyCreated (target x)"
    and eats: "receives believer"
    and priorWorship: "\<forall>p. receives p \<longrightarrow> adoresBefore p"
  shows "(creator (target adoration) \<and> \<not> idolatrousOnTheseGrounds adoration) \<and> adoresBefore believer \<and> \<not> (\<forall>x. target x = word \<longrightarrow> idolatrousOnTheseGrounds x)"
proof -
 note worship = the_creature_only_objection_depends_on_the_recipient_being_the_created_nature_alone[where word=word and adoration=adoration and target=target and creator=creator and merelyCreated=merelyCreated and idolatrousOnTheseGrounds=idolatrousOnTheseGrounds, OF directed deity division objection]
 show ?thesis using worship priorWorship eats directed by blast
qed

lemma the_warning_to_judas_and_the_departure_from_the_disciples_visible_company_supply_two_readings_of_not_always_having_christ:
  fixes disciple judas :: "'person"
    and before after :: "'stage"
    and company :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
    and holdsByFaith finallyHas outwardlyParticipates :: "'person \<Rightarrow> bool"
  assumes earth: "company disciple before"
    and ascension: "\<not> company disciple after"
    and believer: "holdsByFaith disciple \<and> finallyHas disciple"
    and table: "outwardlyParticipates judas"
    and warning: "\<not> finallyHas judas"
  shows "(company disciple before \<and> \<not> company disciple after \<and> holdsByFaith disciple) \<and> (outwardlyParticipates judas \<and> \<not> finallyHas judas) \<and> \<not> (\<forall>p. \<not> company p after \<longrightarrow> \<not> finallyHas p) \<and> \<not> (\<forall>p. outwardlyParticipates p \<longrightarrow> finallyHas p)"
  using assms by metis

lemma the_lords_invitation_to_his_own_table_excludes_the_claim_that_no_servant_may_approach_him_as_food:
  fixes communicant :: "'person"
    and servant called prepared permitted :: "'person \<Rightarrow> bool"
    and offersSelf :: "bool"
  assumes host: "offersSelf"
    and disciple: "servant communicant"
    and invitation: "\<forall>p. servant p \<longrightarrow> called p"
    and ready: "prepared communicant"
    and authority: "\<forall>p. offersSelf \<longrightarrow> called p \<longrightarrow> prepared p \<longrightarrow> permitted p"
  shows "(servant communicant \<and> called communicant \<and> permitted communicant) \<and> \<not> (\<forall>p. servant p \<longrightarrow> \<not> permitted p) \<and> (\<forall>p. servant p \<longrightarrow> prepared p \<longrightarrow> permitted p)"
  using assms by metis

lemma accepting_the_lords_invitation_and_converting_the_gift_do_not_require_producing_another_body_from_the_daily_offerings:
  fixes recipient :: "'person"
    and conception consecration :: "'event"
    and servant called prepared permitted :: "'person \<Rightarrow> bool"
    and formsBody convertsGift :: "'event \<Rightarrow> bool"
    and offersSelf :: "bool"
  assumes host: "offersSelf"
    and disciple: "servant recipient"
    and invitation: "\<forall>p. servant p \<longrightarrow> called p"
    and ready: "prepared recipient"
    and authority: "\<forall>p. offersSelf \<longrightarrow> called p \<longrightarrow> prepared p \<longrightarrow> permitted p"
    and birth: "formsBody conception"
    and change: "convertsGift consecration"
    and prior: "\<not> formsBody consecration"
  shows "(permitted recipient \<and> \<not> (\<forall>p. servant p \<longrightarrow> \<not> permitted p)) \<and> (convertsGift consecration \<and> \<not> formsBody consecration \<and> conception \<noteq> consecration) \<and> \<not> (\<forall>e. convertsGift e \<longrightarrow> formsBody e)"
proof -
 note table = the_lords_invitation_to_his_own_table_excludes_the_claim_that_no_servant_may_approach_him_as_food[where communicant=recipient and servant=servant and called=called and prepared=prepared and permitted=permitted and offersSelf=offersSelf, OF host disciple invitation ready authority]
 note formation = conversion_toward_an_already_formed_body_differs_from_supplying_new_material_for_its_formation[where conception=conception and consecration=consecration and formsBody=formsBody and convertsGift=convertsGift, OF birth change prior]
 show ?thesis using table formation change prior by blast
qed

end
