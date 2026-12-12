theory Lombard_Presence_And_Foresight_Arguments
  imports Lombard_Knowledge_And_Authorship_Arguments
begin

lemma the_omnipresent_spirit_cannot_be_a_locally_bounded_creature:
  fixes spirit :: "'being"
    and created :: "'being \<Rightarrow> bool"
    and present :: "'being \<Rightarrow> 'place \<Rightarrow> bool"
  assumes limit: "\<forall>c. created c \<longrightarrow> (\<exists>p. \<not> present c p)"
    and fills: "\<forall>p. present spirit p"
  shows "\<not> created spirit"
  using assms by metis

lemma a_sanctified_infant_can_receive_the_gift_before_explicit_knowledge:
  fixes adult infant :: "'person"
    and present possesses lovesGod knowsGod :: "'person \<Rightarrow> bool"
  assumes universal: "present adult"
    and lacksLove: "\<not> lovesGod adult"
    and grace: "\<forall>p. possesses p \<longrightarrow> lovesGod p"
    and sanctified: "possesses infant"
    and immaturity: "\<not> knowsGod infant"
  shows "(\<exists>p. present p \<and> \<not> possesses p) \<and> \<not> (\<forall>p. possesses p \<longrightarrow> knowsGod p)"
proof (rule conjI)
  show "\<exists>p. present p \<and> \<not> possesses p"
    by (rule universal_presence_need_not_include_sanctifying_possession[where recipient=adult and present=present and possesses=possesses and lovesGod=lovesGod, OF universal lacksLove grace])
  show "\<not> (\<forall>p. possesses p \<longrightarrow> knowsGod p)" using sanctified immaturity by blast
qed

lemma contact_with_an_unclean_object_need_not_defile_what_reaches_it:
  fixes ray :: "'agent"
    and unclean :: "'object"
    and reaches :: "'agent \<Rightarrow> 'object \<Rightarrow> bool"
    and dirty :: "'object \<Rightarrow> bool"
    and defiled :: "'agent \<Rightarrow> bool"
  assumes contact: "reaches ray unclean"
    and filth: "dirty unclean"
    and purity: "\<not> defiled ray"
  shows "\<not> (\<forall>a x. reaches a x \<longrightarrow> dirty x \<longrightarrow> defiled a)"
  using assms by metis

lemma a_created_spirit_can_be_locally_limited_without_bodily_dimensions:
  fixes angel :: "'being"
    and here elsewhere :: "'place"
    and present :: "'being \<Rightarrow> 'place \<Rightarrow> bool"
    and extended :: "'being \<Rightarrow> bool"
  assumes ministering: "present angel here"
    and absent: "\<not> present angel elsewhere"
    and incorporeal: "\<not> extended angel"
  shows "(\<exists>p q. present angel p \<and> \<not> present angel q) \<and> \<not> extended angel"
  using assms by metis

lemma new_presence_to_a_creature_need_not_be_motion_between_places:
  fixes presentBefore presentAfter :: "'place \<Rightarrow> bool"
    and newCreature motion :: "bool"
  assumes creation: "newCreature"
    and universal: "\<forall>p. presentAfter p"
    and departure: "motion \<longrightarrow> (\<exists>p. presentBefore p \<and> \<not> presentAfter p)"
  shows "newCreature \<and> \<not> motion"
  using assms by metis

lemma foreknowledge_of_a_fault_cannot_make_god_the_author_of_every_foreknown_event:
  fixes fault :: "'event"
    and future foreknown prepared good caused :: "'event \<Rightarrow> bool"
  assumes occurrence: "future fault"
    and evil: "\<not> good fault"
    and foresight: "\<forall>x. future x \<longrightarrow> foreknown x"
    and preparation: "\<forall>x. prepared x \<longrightarrow> good x"
    and authorship: "\<forall>x. caused x \<longrightarrow> good x"
  shows "(foreknown fault \<and> \<not> prepared fault) \<and> \<not> (\<forall>x. foreknown x \<longrightarrow> caused x)"
proof -
  have scope: "foreknown fault \<and> \<not> prepared fault"
    by (rule foreknown_evil_exceeds_the_scope_of_predestined_goods[where fault=fault and future=future and knownAsFuture=foreknown and preparedGood=prepared and good=good, OF occurrence evil foresight preparation])
  show ?thesis using scope evil authorship by blast
qed

lemma a_temporal_work_cannot_be_the_origin_of_uncreated_knowledge:
  fixes work knowledge :: "'being"
    and created :: "'being \<Rightarrow> bool"
    and causes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes temporal: "created work"
    and eternal: "\<not> created knowledge"
    and dependency: "\<forall>x y. created x \<longrightarrow> causes x y \<longrightarrow> created y"
  shows "\<not> causes work knowledge"
  using assms by metis

lemma the_shared_indwelling_of_the_three_remains_distinct_from_their_universal_presence:
  fixes creature saint :: "'person"
    and present hasSpirit lovesGod fatherDwells sonDwells :: "'person \<Rightarrow> bool"
  assumes there: "present creature"
    and withoutLove: "\<not> lovesGod creature"
    and possession: "\<forall>p. hasSpirit p \<longrightarrow> lovesGod p"
    and gift: "hasSpirit saint"
    and inseparable: "\<forall>p. hasSpirit p \<longrightarrow> fatherDwells p \<and> sonDwells p"
  shows "(\<exists>p. present p \<and> \<not> hasSpirit p) \<and> (\<exists>p. hasSpirit p \<and> fatherDwells p \<and> sonDwells p)"
proof -
  have distinguish: "\<exists>p. present p \<and> \<not> hasSpirit p"
    by (rule universal_presence_need_not_include_sanctifying_possession[where recipient=creature and present=present and possesses=hasSpirit and lovesGod=lovesGod, OF there withoutLove possession])
  show ?thesis using distinguish gift inseparable by blast
qed

lemma the_temples_dependence_on_its_divine_inhabitant_does_not_reverse:
  fixes before :: "'stage"
    and godExists templeExists upheld :: "'stage \<Rightarrow> bool"
  assumes prior: "godExists before"
    and unbuilt: "\<not> templeExists before"
    and dependence: "\<forall>t. upheld t \<longrightarrow> godExists t"
  shows "\<not> (\<forall>t. godExists t \<longrightarrow> templeExists t) \<and> (\<forall>t. \<not> godExists t \<longrightarrow> \<not> upheld t)"
  using assms by metis

lemma the_reported_causal_reading_of_ubiquity_distinguishes_sustaining_each_place_from_occupying_it:
  fixes unoccupied :: "'place"
    and placeExists sustains occupies :: "'place \<Rightarrow> bool"
  assumes places: "\<forall>p. placeExists p"
    and conservation: "\<forall>p. placeExists p \<longrightarrow> sustains p"
    and noOccupation: "\<not> occupies unoccupied"
  shows "(\<forall>p. sustains p) \<and> \<not> (\<forall>p. sustains p \<longrightarrow> occupies p)"
  using assms by metis

lemma knowledge_of_future_petitions_and_of_both_answers_can_precede_creation_without_learning_from_their_occurrence:
  fixes before after :: "'stage"
    and first second :: "'petition"
    and granted :: "'petition \<Rightarrow> bool"
    and knownRequest knownAnswer :: "'stage \<Rightarrow> 'petition \<Rightarrow> bool"
  assumes foreseen: "\<forall>p. knownRequest before p \<and> knownAnswer before p"
    and unchanged: "\<forall>p. knownAnswer before p \<longleftrightarrow> knownAnswer after p"
    and grant: "granted first"
    and refusal: "\<not> granted second"
  shows "(knownRequest before first \<and> knownAnswer after first \<and> granted first) \<and> (knownRequest before second \<and> knownAnswer after second \<and> \<not> granted second) \<and> first \<noteq> second"
  using assms by metis

lemma the_joint_reading_of_all_events_being_foreknown_is_compatible_with_an_alternative_without_this_event:
  fixes actual :: "'ord" and reading :: "'event"
    and occurs foreknown :: "'ord \<Rightarrow> 'event \<Rightarrow> bool" and withheld :: "'ord \<Rightarrow> bool"
  assumes factive: "\<forall>w e. foreknown w e \<longrightarrow> occurs w e"
    and complete: "\<forall>w e. occurs w e \<longrightarrow> foreknown w e" and reads: "occurs actual reading"
    and possible: "\<exists>w. withheld w" and prevents: "\<forall>w. withheld w \<longrightarrow> \<not> occurs w reading"
  shows "(\<not> (\<exists>w e. occurs w e \<and> \<not> foreknown w e)) \<and> foreknown actual reading \<and>
    (\<exists>w. \<not> occurs w reading \<and> \<not> foreknown w reading) \<and> \<not> (\<forall>w. foreknown w reading)"
proof -
  have sound: "\<forall>w. foreknown w reading \<longrightarrow> occurs w reading" using factive by blast
  have knows: "foreknown actual reading" using complete reads by blast
  have possible_otherwise: "\<exists>w. \<not> occurs w reading" using possible prevents by blast
  have two: "occurs actual reading \<and> (\<exists>w. \<not> occurs w reading \<and> \<not> foreknown w reading)"
    by (rule foreknowledge_is_infallible_in_each_circumstance[where actual=actual and foreknown="\<lambda>w. foreknown w reading" and occurs="\<lambda>w. occurs w reading", OF sound knows possible_otherwise])
  show ?thesis using complete knows two by blast
qed

lemma excluding_false_foresight_and_excluding_unforeseen_events_are_distinct_logical_requirements:
  shows "(\<exists>(occurs :: unit \<Rightarrow> bool) (foreknown :: unit \<Rightarrow> bool).
      (\<forall>e. foreknown e \<longrightarrow> occurs e) \<and> \<not> (\<forall>e. occurs e \<longrightarrow> foreknown e)) \<and>
    (\<exists>(occurs :: unit \<Rightarrow> bool) (foreknown :: unit \<Rightarrow> bool).
      (\<forall>e. occurs e \<longrightarrow> foreknown e) \<and> \<not> (\<forall>e. foreknown e \<longrightarrow> occurs e))"
proof
  show "\<exists>(occurs :: unit \<Rightarrow> bool) (foreknown :: unit \<Rightarrow> bool).
      (\<forall>e. foreknown e \<longrightarrow> occurs e) \<and> \<not> (\<forall>e. occurs e \<longrightarrow> foreknown e)"
    by (rule exI[where x="\<lambda>_. True"], rule exI[where x="\<lambda>_. False"]) simp
  show "\<exists>(occurs :: unit \<Rightarrow> bool) (foreknown :: unit \<Rightarrow> bool).
      (\<forall>e. occurs e \<longrightarrow> foreknown e) \<and> \<not> (\<forall>e. foreknown e \<longrightarrow> occurs e)"
    by (rule exI[where x="\<lambda>_. False"], rule exI[where x="\<lambda>_. True"]) simp
qed

lemma a_change_of_knowledge_at_the_same_place_exhibits_temporal_change_without_local_motion:
  fixes earlier later :: "'stage"
    and place :: "'stage \<Rightarrow> 'place"
    and knows :: "'stage \<Rightarrow> bool"
    and changesInTime movesLocally :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes learned: "\<not> knows earlier \<and> knows later"
    and location: "place earlier = place later"
    and quality: "\<forall>x y. \<not> knows x \<longrightarrow> knows y \<longrightarrow> changesInTime x y"
    and motion: "\<forall>x y. movesLocally x y \<longrightarrow> place x \<noteq> place y"
  shows "earlier \<noteq> later \<and> changesInTime earlier later \<and> \<not> movesLocally earlier later \<and> \<not> (\<forall>x y. changesInTime x y \<longrightarrow> movesLocally x y)"
  using assms by metis

lemma self_dwelling_before_creation_allows_the_temple_to_depend_on_its_inhabitant:
  fixes before :: "'stage"
    and inHimself godExists templeExists stands indwells withdraws :: "'stage \<Rightarrow> bool"
  assumes priorDwelling: "inHimself before"
    and selfPresence: "\<forall>t. inHimself t \<longrightarrow> godExists t"
    and unbuilt: "\<not> templeExists before"
    and support: "\<forall>t. stands t \<longrightarrow> indwells t"
    and inhabitant: "\<forall>t. indwells t \<longrightarrow> godExists t"
    and withdrawal: "\<forall>t. withdraws t \<longrightarrow> \<not> indwells t"
  shows "(inHimself before \<and> \<not> templeExists before) \<and> \<not> (\<forall>t. godExists t \<longrightarrow> templeExists t) \<and> (\<forall>t. withdraws t \<longrightarrow> \<not> stands t)"
proof -
 have need: "\<not> (\<forall>t. godExists t \<longrightarrow> templeExists t) \<and> (\<forall>t. \<not> godExists t \<longrightarrow> \<not> stands t)"
  by (rule the_temples_dependence_on_its_divine_inhabitant_does_not_reverse[where before=before and godExists=godExists and templeExists=templeExists and upheld=stands]; use assms in blast)
 show ?thesis using need priorDwelling unbuilt support withdrawal by blast
qed

lemma the_temple_by_faith_becomes_a_temple_by_sight_while_angels_already_see:
  fixes pilgrim angel :: "'subject"
    and now later :: "'stage"
    and faith sight :: "'mode"
    and templeBy :: "'subject \<Rightarrow> 'stage \<Rightarrow> 'mode \<Rightarrow> bool"
  assumes journey: "templeBy pilgrim now faith"
    and awaiting: "\<not> templeBy pilgrim now sight"
    and promise: "templeBy pilgrim later sight"
    and angelic: "templeBy angel now sight"
  shows "faith \<noteq> sight \<and> now \<noteq> later \<and> pilgrim \<noteq> angel \<and> (\<exists>mode. templeBy pilgrim later mode \<and> templeBy angel now mode)"
  using assms by metis

lemma chrysostoms_two_examples_distinguish_correct_affirmation_from_comprehension_of_the_manner:
  fixes ubiquity cause understood :: "'claim"
    and knowsThat says graspsManner apprehends canExpress :: "'claim \<Rightarrow> bool"
  assumes first: "knowsThat ubiquity \<and> says ubiquity \<and> \<not> graspsManner ubiquity"
    and second: "knowsThat cause \<and> says cause \<and> \<not> graspsManner cause"
    and inarticulate: "apprehends understood \<and> \<not> canExpress understood"
  shows "(\<forall>x. (x = ubiquity \<or> x = cause) \<longrightarrow> knowsThat x \<and> says x \<and> \<not> graspsManner x) \<and> \<not> (\<forall>x. knowsThat x \<longrightarrow> graspsManner x) \<and> \<not> (\<forall>x. apprehends x \<longrightarrow> canExpress x)"
  using assms by metis

lemma the_conservation_account_is_true_of_every_place_while_the_manner_of_essential_presence_exceeds_it:
  fixes site :: "'place"
    and causal fullAccount :: "'explanation"
    and placeExists sustains occupies :: "'place \<Rightarrow> bool"
    and graspable :: "'explanation \<Rightarrow> bool"
  assumes places: "\<forall>p. placeExists p"
    and conservation: "\<forall>p. placeExists p \<longrightarrow> sustains p"
    and noOccupation: "\<not> occupies site"
    and explication: "graspable causal"
    and limit: "\<not> graspable fullAccount"
  shows "(\<forall>p. sustains p) \<and> \<not> (\<forall>p. sustains p \<longrightarrow> occupies p) \<and> causal \<noteq> fullAccount"
proof -
 have causalPart: "(\<forall>p. sustains p) \<and> \<not> (\<forall>p. sustains p \<longrightarrow> occupies p)"
  by (rule the_reported_causal_reading_of_ubiquity_distinguishes_sustaining_each_place_from_occupying_it[where unoccupied=site and placeExists=placeExists and sustains=sustains and occupies=occupies, OF places conservation noOccupation])
 show ?thesis using causalPart explication limit by metis
qed

lemma future_occurrence_can_be_a_condition_of_true_foreknowledge_without_producing_the_act_of_knowing:
  fixes actual alternative :: "'history"
    and event knowledge :: "'being"
    and occurs foreknown :: "'history \<Rightarrow> bool"
    and created :: "'being \<Rightarrow> bool"
    and causes :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes completeness: "\<forall>h. occurs h \<longrightarrow> foreknown h"
    and factivity: "\<forall>h. foreknown h \<longrightarrow> occurs h"
    and actualEvent: "occurs actual"
    and alternativeEvent: "\<not> occurs alternative"
    and temporal: "created event"
    and eternal: "\<not> created knowledge"
    and dependency: "\<forall>x y. created x \<longrightarrow> causes x y \<longrightarrow> created y"
  shows "(foreknown actual \<and> \<not> foreknown alternative) \<and> (\<forall>h. foreknown h \<longleftrightarrow> occurs h) \<and> \<not> causes event knowledge"
proof -
 have independent: "\<not> causes event knowledge"
   by (rule a_temporal_work_cannot_be_the_origin_of_uncreated_knowledge[where work=event and knowledge=knowledge and created=created and causes=causes, OF temporal eternal dependency])
 show ?thesis using independent factivity completeness actualEvent alternativeEvent by blast
qed

lemma knowing_a_good_as_willed_and_disposed_and_knowing_a_judged_fault_have_different_causal_scope:
  fixes work fault :: "'object"
    and known approved disposed made judged :: "'object \<Rightarrow> bool"
  assumes goodWork: "known work \<and> approved work \<and> disposed work"
    and execution: "\<forall>x. known x \<longrightarrow> approved x \<longrightarrow> disposed x \<longrightarrow> made x"
    and sentence: "judged fault"
    and justice: "\<forall>x. judged x \<longrightarrow> known x"
    and disapproval: "\<not> approved fault"
    and authorship: "\<forall>x. made x \<longrightarrow> approved x"
  shows "(known work \<and> made work) \<and> (known fault \<and> \<not> made fault) \<and> \<not> (\<forall>x. known x \<longrightarrow> approved x)"
proof -
 have distinction: "known fault \<and> \<not> (\<forall>x. known x \<longrightarrow> approved x)"
   by (rule judgment_of_an_unapproved_fault_requires_knowledge_of_it[where fault=fault and judged=judged and known=known and approved=approved, OF sentence justice disapproval])
 show ?thesis using distinction goodWork execution disapproval authorship by blast
qed

lemma a_prediction_identifying_the_agent_tracks_that_persons_choice_in_the_alternative_where_good_is_chosen:
  fixes actual better :: "'history"
    and agent :: "'person"
    and fault good :: "'act"
    and choice forecast :: "'history \<Rightarrow> 'person \<Rightarrow> 'act"
  assumes truth: "\<forall>h p. forecast h p = choice h p"
    and prophecy: "forecast actual agent = fault"
    and betterWill: "choice better agent = good"
    and differentActs: "fault \<noteq> good"
  shows "(choice actual agent = fault \<and> forecast better agent = good) \<and> forecast better agent \<noteq> fault \<and> actual \<noteq> better \<and> \<not> (\<forall>h. forecast h agent = fault)"
  using assms by metis

lemma the_foreknowledge_of_those_joined_in_love_in_romans_eight_has_a_narrower_extension_than_divine_awareness:
  fixes oneWhoStrays :: "'person"
    and known joined predestined :: "'person \<Rightarrow> bool"
  assumes awareness: "\<forall>p. known p"
    and pauline: "\<forall>p. joined p \<longrightarrow> predestined p"
    and exception: "\<not> predestined oneWhoStrays"
  shows "(known oneWhoStrays \<and> \<not> joined oneWhoStrays) \<and> \<not> (\<forall>p. known p \<longrightarrow> predestined p) \<and> \<not> (\<forall>p. known p \<longrightarrow> joined p)"
  using assms by metis

lemma the_invisible_creatures_limit_of_nature_does_not_require_spatial_enclosure_while_the_spirits_power_excludes_a_creaturely_nature:
  fixes angel spirit :: "'being"
    and created boundedByNature enclosedByPlace unrestrictedPower :: "'being \<Rightarrow> bool"
  assumes creature: "created angel"
    and finite: "\<forall>x. created x \<longrightarrow> boundedByNature x"
    and invisible: "\<not> enclosedByPlace angel"
    and unlimited: "unrestrictedPower spirit"
    and powerLimit: "\<forall>x. boundedByNature x \<longrightarrow> \<not> unrestrictedPower x"
  shows "(boundedByNature angel \<and> \<not> enclosedByPlace angel) \<and> \<not> (\<forall>x. boundedByNature x \<longrightarrow> enclosedByPlace x) \<and> \<not> created spirit"
  using assms by metis

lemma the_division_of_apostolic_missions_between_regions_does_not_divide_the_spirit_who_gives_the_same_gift_in_each:
  fixes first second spirit :: "'person"
    and firstRegion secondRegion :: "'region"
    and assigned :: "'person \<Rightarrow> 'region"
    and present :: "'person \<Rightarrow> 'region \<Rightarrow> bool"
    and gift :: "'gift"
    and bestows :: "'person \<Rightarrow> 'person \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes one: "assigned first = firstRegion"
    and two: "assigned second = secondRegion"
    and places: "firstRegion \<noteq> secondRegion"
    and firstAway: "\<not> present first secondRegion"
    and everywhere: "\<forall>r. present spirit r"
    and grace: "bestows spirit first gift \<and> bestows spirit second gift"
  shows "(first \<noteq> second \<and> first \<noteq> spirit) \<and> (present spirit (assigned first) \<and> present spirit (assigned second)) \<and> (bestows spirit first gift \<and> bestows spirit second gift)"
  using assms by metis

lemma ambroses_witness_from_wisdom_still_supports_the_spirits_lordship_when_luke_is_read_of_christ_according_to_the_flesh:
  fixes spirit :: "'being"
    and created lordly :: "'being \<Rightarrow> bool"
    and present :: "'being \<Rightarrow> 'place \<Rightarrow> bool"
    and lukeReadOfFlesh :: "bool"
  assumes limit: "\<forall>c. created c \<longrightarrow> (\<exists>p. \<not> present c p)"
    and world: "\<forall>p. present spirit p"
    and divineMark: "\<forall>x. (\<forall>p. present x p) \<longrightarrow> lordly x"
    and restricted: "lukeReadOfFlesh"
  shows "(lukeReadOfFlesh \<and> lordly spirit \<and> \<not> created spirit) \<and> \<not> (lukeReadOfFlesh \<longrightarrow> \<not> lordly spirit)"
proof -
 note uncreated = the_omnipresent_spirit_cannot_be_a_locally_bounded_creature[where spirit=spirit and created=created and present=present, OF limit world]
 show ?thesis using uncreated world divineMark restricted by blast
qed

lemma unequal_degrees_of_operation_in_two_members_are_compatible_with_the_whole_souls_presence_in_each:
  fixes first second :: "'part"
    and whole :: "'part \<Rightarrow> bool"
    and activity :: "'part \<Rightarrow> nat"
  assumes presence: "\<forall>p. whole p"
    and unequal: "activity first < activity second"
  shows "(whole first \<and> whole second) \<and> first \<noteq> second \<and> \<not> (\<forall>x y. whole x \<longrightarrow> whole y \<longrightarrow> activity x = activity y)"
proof -
 have different: "first \<noteq> second" using unequal by auto
 have vary: "activity first \<noteq> activity second" using unequal by simp
 show ?thesis using presence different vary by blast
qed

lemma awareness_of_a_touch_at_one_site_does_not_require_the_whole_soul_to_vacate_the_other_living_members:
  fixes point elsewhere :: "'part"
    and impression :: "'event"
    and wholeSoulPresent living :: "'part \<Rightarrow> bool"
    and occurs :: "'part \<Rightarrow> 'event \<Rightarrow> bool"
    and perceivedByWhole :: "'event \<Rightarrow> bool"
  assumes presence: "\<forall>region. wholeSoulPresent region"
    and localEffect: "occurs point impression"
    and limited: "\<not> occurs elsewhere impression"
    and sensation: "\<forall>region e. wholeSoulPresent region \<longrightarrow> occurs region e \<longrightarrow> perceivedByWhole e"
    and life: "\<forall>region. wholeSoulPresent region \<longrightarrow> living region"
  shows "(perceivedByWhole impression \<and> \<not> (\<forall>region. occurs region impression)) \<and> (point \<noteq> elsewhere \<and> living elsewhere \<and> wholeSoulPresent elsewhere) \<and> \<not> (perceivedByWhole impression \<longrightarrow> \<not> wholeSoulPresent elsewhere)"
proof -
 note localTouch = the_whole_souls_awareness_of_a_local_impression_need_not_extend_the_impression_to_every_bodily_part[where point=point and elsewhere=elsewhere and impression=impression and wholeSoulPresent=wholeSoulPresent and occurs=occurs and perceivedByWhole=perceivedByWhole, OF presence localEffect limited sensation]
 show ?thesis using localTouch presence life by blast
qed

lemma the_promise_of_being_with_christ_by_sight_exceeds_both_common_presence_and_present_faith:
  fixes pilgrim blessed :: "'person"
    and present faith sight participates seesGlory :: "'person \<Rightarrow> bool"
  assumes everywhere: "\<forall>p. present p"
    and pilgrimage: "faith pilgrim \<and> \<not> sight pilgrim"
    and enjoys: "sight blessed"
    and communion: "\<forall>p. faith p \<longrightarrow> participates p"
    and promised: "\<forall>p. seesGlory p \<longleftrightarrow> sight p"
  shows "(present pilgrim \<and> participates pilgrim \<and> \<not> seesGlory pilgrim) \<and> (present blessed \<and> seesGlory blessed) \<and> \<not> (\<forall>p. present p \<longrightarrow> seesGlory p) \<and> \<not> (\<forall>p. participates p \<longrightarrow> seesGlory p)"
  using assms by metis

lemma the_unions_proper_to_christ_and_to_the_adopted_exceed_the_common_presence_in_different_ways:
  fixes christ saint commonThing :: "'subject"
    and present adopted united :: "'subject \<Rightarrow> bool"
  assumes commonality: "\<forall>x. present x"
    and assumed: "united christ \<and> \<not> adopted christ"
    and sanctified: "adopted saint \<and> \<not> united saint"
    and ordinary: "\<not> adopted commonThing \<and> \<not> united commonThing"
  shows "(present christ \<and> united christ \<and> \<not> adopted christ) \<and> (present saint \<and> adopted saint \<and> \<not> united saint) \<and> (\<exists>x. present x \<and> \<not> adopted x \<and> \<not> united x) \<and> \<not> (\<forall>x. united x \<longleftrightarrow> adopted x)"
using assms by blast

lemma gracious_indwelling_in_the_commentary_on_the_song_can_precede_complete_knowledge_of_god:
  fixes believer other :: "'subject"
    and present indwells graced attends comprehends :: "'subject \<Rightarrow> bool"
  assumes everywhere: "\<forall>x. present x"
    and privilege: "\<forall>x. indwells x \<longrightarrow> graced x"
    and without: "\<not> graced other"
    and care: "attends believer"
    and bestowed: "indwells believer"
    and partialSight: "\<not> comprehends believer"
  shows "(\<exists>x. present x \<and> \<not> indwells x) \<and> (attends believer \<and> indwells believer \<and> \<not> comprehends believer) \<and> \<not> (\<forall>x. indwells x \<longrightarrow> comprehends x)"
proof -
  note p = presence_exceeds_gracious_indwelling[where unsanctified=other and present=present and indwells=indwells and graced=graced, OF everywhere privilege without]
  show ?thesis using p care bestowed partialSight by blast
qed

lemma whole_presence_in_two_temple_members_allows_different_degrees_of_gracious_reception:
  fixes first second :: "'recipient"
    and whollyPresent :: "'recipient \<Rightarrow> bool"
    and capacity received :: "'recipient \<Rightarrow> nat"
  assumes all: "\<forall>p. whollyPresent p"
    and unequal: "capacity first < capacity second"
    and measure: "\<forall>p. received p = capacity p"
  shows "(whollyPresent first \<and> whollyPresent second) \<and> received first < received second \<and> \<not> (\<forall>x y. whollyPresent x \<longrightarrow> whollyPresent y \<longrightarrow> received x = received y)"
using assms by (metis less_irrefl)

lemma a_throne_of_wisdom_and_a_footstool_of_judgment_can_both_be_present_to_one_who_dwells_in_the_just:
  fixes elect proud :: "'person"
    and present obeys judged throne footstool indwelt :: "'person \<Rightarrow> bool"
  assumes everywhere: "\<forall>p. present p"
    and willing: "obeys elect"
    and verdict: "judged proud"
    and seat: "\<forall>p. obeys p \<longrightarrow> throne p"
    and underfoot: "\<forall>p. judged p \<longrightarrow> footstool p"
    and dwelling: "\<forall>p. throne p \<longrightarrow> indwelt p"
    and ungraced: "\<not> indwelt proud"
  shows "(throne elect \<and> indwelt elect) \<and> (footstool proud \<and> present proud \<and> \<not> indwelt proud) \<and> \<not> (\<forall>p. present p \<longrightarrow> throne p)"
using assms by blast

lemma the_souls_presence_throughout_a_body_does_not_leave_the_three_persons_competing_for_its_remaining_space:
  fixes body :: "'temple"
    and soulFills spiritDwells fatherDwells sonDwells :: "'temple \<Rightarrow> bool"
  assumes living: "soulFills body"
    and sanctified: "spiritDwells body"
    and inseparable: "\<forall>t. spiritDwells t \<longleftrightarrow> (fatherDwells t \<and> sonDwells t)"
  shows "(soulFills body \<and> spiritDwells body \<and> fatherDwells body \<and> sonDwells body) \<and> \<not> (\<forall>t. soulFills t \<longrightarrow> \<not> spiritDwells t) \<and> \<not> (\<exists>t. fatherDwells t \<and> sonDwells t \<and> \<not> spiritDwells t)"
using assms by blast

lemma the_counterexamples_of_the_sanctified_infant_and_the_ungrateful_knower_test_both_directions_of_the_identification:
  fixes adult infant blessed :: "'person"
    and present possesses loves knows :: "'person \<Rightarrow> bool"
  assumes presentAdult: "present adult"
    and ungenerous: "\<not> loves adult"
    and giftOfLove: "\<forall>p. possesses p \<longrightarrow> loves p"
    and giftInfant: "possesses infant"
    and immature: "\<not> knows infant"
    and knowsAdult: "knows adult"
    and perfection: "knows blessed \<and> possesses blessed"
  shows "(knows adult \<and> \<not> possesses adult) \<and> (possesses infant \<and> \<not> knows infant) \<and> (knows blessed \<and> possesses blessed) \<and> \<not> (\<forall>p. knows p \<longrightarrow> possesses p) \<and> \<not> (\<forall>p. possesses p \<longrightarrow> knows p)"
proof -
  note p = a_sanctified_infant_can_receive_the_gift_before_explicit_knowledge[where adult=adult and infant=infant and present=present and possesses=possesses and lovesGod=loves and knowsGod=knows, OF presentAdult ungenerous giftOfLove giftInfant immature]
  show ?thesis using p knowsAdult giftInfant immature perfection giftOfLove ungenerous by blast
qed

lemma an_exterior_thing_may_contaminate_one_contact_and_leave_another_pure_without_defiling_the_unchangeable_truth:
  fixes ray god :: "'being"
    and filth :: "'thing"
    and touches :: "'being \<Rightarrow> 'thing \<Rightarrow> bool"
    and dirty :: "'thing \<Rightarrow> bool"
    and stained changes :: "'being \<Rightarrow> bool"
  assumes contact: "touches ray filth"
    and dirt: "dirty filth"
    and clear: "\<not> stained ray"
    and alteration: "\<forall>b. stained b \<longrightarrow> changes b"
    and immutable: "\<not> changes god"
    and presence: "touches god filth"
  shows "\<not> (\<forall>b x. touches b x \<longrightarrow> dirty x \<longrightarrow> stained b) \<and> (touches god filth \<and> dirty filth \<and> \<not> stained god)"
proof -
  note p = contact_with_an_unclean_object_need_not_defile_what_reaches_it[where ray=ray and unclean=filth and reaches=touches and dirty=dirty and defiled=stained, OF contact dirt clear]
  show ?thesis using p presence dirt alteration immutable by blast
qed

lemma excluding_no_presence_and_merely_partial_presence_yields_ubiquity_without_enclosing_the_one_present:
  fixes here :: "'place"
    and before after :: "'stage"
    and present :: "'place \<Rightarrow> bool"
    and bounded :: "bool"
    and nearByActs :: "'stage \<Rightarrow> bool"
  assumes alternatives: "(\<forall>p. present p) \<or> (\<exists>p. \<not> present p)"
    and somewhere: "present here"
    and boundary: "\<forall>p q. present p \<longrightarrow> \<not> present q \<longrightarrow> bounded"
    and unbounded: "\<not> bounded"
    and improvement: "\<not> nearByActs before \<and> nearByActs after"
  shows "(\<forall>p. present p) \<and> (nearByActs after \<and> \<not> nearByActs before) \<and> \<not> (\<exists>q. \<not> present q)"
using assms by blast

lemma moving_the_creature_in_time_or_place_does_not_make_the_administering_creator_change_in_either_respect:
  fixes god spirit body :: "'being"
    and governs :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and inTime inPlace :: "'being \<Rightarrow> bool"
  assumes first: "governs god spirit \<and> inTime spirit"
    and second: "governs god body \<and> inPlace body"
    and immutable: "\<not> inTime god \<and> \<not> inPlace god"
  shows "(\<exists>x. governs god x \<and> inTime x) \<and> (\<exists>x. governs god x \<and> inPlace x) \<and> \<not> (\<forall>c x. governs c x \<longrightarrow> inTime x \<longrightarrow> inTime c) \<and> \<not> (\<forall>c x. governs c x \<longrightarrow> inPlace x \<longrightarrow> inPlace c)"
using assms by blast

lemma the_passage_of_an_incorporeal_messenger_between_places_does_not_reduce_the_space_available_for_bodies:
  fixes angel :: "'being"
    and here elsewhere :: "'place"
    and before after :: "'stage"
    and present :: "'stage \<Rightarrow> 'being \<Rightarrow> 'place \<Rightarrow> bool"
    and extended :: "'being \<Rightarrow> bool"
    and occupied :: "'stage \<Rightarrow> nat"
    and capacity :: "nat \<Rightarrow> nat"
  assumes wasAway: "\<not> present before angel here"
    and arrives: "present after angel here"
    and absent: "\<not> present after angel elsewhere"
    and incorporeal: "\<not> extended angel"
    and sameOccupancy: "occupied before = occupied after"
  shows "(\<exists>p q. present after angel p \<and> \<not> present after angel q) \<and> (\<not> present before angel here \<and> present after angel here \<and> \<not> extended angel) \<and> capacity (occupied before) = capacity (occupied after) \<and> \<not> (\<forall>b p. \<not> present before b p \<longrightarrow> present after b p \<longrightarrow> capacity (occupied before) \<noteq> capacity (occupied after))"
proof -
  note p = a_created_spirit_can_be_locally_limited_without_bodily_dimensions[where angel=angel and here=here and elsewhere=elsewhere and present="present after" and extended=extended, OF arrives absent incorporeal]
  have eq: "capacity (occupied before) = capacity (occupied after)" using sameOccupancy by simp
  show ?thesis using p wasAway arrives eq by blast
qed

lemma the_seraphs_mission_to_one_and_the_spirits_work_in_all_distinguish_two_uses_of_being_sent:
  fixes seraph spirit :: "'agent"
    and isaiah other :: "'person"
    and sent :: "'agent \<Rightarrow> bool"
    and reaches :: "'agent \<Rightarrow> 'person \<Rightarrow> bool"
    and empowers :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes sendings: "sent seraph \<and> sent spirit"
    and minister: "reaches seraph isaiah \<and> \<not> reaches seraph other"
    and all: "\<forall>p. reaches spirit p"
    and gift: "empowers spirit seraph"
  shows "(sent seraph \<and> sent spirit \<and> empowers spirit seraph) \<and> seraph \<noteq> spirit \<and> \<not> (\<forall>a. sent a \<longrightarrow> (\<forall>p. reaches a p)) \<and> (reaches seraph isaiah \<and> reaches spirit isaiah)"
using assms by metis

lemma the_wisdom_of_two_unequal_bodies_and_the_stationary_stone_test_two_independent_inferences_about_presence:
  fixes small large :: "'person"
    and size wisdom :: "'person \<Rightarrow> nat"
    and shared :: "nat"
  assumes larger: "size small < size large"
    and equalWisdom: "wisdom small = wisdom large"
    and common: "shared = wisdom small"
  shows "(size small < size large \<and> wisdom small = wisdom large) \<and> shared = wisdom large \<and> \<not> (\<forall>p q. size p < size q \<longrightarrow> wisdom p < wisdom q) \<and> \<not> (wisdom large < shared)"
using assms by (metis less_irrefl)

lemma the_unchanging_reach_of_wisdom_excludes_successive_abandonment_without_implying_inertness:
  fixes wisdom stone :: "'being"
    and start finish :: "'place"
    and reachesBefore reachesAfter :: "'being \<Rightarrow> 'place \<Rightarrow> bool"
    and localMotion active inert :: "'being \<Rightarrow> bool"
  assumes rock: "reachesAfter stone start \<and> reachesAfter stone finish"
    and everywhere: "\<forall>p. reachesAfter wisdom p"
    and departure: "\<forall>b. localMotion b \<longrightarrow> (\<exists>p. reachesBefore b p \<and> \<not> reachesAfter b p)"
    and working: "active wisdom"
    and inactivity: "\<forall>b. inert b \<longrightarrow> \<not> active b"
  shows "(reachesAfter stone start \<and> reachesAfter stone finish) \<and> (reachesAfter wisdom start \<and> reachesAfter wisdom finish \<and> \<not> localMotion wisdom) \<and> \<not> inert wisdom \<and> \<not> (\<forall>b. \<not> localMotion b \<longrightarrow> inert b)"
using assms by blast

lemma being_a_temple_of_god_neither_makes_the_temple_his_spatial_container_nor_makes_god_a_place:
  fixes god temple :: "'being"
    and contains presentTo :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and isTemple isPlace bodily dimensional :: "'being \<Rightarrow> bool"
  assumes shrine: "isTemple temple"
    and indwelling: "\<forall>t. isTemple t \<longrightarrow> presentTo god t"
    and enclosure: "\<forall>t x. contains t x \<longrightarrow> bodily x"
    and space: "\<forall>x. isPlace x \<longrightarrow> dimensional x"
    and incorporeal: "\<not> bodily god"
    and unextended: "\<not> dimensional god"
  shows "(presentTo god temple \<and> \<not> contains temple god) \<and> \<not> isPlace god \<and> \<not> (\<forall>t. isTemple t \<longrightarrow> contains t god)"
using assms by blast

lemma the_beginning_and_end_of_presence_to_a_created_terminus_can_both_follow_from_changes_on_the_created_side:
  fixes newPlace lostPlace :: "'place"
    and before after :: "'stage"
    and existsAt present :: "'stage \<Rightarrow> 'place \<Rightarrow> bool"
    and departs :: "bool"
  assumes begins: "\<not> existsAt before newPlace \<and> existsAt after newPlace"
    and ends: "existsAt before lostPlace \<and> \<not> existsAt after lostPlace"
    and account: "\<forall>t p. present t p \<longleftrightarrow> existsAt t p"
    and motion: "departs \<longrightarrow> (\<exists>p. existsAt after p \<and> present before p \<and> \<not> present after p)"
  shows "(\<not> present before newPlace \<and> present after newPlace) \<and> (present before lostPlace \<and> \<not> present after lostPlace) \<and> \<not> departs"
using assms by blast

lemma gabriels_external_ministry_may_change_location_while_his_contemplation_of_god_continues:
  fixes before after :: "'stage"
    and old newPlace :: "'place"
    and serves :: "'stage \<Rightarrow> 'place \<Rightarrow> bool"
    and godPresent :: "'place \<Rightarrow> bool"
    and contemplates :: "'stage \<Rightarrow> bool"
  assumes origin: "serves before old \<and> \<not> serves before newPlace"
    and destination: "serves after newPlace"
    and everywhere: "\<forall>p. godPresent p"
    and assistance: "\<forall>t p. serves t p \<longrightarrow> godPresent p \<longrightarrow> contemplates t"
  shows "(contemplates before \<and> contemplates after) \<and> (\<not> serves before newPlace \<and> serves after newPlace) \<and> \<not> (\<forall>p. \<not> serves before p \<longrightarrow> serves after p \<longrightarrow> \<not> contemplates after)"
using assms by blast

lemma returning_from_ubiquity_to_foreknowledge_keeps_the_eternal_object_and_the_unmade_fault_in_different_ranges:
  fixes god wrong :: "'object"
    and known future foreknown authored :: "'object \<Rightarrow> bool"
  assumes self: "known god"
    and eternal: "\<not> future god"
    and range: "\<forall>x. foreknown x \<longrightarrow> future x"
    and completeness: "\<forall>x. future x \<longrightarrow> foreknown x"
    and later: "future wrong"
    and evil: "\<not> authored wrong"
  shows "(known god \<and> \<not> foreknown god) \<and> (foreknown wrong \<and> \<not> authored wrong) \<and> \<not> (\<forall>x. known x \<longrightarrow> foreknown x) \<and> \<not> (\<forall>x. foreknown x \<longrightarrow> authored x)"
proof -
  note p = an_eternal_object_of_self_knowledge_lies_outside_foreknowledge_even_when_every_future_is_known[where god=god and known=known and future=future and foreknown=foreknown, OF self eternal range completeness]
  show ?thesis using p completeness later evil by blast
qed

lemma two_inseparable_conditions_for_a_future_event_and_its_true_prediction_do_not_by_themselves_establish_either_efficient_cause:
  fixes actual :: "'order"
    and wrong :: "'event"
    and act :: "'reality"
    and outcome forecast :: "'order \<Rightarrow> 'event \<Rightarrow> bool"
    and produces :: "'reality \<Rightarrow> 'event \<Rightarrow> bool"
    and causesKnowledge :: "'event \<Rightarrow> 'reality \<Rightarrow> bool"
    and created :: "'reality \<Rightarrow> bool"
    and authored :: "'event \<Rightarrow> bool"
  assumes factive: "\<forall>w e. forecast w e \<longrightarrow> outcome w e"
    and complete: "\<forall>w e. outcome w e \<longrightarrow> forecast w e"
    and happens: "outcome actual wrong"
    and agency: "\<forall>e. produces act e \<longrightarrow> authored e"
    and fault: "\<not> authored wrong"
    and derivation: "\<forall>x. causesKnowledge wrong x \<longrightarrow> created x"
    and uncreated: "\<not> created act"
  shows "(\<forall>w e. forecast w e \<longleftrightarrow> outcome w e) \<and> (outcome actual wrong \<and> forecast actual wrong) \<and> \<not> produces act wrong \<and> \<not> causesKnowledge wrong act"
using assms by blast

lemma the_succession_of_times_in_the_work_of_the_divine_art_does_not_add_a_new_item_of_knowledge_to_its_author:
  fixes earlier later :: "'stage"
    and outcome :: "'stage \<Rightarrow> 'state"
    and knowledge :: "'stage \<Rightarrow> 'stage \<Rightarrow> 'state"
  assumes change: "outcome earlier \<noteq> outcome later"
    and art: "\<forall>t s. knowledge t s = outcome s"
  shows "(knowledge earlier earlier \<noteq> knowledge earlier later) \<and> (knowledge earlier later = knowledge later later) \<and> (\<forall>s. knowledge earlier s = knowledge later s) \<and> \<not> (\<forall>s t. outcome s \<noteq> outcome t \<longrightarrow> knowledge s t \<noteq> knowledge t t)"
using assms by metis

lemma origens_judas_illustration_distinguishes_the_subjects_willed_treason_from_its_prior_announcement:
  fixes actual better :: "'order"
    and judas :: "'person"
    and betray imitate :: "'act"
    and chooses reports :: "'order \<Rightarrow> 'person \<Rightarrow> 'act"
    and known joined predestined :: "'person \<Rightarrow> bool"
  assumes accuracy: "\<forall>w p. reports w p = chooses w p"
    and prophecy: "reports actual judas = betray"
    and possibility: "chooses better judas = imitate"
    and difference: "betray \<noteq> imitate"
    and awareness: "\<forall>p. known p"
    and election: "\<forall>p. joined p \<longrightarrow> predestined p"
    and exception: "\<not> predestined judas"
  shows "(chooses actual judas = betray \<and> reports better judas = imitate) \<and> \<not> (\<forall>w. reports w judas = betray) \<and> (known judas \<and> \<not> joined judas) \<and> \<not> (\<forall>p. known p \<longrightarrow> predestined p)"
proof -
  note p = a_prediction_identifying_the_agent_tracks_that_persons_choice_in_the_alternative_where_good_is_chosen[where actual=actual and better=better and agent=judas and fault=betray and good=imitate and choice=chooses and forecast=reports, OF accuracy prophecy possibility difference]
  note q = the_foreknowledge_of_those_joined_in_love_in_romans_eight_has_a_narrower_extension_than_divine_awareness[where oneWhoStrays=judas and known=known and joined=joined and predestined=predestined, OF awareness election exception]
  show ?thesis using p q by blast
qed

lemma lombards_reconciliation_restricts_augustines_causal_language_to_works_approved_and_disposed_by_their_author:
  fixes good wrong :: "'work"
    and known approved disposed made judged :: "'work \<Rightarrow> bool"
  assumes plan: "known good \<and> approved good \<and> disposed good"
    and execution: "\<forall>x. known x \<longrightarrow> approved x \<longrightarrow> disposed x \<longrightarrow> made x"
    and verdict: "judged wrong"
    and justice: "\<forall>x. judged x \<longrightarrow> known x"
    and fault: "\<not> approved wrong"
    and authorship: "\<forall>x. made x \<longrightarrow> approved x"
  shows "(\<exists>x. known x \<and> made x) \<and> (\<exists>x. known x \<and> \<not> made x) \<and> \<not> (\<forall>x. known x \<longrightarrow> made x) \<and> \<not> (\<forall>x. known x \<longrightarrow> approved x)"
proof -
  note p = knowing_a_good_as_willed_and_disposed_and_knowing_a_judged_fault_have_different_causal_scope[where work=good and fault=wrong and known=known and approved=approved and disposed=disposed and made=made and judged=judged, OF plan execution verdict justice fault authorship]
  show ?thesis using p by blast
qed

lemma the_inability_to_believe_ascribed_to_an_unwilling_subject_does_not_make_the_prior_prophecy_a_coercive_agent:
  fixes actual willing :: "'order"
    and agent :: "'person"
    and refuse believe :: "'act"
    and choice forecast :: "'order \<Rightarrow> 'person \<Rightarrow> 'act"
    and refusalInability :: "'order \<Rightarrow> bool"
  assumes accuracy: "\<forall>w p. forecast w p = choice w p"
    and actualReport: "forecast actual agent = refuse"
    and otherChoice: "choice willing agent = believe"
    and different: "refuse \<noteq> believe"
    and reading: "\<forall>w. refusalInability w \<longleftrightarrow> choice w agent = refuse"
  shows "(refusalInability actual \<and> \<not> refusalInability willing) \<and> (forecast willing agent = believe \<and> forecast willing agent \<noteq> refuse) \<and> \<not> (\<forall>w. refusalInability w)"
proof -
  note p = a_prediction_identifying_the_agent_tracks_that_persons_choice_in_the_alternative_where_good_is_chosen[where actual=actual and better=willing and agent=agent and fault=refuse and good=believe and choice=choice and forecast=forecast, OF accuracy actualReport otherChoice different]
  show ?thesis using p reading otherChoice different by metis
qed

lemma different_outcomes_across_two_possible_orders_do_not_require_a_change_of_the_actually_held_prediction_over_time:
  fixes actual other :: "'order"
    and before after :: "'stage"
    and deed :: "'order \<Rightarrow> 'outcome"
    and prediction :: "'order \<Rightarrow> 'stage \<Rightarrow> 'outcome"
  assumes alternative: "deed actual \<noteq> deed other"
    and truth: "\<forall>w t. prediction w t = deed w"
  shows "(prediction actual before \<noteq> prediction other before) \<and> (prediction actual before = prediction actual after) \<and> \<not> (\<exists>w s t. prediction w s \<noteq> prediction w t) \<and> \<not> (\<exists>w t. prediction w t \<noteq> deed w)"
using assms by metis

lemma the_omission_of_the_actual_reading_and_the_absence_of_an_unforeseen_event_can_be_true_together:
  fixes actual :: "'order"
    and reading :: "'event"
    and happens foreknown :: "'order \<Rightarrow> 'event \<Rightarrow> bool"
    and withheld :: "'order \<Rightarrow> bool"
  assumes sound: "\<forall>w e. foreknown w e \<longrightarrow> happens w e"
    and full: "\<forall>w e. happens w e \<longrightarrow> foreknown w e"
    and reads: "happens actual reading"
    and canWithhold: "\<exists>w. withheld w"
    and prevents: "\<forall>w. withheld w \<longrightarrow> \<not> happens w reading"
  shows "(foreknown actual reading \<and> happens actual reading) \<and> (\<exists>w. \<not> happens w reading \<and> \<not> foreknown w reading) \<and> \<not> (\<exists>w e. happens w e \<and> \<not> foreknown w e) \<and> \<not> (\<exists>w e. foreknown w e \<and> \<not> happens w e)"
proof -
  note p = the_joint_reading_of_all_events_being_foreknown_is_compatible_with_an_alternative_without_this_event[where actual=actual and reading=reading and occurs=happens and foreknown=foreknown and withheld=withheld, OF sound full reads canWithhold prevents]
  show ?thesis using p reads sound by blast
qed

end
