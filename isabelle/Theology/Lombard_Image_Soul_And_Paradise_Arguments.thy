theory Lombard_Image_Soul_And_Paradise_Arguments
  imports Lombard_Firmament_And_Sabbath_Arguments
begin

lemma the_addressee_sharing_the_speakers_image_cannot_be_an_angel:
  fixes speaker :: "'person"
    and speaks angel :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and model :: "'nature"
  assumes plural: "\<exists>p. speaks p \<and> p \<noteq> speaker"
    and oneImage: "\<forall>p. speaks p \<longrightarrow> nature p = model"
    and address: "speaks speaker"
    and otherNature: "\<forall>p. angel p \<longrightarrow> nature p \<noteq> nature speaker"
  shows "\<exists>p. speaks p \<and> p \<noteq> speaker \<and> \<not> angel p"
proof -
  have one: "\<And>p. speaks p \<Longrightarrow> nature p = model" using oneImage by blast
  obtain p where voice: "speaks p" and distinct: "p \<noteq> speaker" and equal: "nature p = nature speaker"
    using genesis_plural_and_one_image[where speaks=speaks and speaker=speaker and nature=nature and model=model, OF plural one address] by blast
  show ?thesis using voice distinct equal otherNature by blast
qed

lemma being_made_to_the_image_does_not_exclude_being_called_an_image:
  fixes human son :: "'subject"
    and image madeTo :: "'subject \<Rightarrow> bool"
  assumes genesis: "madeTo human"
    and paul: "image human"
    and creature: "human \<noteq> son"
  shows "(\<exists>x. madeTo x \<and> image x) \<and> \<not> (\<forall>x. image x \<longrightarrow> x = son)"
  using assms by metis

lemma image_may_name_the_bearer_of_what_represents_the_exemplar:
  fixes bearer portrait exemplar :: "'subject"
    and contains represents namedImage :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes within: "contains bearer portrait"
    and likeness: "represents portrait exemplar"
    and distinct: "bearer \<noteq> portrait"
    and denomination: "\<forall>x y z. contains x y \<longrightarrow> represents y z \<longrightarrow> namedImage x z"
  shows "\<exists>y. y \<noteq> bearer \<and> represents y exemplar \<and> namedImage bearer exemplar"
  using assms by metis

lemma a_spiritual_creator_needs_no_bodily_organ_for_the_giving_of_life:
  fixes god :: "'agent"
    and has :: "'agent \<Rightarrow> 'organ \<Rightarrow> bool"
    and givesLife usesOrgan :: "'agent \<Rightarrow> bool"
  assumes spirit: "\<forall>organ. \<not> has god organ"
    and instrument: "\<forall>x. usesOrgan x \<longrightarrow> (\<exists>organ. has x organ)"
    and breath: "givesLife god"
  shows "givesLife god \<and> \<not> usesOrgan god"
  using assms by metis

lemma the_rule_for_later_souls_does_not_settle_the_time_of_adams_soul:
  fixes prior within :: "'reading"
    and adam :: "'soul"
    and later :: "'soul \<Rightarrow> bool"
    and inBody :: "'reading \<Rightarrow> 'soul \<Rightarrow> bool"
  assumes common: "\<forall>s. later s \<longrightarrow> inBody prior s \<and> inBody within s"
    and early: "\<not> inBody prior adam"
    and embodied: "inBody within adam"
  shows "(\<forall>s. later s \<longrightarrow> (inBody prior s \<longleftrightarrow> inBody within s)) \<and> \<not> (\<forall>s. inBody within s \<longrightarrow> inBody prior s)"
  using assms by metis

lemma the_lower_causal_course_does_not_necessitate_the_first_mans_formation:
  fixes mature gradual :: "'effect"
    and foreseen occurs lower :: "'effect \<Rightarrow> bool"
  assumes known: "foreseen mature"
    and factive: "\<forall>e. foreseen e \<longrightarrow> occurs e"
    and course: "lower gradual"
    and exclusive: "occurs mature \<longrightarrow> \<not> occurs gradual"
  shows "occurs mature \<and> \<not> (\<forall>e. lower e \<longrightarrow> occurs e)"
  using assms by metis

lemma the_tree_of_knowledge_changes_experience_without_first_teaching_the_distinction:
  fixes before after :: "'stage"
    and discerns experienced :: "'stage \<Rightarrow> bool"
  assumes prudence: "discerns before"
    and innocent: "\<not> experienced before"
    and fall: "experienced after"
  shows "before \<noteq> after \<and> \<not> (\<forall>t. discerns t \<longrightarrow> experienced t)"
  using assms by metis

lemma the_counterfactual_effect_of_disobedience_can_supply_the_trees_name:
  fixes obedient forbidden :: "'course"
    and touches learns :: "'course \<Rightarrow> bool"
  assumes abstains: "\<not> touches obedient"
    and usurps: "touches forbidden"
    and effect: "\<forall>c. touches c \<longrightarrow> learns c"
  shows "\<not> touches obedient \<and> (\<exists>c. touches c \<and> learns c)"
  using assms by metis

lemma a_garden_can_be_both_the_place_of_adam_and_a_figure_of_the_church:
  fixes garden church :: "'reality"
    and placeOfAdam :: "'reality \<Rightarrow> bool"
    and figures :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes location: "placeOfAdam garden"
    and typeOfChurch: "figures garden church"
  shows "\<not> (\<forall>p. placeOfAdam p \<longrightarrow> \<not> figures p church) \<and> \<not> (\<forall>p. figures p church \<longrightarrow> \<not> placeOfAdam p)"
  using assms by metis

lemma the_breathing_analogy_requires_a_transfer_of_material_origin_from_human_to_divine_breath:
  fixes man god :: "'agent"
    and breath soul :: "'effect"
    and producedFrom :: "'effect \<Rightarrow> 'agent \<Rightarrow> bool"
    and makes :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes example: "producedFrom breath man"
    and giver: "makes god soul"
    and reading: "\<not> producedFrom soul god"
  shows "(producedFrom breath man \<and> makes god soul) \<and> \<not> (producedFrom breath man \<longrightarrow> makes god soul \<longrightarrow> producedFrom soul god)"
  using assms by metis

lemma the_figurative_reading_resolves_the_breath_of_life_into_gods_making_the_human_soul:
  fixes god :: "'agent"
    and breathOfLife soul :: "'effect"
    and breath :: "'effect \<Rightarrow> bool"
    and makes :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
    and breathingReading :: "bool"
  assumes isaiah: "\<forall>x. breath x \<longrightarrow> makes god x"
    and life: "breath breathOfLife"
    and designation: "breathOfLife = soul"
    and figure: "breathingReading \<longleftrightarrow> makes god breathOfLife"
  shows "breathingReading \<and> makes god soul"
  using assms by metis

lemma fallibility_compulsion_and_change_each_exclude_the_souls_being_a_portion_of_deity:
  fixes soul :: "'being"
    and divinePortion deceivable compellable mutable :: "'being \<Rightarrow> bool"
  assumes inerrancy: "\<forall>x. divinePortion x \<longrightarrow> \<not> deceivable x"
    and impassibility: "\<forall>x. divinePortion x \<longrightarrow> \<not> compellable x"
    and immutable: "\<forall>x. divinePortion x \<longrightarrow> \<not> mutable x"
  shows "(deceivable soul \<longrightarrow> \<not> divinePortion soul) \<and> (compellable soul \<longrightarrow> \<not> divinePortion soul) \<and> (mutable soul \<longrightarrow> \<not> divinePortion soul)"
proof -
  have changed: "mutable soul \<Longrightarrow> \<not> divinePortion soul"
    by (rule mutable_soul_cannot_be_a_share_of_immutable_deity[where soul=soul and mutable=mutable and divinePortion=divinePortion, OF _ immutable])
  show ?thesis using inerrancy impassibility changed by blast
qed

lemma being_made_by_god_leaves_open_the_question_of_material_until_the_creation_premise_is_supplied:
  fixes god :: "'agent"
    and divineSubstance :: "'matter"
    and soul :: "'effect"
    and makes :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
    and fromMatter :: "'effect \<Rightarrow> 'matter \<Rightarrow> bool"
    and existsFromNothing :: "'effect \<Rightarrow> bool"
  assumes creation: "makes god soul"
    and noMaterial: "\<not> (\<exists>m. fromMatter soul m)"
    and sense: "\<forall>x. existsFromNothing x \<longleftrightarrow> (makes god x \<and> \<not> (\<exists>m. fromMatter x m))"
  shows "existsFromNothing soul \<and> \<not> fromMatter soul divineSubstance \<and> makes god soul"
  using assms by metis

lemma what_is_unusual_to_observers_can_be_within_a_creatures_capacity_without_being_necessitated_by_its_ordinary_course:
  fixes mature gradual :: "'effect"
    and foreseen occurs ordinary receptive :: "'effect \<Rightarrow> bool"
  assumes known: "foreseen mature"
    and factive: "\<forall>e. foreseen e \<longrightarrow> occurs e"
    and course: "ordinary gradual"
    and different: "occurs mature \<longrightarrow> \<not> occurs gradual"
    and capacity: "receptive mature"
  shows "(occurs mature \<and> receptive mature) \<and> \<not> (\<forall>e. ordinary e \<longrightarrow> occurs e)"
proof -
 have contrast: "occurs mature \<and> \<not> (\<forall>e. ordinary e \<longrightarrow> occurs e)"
  by (rule the_lower_causal_course_does_not_necessitate_the_first_mans_formation[where mature=mature and gradual=gradual and foreseen=foreseen and occurs=occurs and lower=ordinary, OF known factive course different])
 show ?thesis using contrast capacity by blast
qed

lemma placement_in_paradise_can_mark_a_granted_condition_after_the_creation_of_the_man:
  fixes formation admission :: "'stage"
    and existsHuman inGarden :: "'stage \<Rightarrow> bool"
  assumes formed: "existsHuman formation"
    and placed: "inGarden admission"
    and transition: "\<not> inGarden formation"
  shows "formation \<noteq> admission \<and> (\<exists>t. existsHuman t \<and> \<not> inGarden t) \<and> \<not> (\<forall>t. existsHuman t \<longrightarrow> inGarden t)"
  using assms by blast

lemma the_personal_reading_of_image_and_likeness_requires_different_possessive_scopes:
  fixes human son father :: "'subject"
    and imageNoun likenessNoun :: "'noun"
    and possessor :: "'noun \<Rightarrow> 'subject \<Rightarrow> bool"
    and image madeTo :: "'subject \<Rightarrow> bool"
  assumes distinct: "human \<noteq> son"
    and genesis: "madeTo human"
    and paul: "image human"
    and singular: "possessor imageNoun father \<and> \<not> possessor imageNoun son"
    and plural: "possessor likenessNoun father \<and> possessor likenessNoun son"
  shows "imageNoun \<noteq> likenessNoun \<and> \<not> (\<forall>person. possessor imageNoun person \<longleftrightarrow> possessor likenessNoun person) \<and> (\<exists>x. madeTo x \<and> image x) \<and> \<not> (\<forall>x. image x \<longrightarrow> x = son)"
proof -
 have humanImage: "(\<exists>x. madeTo x \<and> image x) \<and> \<not> (\<forall>x. image x \<longrightarrow> x = son)"
   by (rule being_made_to_the_image_does_not_exclude_being_called_an_image[where human=human and son=son and image=image and madeTo=madeTo, OF genesis paul distinct])
 show ?thesis using singular plural humanImage by metis
qed

lemma identifying_the_planting_with_the_day_of_vegetation_does_not_put_it_before_the_creation_of_the_earth:
  fixes earth vegetation planting placement :: "'event"
    and before :: "'event \<Rightarrow> 'event \<Rightarrow> bool"
  assumes order: "\<forall>x y z. before x y \<longrightarrow> before y z \<longrightarrow> before x z"
    and strict: "\<forall>x. \<not> before x x"
    and earthFirst: "before earth vegetation"
    and humanLater: "before vegetation placement"
    and bede: "planting = vegetation"
  shows "(before earth planting \<and> before planting placement) \<and> \<not> before planting earth \<and> \<not> (planting = placement)"
  using assms by metis

lemma the_direction_in_the_old_translation_does_not_supply_the_height_needed_in_the_glosss_flood_argument:
  fixes garden lowEast :: "'site"
    and eastern atLunarHeight aboveFlood flooded :: "'site \<Rightarrow> bool"
  assumes orientation: "eastern garden"
    and high: "atLunarHeight garden \<longrightarrow> aboveFlood garden"
    and level: "\<forall>p. aboveFlood p \<longrightarrow> \<not> flooded p"
    and testSite: "eastern lowEast \<and> flooded lowEast"
  shows "(eastern garden \<and> (atLunarHeight garden \<longrightarrow> \<not> flooded garden)) \<and> \<not> (\<forall>p. eastern p \<longrightarrow> \<not> flooded p) \<and> \<not> (\<forall>p. eastern p \<longrightarrow> aboveFlood p)"
  using assms by metis

lemma a_real_place_of_habitation_can_share_a_quality_of_the_heavens_without_extending_to_the_lunar_sphere:
  fixes garden church :: "'reality"
    and dwelling :: "'reality \<Rightarrow> bool"
    and figures :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
    and reachesMoon crossesFire evenAir likeHeaven middleAir :: "'reality \<Rightarrow> bool"
  assumes gardenHome: "dwelling garden"
    and figure: "figures garden church"
    and physical: "\<forall>p. reachesMoon p \<longrightarrow> crossesFire p"
    and fire: "\<forall>p. crossesFire p \<longrightarrow> \<not> dwelling p"
    and temper: "evenAir garden"
    and likeness: "\<forall>p. evenAir p \<longrightarrow> likeHeaven p"
    and fit: "\<forall>p. middleAir p \<longrightarrow> \<not> dwelling p"
  shows "(dwelling garden \<and> figures garden church \<and> likeHeaven garden) \<and> \<not> reachesMoon garden \<and> \<not> middleAir garden \<and> \<not> (\<forall>p. figures p church \<longrightarrow> \<not> dwelling p)"
proof -
 note both = a_garden_can_be_both_the_place_of_adam_and_a_figure_of_the_church[where garden=garden and church=church and placeOfAdam=dwelling and figures=figures, OF gardenHome figure]
 show ?thesis using both gardenHome figure physical fire temper likeness fit by blast
qed

lemma the_name_of_the_tree_of_life_can_designate_a_bodily_benefit_whose_power_is_received_as_a_gift:
  fixes life :: "'tree"
    and granted preservesBody signifiesLife namedForBenefit :: "'tree \<Rightarrow> bool"
  assumes gift: "granted life"
    and efficacy: "\<forall>t. granted t \<longrightarrow> preservesBody t"
    and naming: "\<forall>t. preservesBody t \<longrightarrow> namedForBenefit t"
    and figure: "signifiesLife life"
  shows "(namedForBenefit life \<and> granted life \<and> preservesBody life \<and> signifiesLife life) \<and> \<not> (\<forall>t. signifiesLife t \<longrightarrow> \<not> preservesBody t) \<and> \<not> (\<forall>t. namedForBenefit t \<longrightarrow> \<not> granted t)"
  using assms by metis

lemma the_poison_the_neighbors_money_and_the_forbidden_fruit_distinguish_three_grounds_of_harm:
  fixes herb money fruit :: "'thing"
    and harmsTaker harmsOwner prohibitedTaken guilty :: "'thing \<Rightarrow> bool"
  assumes poison: "harmsTaker herb"
    and property: "\<not> harmsTaker money \<and> harmsOwner money"
    and innocuous: "\<not> harmsTaker fruit \<and> \<not> harmsOwner fruit"
    and breach: "prohibitedTaken fruit"
    and accountable: "\<forall>t. prohibitedTaken t \<longrightarrow> guilty t"
  shows "(herb \<noteq> money \<and> money \<noteq> fruit \<and> herb \<noteq> fruit) \<and> guilty fruit \<and> \<not> (\<forall>t. guilty t \<longrightarrow> harmsTaker t \<or> harmsOwner t)"
  using assms by metis

lemma understanding_a_loss_through_its_known_opposite_does_not_require_having_undergone_the_loss:
  fixes before after :: "'stage"
    and discerns experienced knowsLife graspsLoss :: "'stage \<Rightarrow> bool"
  assumes life: "knowsLife before"
    and opposite: "\<forall>t. knowsLife t \<longrightarrow> graspsLoss t"
    and intelligible: "\<forall>t. graspsLoss t \<longrightarrow> discerns t"
    and innocent: "\<not> experienced before"
    and fall: "experienced after"
  shows "(graspsLoss before \<and> \<not> experienced before) \<and> before \<noteq> after \<and> \<not> (\<forall>t. discerns t \<longrightarrow> experienced t) \<and> \<not> (\<forall>t. graspsLoss t \<longrightarrow> experienced t)"
proof -
 have loss: "graspsLoss before" using life opposite by blast
 have knowledge: "discerns before" using loss intelligible by blast
 note stages = the_tree_of_knowledge_changes_experience_without_first_teaching_the_distinction[where before=before and after=after and discerns=discerns and experienced=experienced, OF knowledge innocent fall]
 show ?thesis using stages loss innocent by blast
qed

lemma the_prior_creation_of_adams_soul_is_a_conditional_reading_even_where_the_rule_for_other_souls_is_settled:
  fixes prior within :: "'reading"
    and adam :: "'soul"
    and later :: "'soul \<Rightarrow> bool"
    and inBody :: "'reading \<Rightarrow> 'soul \<Rightarrow> bool"
    and considered firmlyAsserted :: "'reading \<Rightarrow> bool"
  assumes common: "\<forall>s. later s \<longrightarrow> inBody prior s \<and> inBody within s"
    and early: "\<not> inBody prior adam"
    and embodied: "inBody within adam"
    and conjecture: "considered prior"
    and reservation: "\<not> firmlyAsserted prior"
  shows "(\<forall>s. later s \<longrightarrow> (inBody prior s \<longleftrightarrow> inBody within s)) \<and> \<not> (\<forall>s. inBody within s \<longrightarrow> inBody prior s) \<and> \<not> (\<forall>r. considered r \<longrightarrow> firmlyAsserted r)"
proof -
 note two = the_rule_for_later_souls_does_not_settle_the_time_of_adams_soul[where prior=prior and within=within and adam=adam and later=later and inBody=inBody, OF common early embodied]
 show ?thesis using two conjecture reservation by blast
qed

lemma a_natural_inclination_to_bodily_life_supplies_neither_a_prior_merit_nor_a_natural_inclination_to_live_badly:
  fixes entry badChoice :: "'act"
    and natural beforeBirth throughBody accountable perverse :: "'act \<Rightarrow> bool"
  assumes inclination: "natural entry \<and> beforeBirth entry"
    and time: "\<forall>act. beforeBirth act \<longrightarrow> \<not> throughBody act"
    and judicialRule: "\<forall>act. accountable act \<longrightarrow> throughBody act"
    and fault: "perverse badChoice"
    and disorder: "\<forall>act. perverse act \<longrightarrow> \<not> natural act"
  shows "(natural entry \<and> \<not> accountable entry) \<and> (perverse badChoice \<and> \<not> natural badChoice) \<and> entry \<noteq> badChoice \<and> \<not> (\<forall>act. natural act \<longrightarrow> accountable act)"
  using assms by metis

lemma on_the_voluntary_entry_hypothesis_foreknowledge_of_a_ruinous_course_cannot_be_assigned_by_default_to_the_incoming_soul:
  fixes ruinous :: "'course"
    and foreseen culpable ruin :: "'course \<Rightarrow> bool"
    and entry :: "bool"
  assumes choice: "entry"
    and caseAtIssue: "culpable ruinous \<and> ruin ruinous"
    and aversion: "\<forall>c. culpable c \<longrightarrow> ruin c \<longrightarrow> foreseen c \<longrightarrow> \<not> entry"
  shows "\<not> foreseen ruinous \<and> \<not> (\<forall>c. culpable c \<longrightarrow> foreseen c) \<and> \<not> (\<forall>c. foreseen c)"
  using assms by metis

lemma a_will_living_justly_by_faith_is_a_counterexample_to_the_necessity_of_foreknowledge_for_goodness:
  fixes believer :: "'person"
    and livesByFaith just foresighted ableToChoose :: "'person \<Rightarrow> bool"
  assumes faith: "livesByFaith believer"
    and goodWill: "just believer"
    and ignorance: "\<not> foresighted believer"
    and choice: "\<forall>p. livesByFaith p \<longrightarrow> just p \<longrightarrow> ableToChoose p"
  shows "(\<exists>p. livesByFaith p \<and> just p \<and> ableToChoose p \<and> \<not> foresighted p) \<and> \<not> (\<forall>p. just p \<longrightarrow> foresighted p) \<and> \<not> (\<forall>p. ableToChoose p \<longrightarrow> foresighted p)"
  using assms by metis

lemma a_personal_interpretation_can_remain_unrefuted_while_the_witnesses_favor_the_created_image_in_the_human_being:
  fixes personal created :: "'reading"
    and witnesses :: "'witness \<Rightarrow> 'reading \<Rightarrow> bool"
    and refuted :: "'reading \<Rightarrow> bool"
  assumes openCase: "\<not> refuted personal"
    and unsupported: "\<not> (\<exists>w. witnesses w personal)"
    and positive: "\<exists>w. witnesses w created"
  shows "(personal \<noteq> created \<and> \<not> refuted personal) \<and> \<not> (\<forall>r. (\<not> (\<exists>w. witnesses w r)) \<longrightarrow> refuted r) \<and> (\<exists>w. witnesses w created \<and> \<not> witnesses w personal)"
  using assms by metis

lemma the_upright_body_can_indicate_the_rational_images_orientation_without_being_the_ground_of_the_divine_image:
  fixes human mind posture exemplar :: "'subject"
    and contains represents namedImage indicates :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes within: "contains human mind"
    and likeness: "represents mind exemplar"
    and distinct: "human \<noteq> mind"
    and denomination: "\<forall>x y z. contains x y \<longrightarrow> represents y z \<longrightarrow> namedImage x z"
    and sign: "indicates posture mind"
    and shape: "\<not> represents posture exemplar"
  shows "(\<exists>y. y \<noteq> human \<and> represents y exemplar \<and> namedImage human exemplar) \<and> (indicates posture mind \<and> posture \<noteq> mind) \<and> \<not> (\<forall>x. indicates x mind \<longrightarrow> represents x exemplar)"
proof -
 note bearer = image_may_name_the_bearer_of_what_represents_the_exemplar[where bearer=human and portrait=mind and exemplar=exemplar and contains=contains and represents=represents and namedImage=namedImage, OF within likeness distinct denomination]
 show ?thesis using bearer sign likeness shape by metis
qed

lemma the_history_and_typology_of_adam_defeat_a_rule_excluding_figures_from_the_history_of_paradise:
  fixes adam christ garden church :: "'reality"
    and narratedAsLived historical placeOfAdam :: "'reality \<Rightarrow> bool"
    and figures :: "'reality \<Rightarrow> 'reality \<Rightarrow> bool"
  assumes life: "narratedAsLived adam"
    and receive: "\<forall>x. narratedAsLived x \<longrightarrow> historical x"
    and paul: "figures adam christ"
    and placement: "placeOfAdam garden"
    and typology: "figures garden church"
  shows "(historical adam \<and> figures adam christ) \<and> \<not> (\<forall>x y. figures x y \<longrightarrow> \<not> historical x) \<and> \<not> (\<forall>p. figures p church \<longrightarrow> \<not> placeOfAdam p) \<and> \<not> (\<forall>p. placeOfAdam p \<longrightarrow> \<not> figures p church)"
proof -
 note bothReadings = a_garden_can_be_both_the_place_of_adam_and_a_figure_of_the_church[where garden=garden and church=church and placeOfAdam=placeOfAdam and figures=figures, OF placement typology]
 show ?thesis using bothReadings receive life paul by blast
qed

lemma an_event_unusual_in_ordinary_experience_cannot_on_that_ground_mark_the_start_of_genesis_history_after_the_expulsion:
  fixes placement enoch birth :: "'event"
    and afterExpulsion routine acceptedHistory :: "'event \<Rightarrow> bool"
  assumes earlier: "\<not> afterExpulsion placement"
    and later: "afterExpulsion enoch \<and> afterExpulsion birth"
    and strange: "\<not> routine enoch \<and> \<not> routine birth"
    and concession: "\<forall>x. afterExpulsion x \<longrightarrow> acceptedHistory x"
  shows "(acceptedHistory enoch \<and> acceptedHistory birth) \<and> (placement \<noteq> enoch \<and> placement \<noteq> birth) \<and> \<not> (\<forall>x. \<not> routine x \<longrightarrow> \<not> acceptedHistory x)"
  using assms by metis

lemma an_unprecedented_first_formation_does_not_justify_denying_the_formation_of_the_garden:
  fixes world adam garden :: "'event"
    and firstFormation repeated accepted :: "'event \<Rightarrow> bool"
  assumes new: " firstFormation world \<and> firstFormation adam \<and> firstFormation garden"
    and single: "\<not> repeated world \<and> \<not> repeated adam"
    and granted: "accepted world \<and> accepted adam"
  shows "(\<exists>x. firstFormation x \<and> \<not> repeated x \<and> accepted x) \<and> (firstFormation garden \<and> \<not> (\<forall>x. firstFormation x \<longrightarrow> \<not> repeated x \<longrightarrow> \<not> accepted x))"
  using assms by metis

lemma the_two_works_of_one_creator_in_genesis_differ_in_whether_a_material_source_can_be_assigned:
  fixes god :: "'agent"
    and earth divineSubstance :: "'matter"
    and body soul :: "'effect"
    and makes :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
    and material :: "'effect \<Rightarrow> 'matter \<Rightarrow> bool"
    and corporeal spiritual :: "'matter \<Rightarrow> bool"
    and exNihilo :: "'effect \<Rightarrow> bool"
  assumes bodyMade: "makes god body"
    and soulMade: "makes god soul"
    and clay: "material body earth"
    and kinds: "\<forall>m. corporeal m \<or> spiritual m"
    and noBody: "\<forall>m. corporeal m \<longrightarrow> \<not> material soul m"
    and noSpirit: "\<forall>m. spiritual m \<longrightarrow> \<not> material soul m"
    and sense: "\<forall>x. exNihilo x \<longleftrightarrow> (makes god x \<and> \<not> (\<exists>m. material x m))"
  shows "(makes god body \<and> makes god soul) \<and> (\<not> exNihilo body \<and> exNihilo soul) \<and> (body \<noteq> soul \<and> \<not> material soul divineSubstance) \<and> \<not> (\<forall>x. makes god x \<longrightarrow> (\<exists>m. material x m))"
proof -
 have noSource: "\<not> (\<exists>m. material soul m)" using kinds noBody noSpirit by blast
 note made = being_made_by_god_leaves_open_the_question_of_material_until_the_creation_premise_is_supplied[where god=god and divineSubstance=divineSubstance and soul=soul and makes=makes and fromMatter=material and existsFromNothing=exNihilo, OF soulMade noSource sense]
 have fromEarth: "\<not> exNihilo body" using sense clay by blast
 show ?thesis using made fromEarth noSource clay bodyMade by blast
qed

lemma the_voice_and_song_conjecture_needs_neither_prior_time_nor_the_conversion_of_an_already_living_soul:
  fixes formable soul :: "'thing"
    and originOf :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and made :: "'thing \<Rightarrow> nat"
    and converted :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and body irrational :: "'thing \<Rightarrow> bool"
  assumes hypothesis: "originOf soul formable"
    and direction: "\<not> originOf formable soul"
    and sameTime: "made formable = made soul"
    and transformation: "\<forall>x. converted x soul \<longrightarrow> body x \<or> irrational x"
    and refusesBody: "\<forall>x. body x \<longrightarrow> \<not> converted x soul"
    and refusesAnimal: "\<forall>x. irrational x \<longrightarrow> \<not> converted x soul"
  shows "(formable \<noteq> soul \<and> made formable = made soul) \<and> \<not> (\<forall>x y. originOf y x \<longrightarrow> made x < made y) \<and> (\<not> (\<exists>x. converted x soul) \<and> \<not> (\<forall>x. originOf soul x \<longrightarrow> converted x soul))"
proof -
 note order = origin_from_a_material_element_does_not_require_an_earlier_time_than_the_formed_thing[where material=formable and formed=soul and fromMaterial=originOf and made=made, OF hypothesis direction sameTime]
 have none: "\<not> (\<exists>x. converted x soul)" using transformation refusesBody refusesAnimal by blast
 show ?thesis using order none hypothesis by blast
qed

lemma the_uncreated_exemplar_and_the_created_likeness_in_the_mind_stand_at_different_ends_of_the_relation_of_portrayal:
  fixes model likeness human :: "'subject"
    and created :: "'subject \<Rightarrow> bool"
    and inMind madeTo :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes uncreated: "\<not> created model"
    and portrait: "madeTo likeness model"
    and direction: "\<forall>x y. madeTo x y \<longrightarrow> created x"
    and internal: "inMind likeness human"
  shows "(created likeness \<and> inMind likeness human \<and> likeness \<noteq> model) \<and> (madeTo likeness model \<and> \<not> madeTo model likeness) \<and> \<not> (\<forall>x y. madeTo x y \<longrightarrow> madeTo y x)"
  using assms by metis

lemma the_pauline_image_predicate_and_the_plural_possessive_make_two_independent_objections_to_restricting_the_image_to_the_son:
  fixes human son father other :: "'subject"
    and image madeTo speaker :: "'subject \<Rightarrow> bool"
    and imageOf :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes genesis: "madeTo human"
    and apostle: "image human"
    and creature: "human \<noteq> son"
    and voice: "speaker other"
    and distinction: "other \<noteq> father"
    and personal: "imageOf son father"
    and uniqueSource: "\<forall>x. imageOf son x \<longrightarrow> x = father"
  shows "(\<exists>x. madeTo x \<and> image x) \<and> \<not> (\<forall>x. image x \<longrightarrow> x = son) \<and> imageOf son father \<and> \<not> (\<forall>x. speaker x \<longrightarrow> imageOf son x)"
proof -
 note pauline = being_made_to_the_image_does_not_exclude_being_called_an_image[where human=human and son=son and image=image and madeTo=madeTo, OF genesis apostle creature]
 have scope: "\<not> (\<forall>x. speaker x \<longrightarrow> imageOf son x)" using distinction uniqueSource voice by blast
 show ?thesis using pauline personal scope by blast
qed

lemma the_immortality_of_the_soul_as_a_created_likeness_does_not_give_it_the_creators_power_to_make_an_immortal_being:
  fixes soul god portrait body :: "'subject"
    and makeImmortal bodilyAction :: "'power"
    and immortal :: "'subject \<Rightarrow> bool"
    and possesses :: "'subject \<Rightarrow> 'power \<Rightarrow> bool"
    and resembles :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes divineLife: "immortal god"
    and createdLife: "immortal soul"
    and divinePower: "possesses god makeImmortal"
    and limited: "\<not> possesses soul makeImmortal"
    and spiritual: "resembles soul god"
    and painting: "resembles portrait body"
    and acts: "possesses body bodilyAction"
    and inert: "\<not> possesses portrait bodilyAction"
  shows "(immortal soul \<and> immortal god \<and> resembles soul god \<and> soul \<noteq> god) \<and> (\<exists>p. possesses god p \<and> \<not> possesses soul p) \<and> (\<exists>p. possesses body p \<and> \<not> possesses portrait p) \<and> \<not> (\<forall>x y p. resembles x y \<longrightarrow> possesses y p \<longrightarrow> possesses x p)"
  using assms by metis

lemma the_image_name_can_reach_a_panel_or_a_coin_while_its_representation_of_the_original_still_depends_on_what_it_bears:
  fixes support mark original :: "'subject"
    and contains represents namedImage :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
    and grounds :: "'subject \<Rightarrow> 'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes within: "contains support mark"
    and likeness: "represents mark original"
    and different: "support \<noteq> mark"
    and denomination: "\<forall>x y z. contains x y \<longrightarrow> represents y z \<longrightarrow> namedImage x z"
    and account: "\<forall>x y z. contains x y \<longrightarrow> represents y z \<longrightarrow> grounds y x z"
    and dependent: "\<forall>x z. namedImage x z \<longrightarrow> (\<exists>y. contains x y \<and> represents y z)"
  shows "(namedImage support original \<and> grounds mark support original) \<and> (\<exists>y. y \<noteq> support \<and> represents y original) \<and> (\<forall>x. (\<not> (\<exists>y. contains x y \<and> represents y original)) \<longrightarrow> \<not> namedImage x original)"
proof -
 note reading = image_may_name_the_bearer_of_what_represents_the_exemplar[where bearer=support and portrait=mark and exemplar=original and contains=contains and represents=represents and namedImage=namedImage, OF within likeness different denomination]
 have gr: "grounds mark support original" using within likeness account by blast
 show ?thesis using reading gr dependent by blast
qed

lemma the_three_persons_named_in_the_reading_of_genesis_share_one_creative_operation_and_one_nature_with_no_angel_as_a_fourth_addressee:
  fixes father son spirit :: "'person"
    and makeHuman :: "'work"
    and participant angel :: "'person \<Rightarrow> bool"
    and nature :: "'person \<Rightarrow> 'nature"
    and model :: "'nature"
    and creation :: "'person \<Rightarrow> 'work"
  assumes three: "participant father \<and> participant son \<and> participant spirit"
    and distinct: "son \<noteq> father"
    and commonAct: "\<forall>x. participant x \<longrightarrow> creation x = makeHuman"
    and commonModel: "\<forall>x. participant x \<longrightarrow> nature x = model"
    and different: "\<forall>x. angel x \<longrightarrow> nature x \<noteq> nature father"
  shows "(creation son = creation father \<and> creation spirit = creation father) \<and> (nature son = nature father \<and> nature spirit = nature father) \<and> (\<forall>x. participant x \<longrightarrow> \<not> angel x) \<and> (\<exists>x. participant x \<and> x \<noteq> father \<and> \<not> angel x)"
proof -
 have plural: "\<exists>x. participant x \<and> x \<noteq> father" using three distinct by blast
 have first: "participant father" using three by blast
 note witness = the_addressee_sharing_the_speakers_image_cannot_be_an_angel[where speaker=father and speaks=participant and angel=angel and nature=nature and model=model, OF plural commonModel first different]
 show ?thesis using witness three commonAct commonModel different by metis
qed

lemma the_three_distributions_of_image_and_likeness_in_the_created_mind_assign_different_grounds_to_the_same_pair_of_names:
  fixes first second third :: "'reading"
    and faculties justice knowledge love otherFeatures essence :: "'ground"
    and imageGround likenessGround :: "'reading \<Rightarrow> 'ground"
  assumes firstPair: "imageGround first = faculties \<and> likenessGround first = justice"
    and secondPair: "imageGround second = knowledge \<and> likenessGround second = love"
    and thirdPair: "imageGround third = otherFeatures \<and> likenessGround third = essence"
    and descriptions: "justice \<noteq> love \<and> justice \<noteq> essence \<and> love \<noteq> essence"
  shows "(first \<noteq> second \<and> first \<noteq> third \<and> second \<noteq> third) \<and> (imageGround first = faculties \<and> likenessGround first = justice) \<and> (imageGround second = knowledge \<and> likenessGround second = love) \<and> (imageGround third = otherFeatures \<and> likenessGround third = essence) \<and> \<not> (\<forall>x y. likenessGround x = likenessGround y)"
  using assms by metis

lemma human_beings_can_be_called_images_of_the_persons_called_image_and_likeness_without_being_identical_to_either_of_them:
  fixes human father son spirit :: "'subject"
    and imageName likenessName :: "'title"
    and owner :: "'title \<Rightarrow> 'subject \<Rightarrow> bool"
    and referent :: "'title \<Rightarrow> 'subject"
    and image madeTo :: "'subject \<Rightarrow> bool"
    and portrays :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes creature: "human \<noteq> son \<and> human \<noteq> spirit"
    and unlike: "son \<noteq> spirit"
    and genesis: "madeTo human"
    and paul: "image human"
    and first: "owner imageName father \<and> \<not> owner imageName son"
    and second: "owner likenessName father \<and> owner likenessName son"
    and titles: "referent imageName = son \<and> referent likenessName = spirit"
    and reading: "portrays human (referent imageName) \<and> portrays human (referent likenessName)"
  shows "(imageName \<noteq> likenessName \<and> referent imageName \<noteq> referent likenessName) \<and> (image human \<and> madeTo human \<and> portrays human son \<and> portrays human spirit) \<and> (human \<noteq> son \<and> human \<noteq> spirit)"
proof -
 note scopes = the_personal_reading_of_image_and_likeness_requires_different_possessive_scopes[where human=human and son=son and father=father and imageNoun=imageName and likenessNoun=likenessName and possessor=owner and image=image and madeTo=madeTo, OF _ genesis paul first second]
 have notSon: "human \<noteq> son" using creature by blast
 show ?thesis using scopes[OF notSon] creature unlike titles reading genesis paul by metis
qed

lemma the_natural_equality_of_the_begotten_image_excludes_the_qualification_to_the_image_that_fits_the_unequal_created_image:
  fixes human son :: "'subject"
    and image equalToExemplar begotten created approaches toImage :: "'subject \<Rightarrow> bool"
  assumes humanTitle: "image human"
    and sonTitle: "image son"
    and unequal: "\<not> equalToExemplar human"
    and birth: "begotten son"
    and equality: "\<forall>x. begotten x \<longrightarrow> equalToExemplar x"
    and creation: "created human \<and> approaches human"
    and fromLikeness: "\<forall>x. created x \<longrightarrow> approaches x \<longrightarrow> \<not> equalToExemplar x \<longrightarrow> toImage x"
    and scope: "\<forall>x. toImage x \<longrightarrow> \<not> equalToExemplar x"
  shows "(image human \<and> toImage human \<and> \<not> equalToExemplar human) \<and> (image son \<and> equalToExemplar son \<and> \<not> toImage son) \<and> \<not> (\<forall>x. image x \<longrightarrow> toImage x)"
proof -
 note earlier = created_image_does_not_entail_equality_with_exemplar[where human=human and son=son and image=image and equalToExemplar=equalToExemplar and begotten=begotten, OF humanTitle unequal birth equality]
 show ?thesis using earlier humanTitle sonTitle unequal creation fromLikeness scope by blast
qed

lemma the_added_alternative_love_of_truth_in_one_witness_preserves_the_distinction_between_knowing_and_loving_an_object:
  fixes shorter longer :: "'witness"
    and virtue truth :: "'object"
    and knowing loving :: "'operation"
    and objectOfLikeness :: "'witness \<Rightarrow> 'object \<Rightarrow> bool"
    and imageOperation likenessOperation :: "'witness \<Rightarrow> 'operation"
  assumes different: "virtue \<noteq> truth"
    and forms: "knowing \<noteq> loving"
    and shortText: "\<forall>x. objectOfLikeness shorter x \<longleftrightarrow> x = virtue"
    and longText: "\<forall>x. objectOfLikeness longer x \<longleftrightarrow> x = virtue \<or> x = truth"
    and assignment: "\<forall>w. imageOperation w = knowing \<and> likenessOperation w = loving"
  shows "(objectOfLikeness shorter virtue \<and> objectOfLikeness longer virtue) \<and> (objectOfLikeness longer truth \<and> \<not> objectOfLikeness shorter truth) \<and> shorter \<noteq> longer \<and> (\<forall>w. imageOperation w \<noteq> likenessOperation w)"
  using assms by metis

lemma the_third_reading_can_place_likeness_in_the_souls_nature_and_image_in_the_powers_that_represent_the_exemplar:
  fixes soulNature mentalPowers :: "'ground"
    and substantial represents immortal indivisible likenessGround imageGround :: "'ground \<Rightarrow> bool"
  assumes nature: "substantial soulNature \<and> immortal soulNature \<and> indivisible soulNature"
    and formal: "represents mentalPowers"
    and resemblance: "\<forall>x. substantial x \<longrightarrow> immortal x \<longrightarrow> indivisible x \<longrightarrow> likenessGround x"
    and representation: "\<forall>x. represents x \<longrightarrow> imageGround x"
    and distinction: "\<forall>x. imageGround x \<longrightarrow> \<not> substantial x"
  shows "(likenessGround soulNature \<and> \<not> imageGround soulNature) \<and> (imageGround mentalPowers \<and> \<not> substantial mentalPowers) \<and> soulNature \<noteq> mentalPowers \<and> \<not> (\<forall>x. likenessGround x \<longrightarrow> imageGround x)"
  using assms by metis

end
