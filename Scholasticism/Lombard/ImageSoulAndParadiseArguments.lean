import Scholasticism.Lombard.FirmamentAndSabbathArguments
namespace Lombard

/-- II.16.2, returning to the plural and singular of I.2.4 §§2–4. SCTA pll2d16c2-d1e3522. The one exemplar excludes the angelic candidate. -/
theorem the_addressee_sharing_the_speakers_image_cannot_be_an_angel {Person Nature : Type}
    (speaker : Person)
    (speaks angel : Person → Prop)
    (nature : Person → Nature)
    (model : Nature)
    (plural : ∃ p, speaks p ∧ p ≠ speaker)
    (oneImage : ∀ p, speaks p → nature p = model)
    (address : speaks speaker)
    (otherNature : ∀ p, angel p → nature p ≠ nature speaker) :
    ∃ p, speaks p ∧ p ≠ speaker ∧ ¬ angel p := by
  obtain ⟨p, voice, distinct, equal⟩ := genesis_plural_and_one_image speaker speaks nature model plural oneImage address
  exact ⟨p, voice, distinct, fun h => otherNature p h equal⟩

/-- II.16.3 §§1–2. SCTA pll2d16c3-d1e3540, pll2d16c3-d1e3544. The Pauline predicate applies to the very human made to the image. -/
theorem being_made_to_the_image_does_not_exclude_being_called_an_image {Subject : Type}
    (human son : Subject)
    (image madeTo : Subject → Prop)
    (genesis : madeTo human)
    (paul : image human)
    (creature : human ≠ son) :
    (∃ x, madeTo x ∧ image x) ∧ ¬ (∀ x, image x → x = son) := by
  exact ⟨⟨human, genesis, paul⟩, fun exclusive => creature (exclusive human paul)⟩

/-- II.16.3 §§5–6. SCTA pll2d16c3-d1e3576, pll2d16c3-d1e3588, pll2d16c3-d1e3591. The image name passes from what represents to its distinct bearer. -/
theorem image_may_name_the_bearer_of_what_represents_the_exemplar {Subject : Type}
    (bearer portrait exemplar : Subject)
    (contains represents namedImage : Subject → Subject → Prop)
    (within : contains bearer portrait)
    (likeness : represents portrait exemplar)
    (distinct : bearer ≠ portrait)
    (denomination : ∀ x y z, contains x y → represents y z → namedImage x z) :
    ∃ y, y ≠ bearer ∧ represents y exemplar ∧ namedImage bearer exemplar := by
  exact ⟨portrait, Ne.symm distinct, likeness, denomination bearer portrait exemplar within likeness⟩

/-- II.17.1 §§2–3. The biblical dictum is preserved at SCTA pll2d17c1-d1e3522. Brady supplies the explanation rejecting bodily instruments. -/
theorem a_spiritual_creator_needs_no_bodily_organ_for_the_giving_of_life {Agent Organ : Type}
    (god : Agent)
    (has : Agent → Organ → Prop)
    (givesLife usesOrgan : Agent → Prop)
    (spirit : ∀ organ, ¬ has god organ)
    (instrument : ∀ x, usesOrgan x → ∃ organ, has x organ)
    (breath : givesLife god) :
    givesLife god ∧ ¬ usesOrgan god := by
  refine ⟨breath, ?_⟩
  intro use
  obtain ⟨organ, owned⟩ := instrument god use
  exact spirit organ owned

/-- II.17.2 §§1–4. SCTA pll2d17c2-d1e3519, pll2d17c2-d1e3522, pll2d17c2-d1e3543, pll2d17c2-d1e3559. Agreement on all later souls is compatible with incompatible readings concerning the first. -/
theorem the_rule_for_later_souls_does_not_settle_the_time_of_adams_soul {Reading Soul : Type}
    (prior within : Reading)
    (adam : Soul)
    (later : Soul → Prop)
    (inBody : Reading → Soul → Prop)
    (common : ∀ s, later s → inBody prior s ∧ inBody within s)
    (early : ¬ inBody prior adam)
    (embodied : inBody within adam) :
    (∀ s, later s → (inBody prior s ↔ inBody within s)) ∧ ¬ (∀ s, inBody within s → inBody prior s) := by
  constructor
  · intro soul h
    exact ⟨fun _ => (common soul h).2, fun _ => (common soul h).1⟩
  · exact fun all => early (all adam embodied)

/-- II.17.3 §§1–2. SCTA pll2d17c3-d1e3519, pll2d17c3-d1e3522. Augustine distinguishes the actual effect known by God from the expected operation of a lower cause. -/
theorem the_lower_causal_course_does_not_necessitate_the_first_mans_formation {Effect : Type}
    (mature gradual : Effect)
    (foreseen occurs lower : Effect → Prop)
    (known : foreseen mature)
    (factive : ∀ e, foreseen e → occurs e)
    (course : lower gradual)
    (exclusive : occurs mature → ¬ occurs gradual) :
    occurs mature ∧ ¬ (∀ e, lower e → occurs e) := by
  have actual := factive mature known
  exact ⟨actual, fun universal => exclusive actual (universal gradual course)⟩

/-- II.17.7, Vetera Novis line 624. SCTA pl-l2d17c6-d1e117, pl-l2d17c6-d1e120. Knowledge by prudence precedes the added experience of evil. -/
theorem the_tree_of_knowledge_changes_experience_without_first_teaching_the_distinction {Stage : Type}
    (before after : Stage)
    (discerns experienced : Stage → Prop)
    (prudence : discerns before)
    (innocent : ¬ experienced before)
    (fall : experienced after) :
    before ≠ after ∧ ¬ (∀ t, discerns t → experienced t) := by
  exact ⟨fun e => innocent (e ▸ fall), fun transfer => innocent (transfer before prudence)⟩

/-- II.17.7, Vetera Novis line 624. SCTA pl-l2d17c6-d1e120. Naming by the possible effect of violation does not require actual violation. -/
theorem the_counterfactual_effect_of_disobedience_can_supply_the_trees_name {Course : Type}
    (obedient forbidden : Course)
    (touches learns : Course → Prop)
    (abstains : ¬ touches obedient)
    (usurps : touches forbidden)
    (effect : ∀ c, touches c → learns c) :
    ¬ touches obedient ∧ (∃ c, touches c ∧ learns c) := by
  exact ⟨abstains, forbidden, usurps, effect forbidden usurps⟩

/-- A place that also signifies (II.17 c.5). SCTA pl-l2d17c5-d1e111. The third interpretation affirms both literal habitation and the figurative relation to the Church. -/
theorem a_garden_can_be_both_the_place_of_adam_and_a_figure_of_the_church {Reality : Type}
    (garden church : Reality)
    (placeOfAdam : Reality → Prop)
    (figures : Reality → Reality → Prop)
    (location : placeOfAdam garden)
    (typeOfChurch : figures garden church) :
    ¬ (∀ p, placeOfAdam p → ¬ figures p church) ∧ ¬ (∀ p, figures p church → ¬ placeOfAdam p) := by
  exact ⟨fun onlyLiteral => onlyLiteral garden location typeOfChurch, fun onlyFigurative => onlyFigurative garden typeOfChurch location⟩

/-- II.17 c.1 §§4–5, Magister Sententiarum; Quaracchi I, p. 383, §132. The opponents supply an analogy of material origin. The single human example and divine authorship are compatible with failure of that transfer. -/
theorem the_breathing_analogy_requires_a_transfer_of_material_origin_from_human_to_divine_breath {Agent Effect : Type}
    (man god : Agent)
    (breath soul : Effect)
    (producedFrom : Effect → Agent → Prop)
    (makes : Agent → Effect → Prop)
    (humanCase : producedFrom breath man)
    (giver : makes god soul)
    (reading : ¬ producedFrom soul god) :
    (producedFrom breath man ∧ makes god soul) ∧ ¬ (producedFrom breath man → makes god soul → producedFrom soul god) := by
  exact ⟨⟨humanCase, giver⟩, fun transfer => reading (transfer humanCase giver)⟩

/-- II.17 c.1 §§4–5, Magister Sententiarum; Quaracchi I, p. 383, §132. Flare becomes making breath, and the breath in Genesis here designates the living soul. Isaiah independently supplies the maker of every such breath. -/
theorem the_figurative_reading_resolves_the_breath_of_life_into_gods_making_the_human_soul {Agent Effect : Type}
    (god : Agent)
    (breathOfLife soul : Effect)
    (breath : Effect → Prop)
    (makes : Agent → Effect → Prop)
    (breathingReading : Prop)
    (isaiah : ∀ x, breath x → makes god x)
    (life : breath breathOfLife)
    (designation : breathOfLife = soul)
    (figure : breathingReading ↔ makes god breathOfLife) :
    breathingReading ∧ makes god soul := by
  have action := isaiah breathOfLife life
  exact ⟨figure.mpr action, designation ▸ action⟩

/-- II.17 c.1 §§4–5, Magister Sententiarum; Quaracchi I, p. 383, §132. Lombard opposes three kinds of creaturely liability to deity. The earlier immutability result supplies the last refutation. -/
theorem fallibility_compulsion_and_change_each_exclude_the_souls_being_a_portion_of_deity {Being : Type}
    (soul : Being)
    (divinePortion deceivable compellable mutable : Being → Prop)
    (inerrancy : ∀ x, divinePortion x → ¬ deceivable x)
    (impassibility : ∀ x, divinePortion x → ¬ compellable x)
    (immutable : ∀ x, divinePortion x → ¬ mutable x) :
    (deceivable soul → ¬ divinePortion soul) ∧ (compellable soul → ¬ divinePortion soul) ∧ (mutable soul → ¬ divinePortion soul) := by
  refine ⟨fun deceived part => inerrancy soul part deceived, fun forced part => impassibility soul part forced, ?_⟩
  intro changing
  exact mutable_soul_cannot_be_a_share_of_immutable_deity soul divinePortion mutable changing immutable

/-- II.17 c.1 §§4–5, Magister Sententiarum; Quaracchi I, p. 383, §132. The source distinguishes material from efficient origin and gives the additional premise for creation from nothing. -/
theorem being_made_by_god_leaves_open_the_question_of_material_until_the_creation_premise_is_supplied {Agent Matter Effect : Type}
    (god : Agent)
    (divineSubstance : Matter)
    (soul : Effect)
    (makes : Agent → Effect → Prop)
    (fromMatter : Effect → Matter → Prop)
    (existsFromNothing : Effect → Prop)
    (creation : makes god soul)
    (noMaterial : ¬ (∃ m, fromMatter soul m))
    (sense : ∀ x, existsFromNothing x ↔ (makes god x ∧ ¬ (∃ m, fromMatter x m))) :
    existsFromNothing soul ∧ ¬ fromMatter soul divineSubstance ∧ makes god soul := by
  exact ⟨(sense soul).mpr ⟨creation, noMaterial⟩, fun part => noMaterial ⟨divineSubstance, part⟩, creation⟩

/-- II.17. The source distinguishes actual foreknown production, creaturely receptivity, and the lower regularity. SCTA pll2d17c3-d1e3522. -/
theorem what_is_unusual_to_observers_can_be_within_a_creatures_capacity_without_being_necessitated_by_its_ordinary_course {Effect : Type}
    (mature gradual : Effect)
    (foreseen occurs ordinary receptive : Effect → Prop)
    (known : foreseen mature)
    (factive : ∀ e, foreseen e → occurs e)
    (course : ordinary gradual)
    (different : occurs mature → ¬ occurs gradual)
    (capacity : receptive mature) :
    (occurs mature ∧ receptive mature) ∧ ¬ (∀ e, ordinary e → occurs e) := by
  have contrast := the_lower_causal_course_does_not_necessitate_the_first_mans_formation mature gradual foreseen occurs ordinary known factive course different
  exact ⟨⟨contrast.1, capacity⟩, contrast.2⟩

/-- II.17. Lombard reads the placing of the already formed man as a transition to the garden. His two explanations for that ordering are presented as alternatives. SCTA pl-l2d17c4-d1e111. -/
theorem placement_in_paradise_can_mark_a_granted_condition_after_the_creation_of_the_man {Stage : Type}
    (formation admission : Stage)
    (existsHuman inGarden : Stage → Prop)
    (formed : existsHuman formation)
    (placed : inGarden admission)
    (transition : ¬ inGarden formation) :
    formation ≠ admission ∧ (∃ t, existsHuman t ∧ ¬ inGarden t) ∧ ¬ (∀ t, existsHuman t → inGarden t) := by
  exact ⟨fun same => transition (same.symm ▸ placed), ⟨formation, formed, transition⟩, fun necessary => transition (necessary formation formed)⟩

/-- II.16. A second proposed interpretation supplies my with image and restricts our to likeness. These interpreters keep the earlier Pauline attribution of image to the human being. SCTA pll2d16c3-d1e3565. -/
theorem the_personal_reading_of_image_and_likeness_requires_different_possessive_scopes {Subject Noun : Type}
    (human son father : Subject)
    (imageNoun likenessNoun : Noun)
    (possessor : Noun → Subject → Prop)
    (image madeTo : Subject → Prop)
    (distinct : human ≠ son)
    (genesis : madeTo human)
    (paul : image human)
    (singular : possessor imageNoun father ∧ ¬ possessor imageNoun son)
    (plural : possessor likenessNoun father ∧ possessor likenessNoun son) :
    imageNoun ≠ likenessNoun ∧ ¬ (∀ person, possessor imageNoun person ↔ possessor likenessNoun person) ∧ (∃ x, madeTo x ∧ image x) ∧ ¬ (∀ x, image x → x = son) := by
  have humanImage := being_made_to_the_image_does_not_exclude_being_called_an_image human son image madeTo genesis paul distinct
  exact ⟨fun eq => singular.2 (eq ▸ plural.2), fun univ => singular.2 ((univ son).mpr plural.2), humanImage⟩

/-- II.17. Genesis 2 narrates the planting after the first chapter. Bede locates the planting at the production of vegetation, with the placing of the human later. Jerome instead takes the temporal version as evidence for a priority to the world itself. SCTA pl-l2d17c5-d1e111. -/
theorem identifying_the_planting_with_the_day_of_vegetation_does_not_put_it_before_the_creation_of_the_earth {Event : Type}
    (earth vegetation planting placement : Event)
    (before : Event → Event → Prop)
    (order : ∀ x y z, before x y → before y z → before x z)
    (strict : ∀ x, ¬ before x x)
    (earthFirst : before earth vegetation)
    (humanLater : before vegetation placement)
    (bede : planting = vegetation) :
    (before earth planting ∧ before planting placement) ∧ ¬ before planting earth ∧ ¬ (planting = placement) := by
  subst planting
  exact ⟨⟨earthFirst,humanLater⟩, fun reversed => strict earth (order earth vegetation earth earthFirst reversed), fun same => strict placement (same ▸ humanLater)⟩

/-- II.17. The early translation gives an eastern direction. The marginal text labeled Strabo proposes in addition an elevation beyond the flood. Under the latter hypothesis the inference works. An eastern location alone does not bound the water level. SCTA pl-l2d17c5-d1e111. -/
theorem the_direction_in_the_old_translation_does_not_supply_the_height_needed_in_the_glosss_flood_argument {Site : Type}
    (garden lowEast : Site)
    (eastern atLunarHeight aboveFlood flooded : Site → Prop)
    (orientation : eastern garden)
    (high : atLunarHeight garden → aboveFlood garden)
    (level : ∀ p, aboveFlood p → ¬ flooded p)
    (testSite : eastern lowEast ∧ flooded lowEast) :
    (eastern garden ∧ (atLunarHeight garden → ¬ flooded garden)) ∧ ¬ (∀ p, eastern p → ¬ flooded p) ∧ ¬ (∀ p, eastern p → aboveFlood p) := by
  exact ⟨⟨orientation, fun elevated => level garden (high elevated)⟩, fun rule => rule lowEast testSite.1 testSite.2, fun rule => level lowEast (rule lowEast testSite.1) testSite.2⟩

/-- II.17. Aquinas reads the lunar comparison by a shared quality of temperate air and the harmony of the heavens. The objection from an intervening fiery region attacks a literal height. His reply also tests an alternative middle-air reading against fitness for habitation. SCTA pl-l2d17c5-d1e111. -/
theorem a_real_place_of_habitation_can_share_a_quality_of_the_heavens_without_extending_to_the_lunar_sphere {Reality : Type}
    (garden church : Reality)
    (dwelling : Reality → Prop)
    (figures : Reality → Reality → Prop)
    (reachesMoon crossesFire evenAir likeHeaven middleAir : Reality → Prop)
    (gardenHome : dwelling garden)
    (figure : figures garden church)
    (physical : ∀ p, reachesMoon p → crossesFire p)
    (fire : ∀ p, crossesFire p → ¬ dwelling p)
    (temper : evenAir garden)
    (likeness : ∀ p, evenAir p → likeHeaven p)
    (fit : ∀ p, middleAir p → ¬ dwelling p) :
    (dwelling garden ∧ figures garden church ∧ likeHeaven garden) ∧ ¬ reachesMoon garden ∧ ¬ middleAir garden ∧ ¬ (∀ p, figures p church → ¬ dwelling p) := by
  have both := a_garden_can_be_both_the_place_of_adam_and_a_figure_of_the_church garden church dwelling figures gardenHome figure
  exact ⟨⟨gardenHome,figure,likeness garden temper⟩, fun high => fire garden (physical garden high) gardenHome, fun middle => fit garden middle gardenHome,both.2⟩

/-- II.17. Lombard explains the tree’s name through a power its fruit receives from God. Bede expressly adds spiritual signification. A fruit can therefore nourish a body by received efficacy and signify life fulfilled in Christ. SCTA pl-l2d17c6-d1e113. -/
theorem the_name_of_the_tree_of_life_can_designate_a_bodily_benefit_whose_power_is_received_as_a_gift {Tree : Type}
    (life : Tree)
    (granted preservesBody signifiesLife namedForBenefit : Tree → Prop)
    (gift : granted life)
    (efficacy : ∀ t, granted t → preservesBody t)
    (naming : ∀ t, preservesBody t → namedForBenefit t)
    (figure : signifiesLife life) :
    (namedForBenefit life ∧ granted life ∧ preservesBody life ∧ signifiesLife life) ∧ ¬ (∀ t, signifiesLife t → ¬ preservesBody t) ∧ ¬ (∀ t, namedForBenefit t → ¬ granted t) := by
  have health := efficacy life gift
  have title := naming life health
  exact ⟨⟨title,gift,health,figure⟩, fun separate => separate life figure health, fun independent => independent life title gift⟩

/-- II.17. Augustine compares the poison which harms its taker even without an order, money taken to its owner’s injury, and the garden fruit whose touching was harmless apart from the command. The third case singles out the command as ground of the trespass. SCTA pl-l2d17c6-d1e120. -/
theorem the_poison_the_neighbors_money_and_the_forbidden_fruit_distinguish_three_grounds_of_harm {Thing : Type}
    (herb money fruit : Thing)
    (harmsTaker harmsOwner prohibitedTaken guilty : Thing → Prop)
    (poison : harmsTaker herb)
    (property : ¬ harmsTaker money ∧ harmsOwner money)
    (innocuous : ¬ harmsTaker fruit ∧ ¬ harmsOwner fruit)
    (breach : prohibitedTaken fruit)
    (accountable : ∀ t, prohibitedTaken t → guilty t) :
    (herb ≠ money ∧ money ≠ fruit ∧ herb ≠ fruit) ∧ guilty fruit ∧ ¬ (∀ t, guilty t → harmsTaker t ∨ harmsOwner t) := by
  have guilt := accountable fruit breach
  refine ⟨⟨fun equal => property.1 (equal ▸ poison),fun equal => innocuous.2 (equal ▸ property.2),fun equal => innocuous.1 (equal ▸ poison)⟩,guilt,?_⟩
  intro reduce
  exact (reduce fruit guilt).elim innocuous.1 innocuous.2

/-- II.17. Augustine explains how the warning can be understood through a known good and its privation before first experiencing evil. Lombard condenses this as prudential discernment before the experiential loss. SCTA pl-l2d17c6-d1e120. -/
theorem understanding_a_loss_through_its_known_opposite_does_not_require_having_undergone_the_loss {Stage : Type}
    (before after : Stage)
    (discerns experienced knowsLife graspsLoss : Stage → Prop)
    (life : knowsLife before)
    (opposite : ∀ t, knowsLife t → graspsLoss t)
    (intelligible : ∀ t, graspsLoss t → discerns t)
    (innocent : ¬ experienced before)
    (fall : experienced after) :
    (graspsLoss before ∧ ¬ experienced before) ∧ before ≠ after ∧ ¬ (∀ t, discerns t → experienced t) ∧ ¬ (∀ t, graspsLoss t → experienced t) := by
  have loss := opposite before life
  have stages := the_tree_of_knowledge_changes_experience_without_first_teaching_the_distinction before after discerns experienced (intelligible before loss) innocent fall
  exact ⟨⟨loss,innocent⟩,stages.1,stages.2,fun rule => innocent (rule before loss)⟩

/-- II.17. The Master reports Augustine as bringing the first soul into existence with the angels. Augustine asks whether this could be so and submits it to scriptural or rational correction. The common claim about subsequent souls cannot make that opinion compulsory. SCTA pll2d17c2-d1e3522. -/
theorem the_prior_creation_of_adams_soul_is_a_conditional_reading_even_where_the_rule_for_other_souls_is_settled {Reading Soul : Type}
    (prior within : Reading)
    (adam : Soul)
    (later : Soul → Prop)
    (inBody : Reading → Soul → Prop)
    (considered firmlyAsserted : Reading → Prop)
    (common : ∀ s, later s → inBody prior s ∧ inBody within s)
    (early : ¬ inBody prior adam)
    (embodied : inBody within adam)
    (conjecture : considered prior)
    (reservation : ¬ firmlyAsserted prior) :
    (∀ s, later s → (inBody prior s ↔ inBody within s)) ∧ ¬ (∀ s, inBody within s → inBody prior s) ∧ ¬ (∀ r, considered r → firmlyAsserted r) := by
  have two := the_rule_for_later_souls_does_not_settle_the_time_of_adams_soul prior within adam later inBody common early embodied
  exact ⟨two.1,two.2,fun infer => reservation (infer prior conjecture)⟩

/-- II.17. Augustine separates a will to inhabit and govern a body from morally accountable deeds performed through that body. The natural wish for life does not explain the preference for an evil way of living. Romans 9:11 and 2 Corinthians 5:10 enter his discussion of a supposed prior merit. SCTA pll2d17c2-d1e3522. -/
theorem a_natural_inclination_to_bodily_life_supplies_neither_a_prior_merit_nor_a_natural_inclination_to_live_badly {Act : Type}
    (entry badChoice : Act)
    (natural beforeBirth throughBody accountable perverse : Act → Prop)
    (inclination : natural entry ∧ beforeBirth entry)
    (time : ∀ act, beforeBirth act → ¬ throughBody act)
    (judicialRule : ∀ act, accountable act → throughBody act)
    (fault : perverse badChoice)
    (disorder : ∀ act, perverse act → ¬ natural act) :
    (natural entry ∧ ¬ accountable entry) ∧ (perverse badChoice ∧ ¬ natural badChoice) ∧ entry ≠ badChoice ∧ ¬ (∀ act, natural act → accountable act) := by
  have noMerit : ¬ accountable entry := fun h => time entry inclination.2 (judicialRule entry h)
  have bad := disorder badChoice fault
  exact ⟨⟨inclination.1,noMerit⟩,⟨fault,bad⟩, fun same => bad (same ▸ inclination.1),fun all => noMerit (all entry inclination.1)⟩

/-- II.17. Augustine frames the denial of original foreknowledge within the voluntary-entry conjecture. He calls knowing and freely accepting a course ending in just perpetual punishment deeply incredible. His argument tests a conditional case and does not assign that final fate to Adam. SCTA pll2d17c2-d1e3559. -/
theorem on_the_voluntary_entry_hypothesis_foreknowledge_of_a_ruinous_course_cannot_be_assigned_by_default_to_the_incoming_soul {Course : Type}
    (ruinous : Course)
    (foreseen culpable ruin : Course → Prop)
    (entry : Prop)
    (choice : entry)
    (caseAtIssue : culpable ruinous ∧ ruin ruinous)
    (aversion : ∀ c, culpable c → ruin c → foreseen c → ¬ entry) :
    ¬ foreseen ruinous ∧ ¬ (∀ c, culpable c → foreseen c) ∧ ¬ (∀ c, foreseen c) := by
  have unknown : ¬ foreseen ruinous := fun knows => aversion ruinous caseAtIssue.1 caseAtIssue.2 knows choice
  exact ⟨unknown,fun all => unknown (all ruinous caseAtIssue.1),fun all => unknown (all ruinous)⟩

/-- II.17. Augustine separately proposes a just person living by faith and ignorant of future deeds. Thus universal foresight is no necessary excellence of the good will. The possibility of misusing freedom also does not make the misuse itself a created human nature. SCTA pll2d17c2-d1e3559. -/
theorem a_will_living_justly_by_faith_is_a_counterexample_to_the_necessity_of_foreknowledge_for_goodness {Person : Type}
    (believer : Person)
    (livesByFaith just foresighted ableToChoose : Person → Prop)
    (faith : livesByFaith believer)
    (goodWill : just believer)
    (ignorance : ¬ foresighted believer)
    (choice : ∀ p, livesByFaith p → just p → ableToChoose p) :
    (∃ p, livesByFaith p ∧ just p ∧ ableToChoose p ∧ ¬ foresighted p) ∧ ¬ (∀ p, just p → foresighted p) ∧ ¬ (∀ p, ableToChoose p → foresighted p) := by
  have power := choice believer faith goodWill
  exact ⟨⟨believer,faith,goodWill,power,ignorance⟩,fun requireAll => ignorance (requireAll believer goodWill),fun requireAll => ignorance (requireAll believer power)⟩

/-- II.16. Brady identifies the waters between the mountains as Psalm 103:10. The Master’s Psalter gloss draws a distinction between shared apostolic teaching and a private assertion. Here the Master declines to condemn an alternative outright, while preferring the better attested interpretation. SCTA pll2d16c3-d1e3576. -/
theorem a_personal_interpretation_can_remain_unrefuted_while_the_witnesses_favor_the_created_image_in_the_human_being {Reading Witness : Type}
    (personal created : Reading)
    (witnesses : Witness → Reading → Prop)
    (refuted : Reading → Prop)
    (openCase : ¬ refuted personal)
    (unsupported : ¬ (∃ w, witnesses w personal))
    (positive : ∃ w, witnesses w created) :
    (personal ≠ created ∧ ¬ refuted personal) ∧ ¬ (∀ r, (¬ (∃ w, witnesses w r)) → refuted r) ∧ (∃ w, witnesses w created ∧ ¬ witnesses w personal) := by
  obtain ⟨w,testimony⟩ := positive
  have lacks : ¬ witnesses w personal := fun claimed => unsupported ⟨w,claimed⟩
  have different : personal ≠ created := fun eq => lacks (eq.symm ▸ testimony)
  exact ⟨⟨different,openCase⟩,fun rule => openCase (rule personal unsupported),w,testimony,lacks⟩

/-- II.16. The Master’s Bede quotation makes the upright body indicate the orientation suited to a rational soul. Augustine VI.12.22 compares physical height with the goods to which the mind ought to turn and excludes corporeal outline as the ground of the divine image. SCTA pll2d16c4-d1e3555. -/
theorem the_upright_body_can_indicate_the_rational_images_orientation_without_being_the_ground_of_the_divine_image {Subject : Type}
    (human mind posture exemplar : Subject)
    (contains represents namedImage indicates : Subject → Subject → Prop)
    (within : contains human mind)
    (likeness : represents mind exemplar)
    (distinct : human ≠ mind)
    (denomination : ∀ x y z, contains x y → represents y z → namedImage x z)
    (sign : indicates posture mind)
    (shape : ¬ represents posture exemplar) :
    (∃ y, y ≠ human ∧ represents y exemplar ∧ namedImage human exemplar) ∧ (indicates posture mind ∧ posture ≠ mind) ∧ ¬ (∀ x, indicates x mind → represents x exemplar) := by
  have bearer := image_may_name_the_bearer_of_what_represents_the_exemplar human mind exemplar contains represents namedImage within likeness distinct denomination
  have separate : posture ≠ mind := fun eq => shape (eq.symm ▸ likeness)
  exact ⟨bearer,⟨sign,separate⟩,fun transfer => shape (transfer posture sign)⟩

/-- II.17. Augustine chooses the third opinion and appeals to the actual life and death of the man who is also a figure of the one to come, Romans 5:14. The analogous conclusion about the garden also uses a premise about the narrative of his placement. SCTA pl-l2d17c5-d1e108. SCTA pl-l2d17c5-d1e111. -/
theorem the_history_and_typology_of_adam_defeat_a_rule_excluding_figures_from_the_history_of_paradise {Reality : Type}
    (adam christ garden church : Reality)
    (narratedAsLived historical placeOfAdam : Reality → Prop)
    (figures : Reality → Reality → Prop)
    (life : narratedAsLived adam)
    (receive : ∀ x, narratedAsLived x → historical x)
    (paul : figures adam christ)
    (placement : placeOfAdam garden)
    (typology : figures garden church) :
    (historical adam ∧ figures adam christ) ∧ ¬ (∀ x y, figures x y → ¬ historical x) ∧ ¬ (∀ p, figures p church → ¬ placeOfAdam p) ∧ ¬ (∀ p, placeOfAdam p → ¬ figures p church) := by
  have actual := receive adam life
  have gardenCase := a_garden_can_be_both_the_place_of_adam_and_a_figure_of_the_church garden church placeOfAdam figures placement typology
  exact ⟨⟨actual,paul⟩,fun exclusive => exclusive adam christ paul actual,gardenCase.2,gardenCase.1⟩

/-- II.17. Augustine reports the proposal to begin literal history with the generations after the expulsion. Enoch’s translation and the birth to the elderly barren woman occur later yet remain unusual. They disprove a criterion based on ordinary experience. SCTA pl-l2d17c5-d1e108. -/
theorem an_event_unusual_in_ordinary_experience_cannot_on_that_ground_mark_the_start_of_genesis_history_after_the_expulsion {Event : Type}
    (placement enoch birth : Event)
    (afterExpulsion routine acceptedHistory : Event → Prop)
    (earlier : ¬ afterExpulsion placement)
    (later : afterExpulsion enoch ∧ afterExpulsion birth)
    (strange : ¬ routine enoch ∧ ¬ routine birth)
    (concession : ∀ x, afterExpulsion x → acceptedHistory x) :
    (acceptedHistory enoch ∧ acceptedHistory birth) ∧ (placement ≠ enoch ∧ placement ≠ birth) ∧ ¬ (∀ x, ¬ routine x → ¬ acceptedHistory x) := by
  have enochHistory := concession enoch later.1
  have birthHistory := concession birth later.2
  exact ⟨⟨enochHistory,birthHistory⟩,⟨fun same => earlier (same.symm ▸ later.1),fun same => earlier (same.symm ▸ later.2)⟩,fun rule => rule enoch strange.1 enochHistory⟩

/-- II.17. Augustine distinguishes an extraordinary first institution from later wonders. Someone who grants the world’s beginning and the first man’s formation already accepts beginnings unlike subsequent instances. SCTA pl-l2d17c5-d1e108. -/
theorem an_unprecedented_first_formation_does_not_justify_denying_the_formation_of_the_garden {Event : Type}
    (world adam garden : Event)
    (firstFormation repeated accepted : Event → Prop)
    (new :  firstFormation world ∧ firstFormation adam ∧ firstFormation garden)
    (single : ¬ repeated world ∧ ¬ repeated adam)
    (granted : accepted world ∧ accepted adam) :
    (∃ x, firstFormation x ∧ ¬ repeated x ∧ accepted x) ∧ (firstFormation garden ∧ ¬ (∀ x, firstFormation x → ¬ repeated x → ¬ accepted x)) := by
  exact ⟨⟨adam,new.2.1,single.2,granted.2⟩,new.2.2,fun rule => rule world new.1 single.1 granted.1⟩

/-- II.17. The biblical contrast between body and soul opens in the SCTA text. The explanation ruling out both corporeal and spiritual material for the soul continues in Brady c.1 §3 and Quaracchi I p.383 §131, beyond the end of this SCTA chapter. SCTA pll2d17c1-d1e3522. -/
theorem the_two_works_of_one_creator_in_genesis_differ_in_whether_a_material_source_can_be_assigned {Agent Matter Effect : Type}
    (god : Agent)
    (earth divineSubstance : Matter)
    (body soul : Effect)
    (makes : Agent → Effect → Prop)
    (material : Effect → Matter → Prop)
    (corporeal spiritual : Matter → Prop)
    (exNihilo : Effect → Prop)
    (bodyMade : makes god body)
    (soulMade : makes god soul)
    (clay : material body earth)
    (kinds : ∀ m, corporeal m ∨ spiritual m)
    (noBody : ∀ m, corporeal m → ¬ material soul m)
    (noSpirit : ∀ m, spiritual m → ¬ material soul m)
    (sense : ∀ x, exNihilo x ↔ (makes god x ∧ ¬ (∃ m, material x m))) :
    (makes god body ∧ makes god soul) ∧ (¬ exNihilo body ∧ exNihilo soul) ∧ (body ≠ soul ∧ ¬ material soul divineSubstance) ∧ ¬ (∀ x, makes god x → ∃ m, material x m) := by
  have noSource : ¬ (∃ m, material soul m) := by
    rintro ⟨m,source⟩
    exact (kinds m).elim (fun h => noBody m h source) (fun h => noSpirit m h source)
  have made := being_made_by_god_leaves_open_the_question_of_material_until_the_creation_premise_is_supplied god divineSubstance soul makes material exNihilo soulMade noSource sense
  have bodyFromEarth : ¬ exNihilo body := fun h => ((sense body).mp h).2 ⟨earth,clay⟩
  exact ⟨⟨bodyMade,made.2.2⟩,⟨bodyFromEarth,made.1⟩,⟨fun e => noSource ⟨earth,e ▸ clay⟩,made.2.1⟩,fun all => noSource (all soul soulMade)⟩

/-- II.17. Lombard excerpts Augustine on natural embodiment in VII.27.38. The adjacent conjecture in §39 concerns creation of formable spiritual matter. The closing confession in VII.28.43 names conversion of a body or an irrational soul, and affirms creation from nothing. The distinction is comparative. SCTA pll2d17c2-d1e3522. -/
theorem the_voice_and_song_conjecture_needs_neither_prior_time_nor_the_conversion_of_an_already_living_soul {Thing : Type}
    (formable soul : Thing)
    (originOf : Thing → Thing → Prop)
    (made : Thing → Nat)
    (converted : Thing → Thing → Prop)
    (body irrational : Thing → Prop)
    (hypothesis : originOf soul formable)
    (direction : ¬ originOf formable soul)
    (sameTime : made formable = made soul)
    (transformation : ∀ x, converted x soul → body x ∨ irrational x)
    (refusesBody : ∀ x, body x → ¬ converted x soul)
    (refusesAnimal : ∀ x, irrational x → ¬ converted x soul) :
    (formable ≠ soul ∧ made formable = made soul) ∧ ¬ (∀ x y, originOf y x → made x < made y) ∧ (¬ (∃ x, converted x soul) ∧ ¬ (∀ x, originOf soul x → converted x soul)) := by
  have order := origin_from_a_material_element_does_not_require_an_earlier_time_than_the_formed_thing formable soul originOf made hypothesis direction sameTime
  have noConversion : ¬ (∃ x, converted x soul) := by
    rintro ⟨x,h⟩
    exact (transformation x h).elim (fun hx => refusesBody x hx h) (fun hx => refusesAnimal x hx h)
  exact ⟨order.1,order.2,noConversion,fun all => noConversion ⟨formable,all formable hypothesis⟩⟩

/-- II.16. SCTA pll2d16c3-d1e3522. On a created depiction the direction comes from what it was made to represent. Bede excludes an angelic partner and also speaks of the renewed image in a human being. The Master marks his reconstruction of Bede’s uncreated-exemplar reading as tentative. SCTA pll2d16c3-d1e3519. -/
theorem the_uncreated_exemplar_and_the_created_likeness_in_the_mind_stand_at_different_ends_of_the_relation_of_portrayal {Subject : Type}
    (model likeness human : Subject)
    (created : Subject → Prop)
    (inMind madeTo : Subject → Subject → Prop)
    (uncreated : ¬ created model)
    (portrait : madeTo likeness model)
    (direction : ∀ x y, madeTo x y → created x)
    (internal : inMind likeness human) :
    (created likeness ∧ inMind likeness human ∧ likeness ≠ model) ∧ (madeTo likeness model ∧ ¬ madeTo model likeness) ∧ ¬ (∀ x y, madeTo x y → madeTo y x) := by
  have dependent := direction likeness model portrait
  have opposite : ¬ madeTo model likeness := fun h => uncreated (direction model likeness h)
  exact ⟨⟨dependent,internal,fun e => uncreated (e ▸ dependent)⟩,⟨portrait,opposite⟩,fun converse => opposite (converse likeness model portrait)⟩

/-- II.16. Augustine VII.6.12 gives two separate objections. First Corinthians applies image to the human being, and the plural our cannot be accounted for by the Son’s personal relation to the Father alone. SCTA pll2d16c3-d1e3544. -/
theorem the_pauline_image_predicate_and_the_plural_possessive_make_two_independent_objections_to_restricting_the_image_to_the_son {Subject : Type}
    (human son father other : Subject)
    (image madeTo speaker : Subject → Prop)
    (imageOf : Subject → Subject → Prop)
    (genesis : madeTo human)
    (apostle : image human)
    (creature : human ≠ son)
    (voice : speaker other)
    (distinction : other ≠ father)
    (personal : imageOf son father)
    (uniqueSource : ∀ x, imageOf son x → x = father) :
    (∃ x, madeTo x ∧ image x) ∧ ¬ (∀ x, image x → x = son) ∧ imageOf son father ∧ ¬ (∀ x, speaker x → imageOf son x) := by
  have humanCase := being_made_to_the_image_does_not_exclude_being_called_an_image human son image madeTo genesis apostle creature
  exact ⟨humanCase.1,humanCase.2,personal,fun everyone => distinction (uniqueSource other (everyone other voice))⟩

/-- II.16. The Master condenses Augustine’s exchange with Evodius. The interlocutors admit an immortal soul made by God and ask whether its likeness gives it power to make something immortal. Augustine appeals to a bodily portrait and its original. SCTA pll2d16c3-d1e3591. -/
theorem the_immortality_of_the_soul_as_a_created_likeness_does_not_give_it_the_creators_power_to_make_an_immortal_being {Subject Power : Type}
    (soul god portrait body : Subject)
    (makeImmortal bodilyAction : Power)
    (immortal : Subject → Prop)
    (possesses : Subject → Power → Prop)
    (resembles : Subject → Subject → Prop)
    (divineLife : immortal god)
    (createdLife : immortal soul)
    (divinePower : possesses god makeImmortal)
    (limited : ¬ possesses soul makeImmortal)
    (spiritual : resembles soul god)
    (painting : resembles portrait body)
    (acts : possesses body bodilyAction)
    (inert : ¬ possesses portrait bodilyAction) :
    (immortal soul ∧ immortal god ∧ resembles soul god ∧ soul ≠ god) ∧ (∃ p, possesses god p ∧ ¬ possesses soul p) ∧ (∃ p, possesses body p ∧ ¬ possesses portrait p) ∧ ¬ (∀ x y p, resembles x y → possesses y p → possesses x p) := by
  have unequal := fun (e : soul = god) => limited (e.symm ▸ divinePower)
  exact ⟨⟨createdLife,divineLife,spiritual,unequal⟩,⟨makeImmortal,divinePower,limited⟩,⟨bodilyAction,acts,inert⟩,fun transfer => inert (transfer portrait body bodilyAction painting acts)⟩

/-- II.16. Augustine XV.23.43 and the Master locate the image name of the panel in the painting on it. Aquinas I.93.6 ad 1 gives the coin struck with Caesar’s image. The representation belongs to an identifiable feature of the bearer. SCTA pll2d16c3-d1e3591. -/
theorem the_image_name_can_reach_a_panel_or_a_coin_while_its_representation_of_the_original_still_depends_on_what_it_bears {Subject : Type}
    (support mark original : Subject)
    (contains represents namedImage : Subject → Subject → Prop)
    (grounds : Subject → Subject → Subject → Prop)
    (within : contains support mark)
    (likeness : represents mark original)
    (different : support ≠ mark)
    (denomination : ∀ x y z, contains x y → represents y z → namedImage x z)
    (account : ∀ x y z, contains x y → represents y z → grounds y x z)
    (dependent : ∀ x z, namedImage x z → ∃ y, contains x y ∧ represents y z) :
    (namedImage support original ∧ grounds mark support original) ∧ (∃ y, y ≠ support ∧ represents y original) ∧ (∀ x, (¬ (∃ y, contains x y ∧ represents y original)) → ¬ namedImage x original) := by
  have reading := image_may_name_the_bearer_of_what_represents_the_exemplar support mark original contains represents namedImage within likeness different denomination
  obtain ⟨y,distinct,depicts,named⟩ := reading
  exact ⟨⟨named,account support mark original within likeness⟩,⟨y,distinct,depicts⟩,fun x absent called => absent (dependent x original called)⟩

/-- II.16. The first-person plural signals a shared creative work, while the common image signifies one substance. The tradition identifies Father, Son and Spirit in these roles. SCTA pll2d16c2-d1e3522. -/
theorem the_three_persons_named_in_the_reading_of_genesis_share_one_creative_operation_and_one_nature_with_no_angel_as_a_fourth_addressee {Person Nature Work : Type}
    (father son spirit : Person)
    (makeHuman : Work)
    (participant angel : Person → Prop)
    (nature : Person → Nature)
    (model : Nature)
    (creation : Person → Work)
    (three : participant father ∧ participant son ∧ participant spirit)
    (distinct : son ≠ father)
    (commonAct : ∀ x, participant x → creation x = makeHuman)
    (commonModel : ∀ x, participant x → nature x = model)
    (different : ∀ x, angel x → nature x ≠ nature father) :
    (creation son = creation father ∧ creation spirit = creation father) ∧ (nature son = nature father ∧ nature spirit = nature father) ∧ (∀ x, participant x → ¬ angel x) ∧ (∃ x, participant x ∧ x ≠ father ∧ ¬ angel x) := by
  have witness := the_addressee_sharing_the_speakers_image_cannot_be_an_angel father participant angel nature model ⟨son,three.2.1,distinct⟩ commonModel three.1 different
  have share := fun p (member : participant p) => (commonModel p member).trans (commonModel father three.1).symm
  have excludes := fun p (member : participant p) (created : angel p) => different p created (share p member)
  exact ⟨⟨(commonAct son three.2.1).trans (commonAct father three.1).symm,(commonAct spirit three.2.2).trans (commonAct father three.1).symm⟩,⟨share son three.2.1,share spirit three.2.2⟩,excludes,witness⟩

/-- II.16. Three alternative assignments keep the image and likeness within the created rational mind. The sources do not require all of the named features to be exclusively disjoint in the human soul. SCTA pll2d16c3-d1e3576, pll2d16c3-d1e3591. SCTA pll2d16c3-d1e3588. -/
theorem the_three_distributions_of_image_and_likeness_in_the_created_mind_assign_different_grounds_to_the_same_pair_of_names {Reading Ground : Type}
    (first second third : Reading)
    (faculties justice knowledge love otherFeatures essence : Ground)
    (imageGround likenessGround : Reading → Ground)
    (firstPair : imageGround first = faculties ∧ likenessGround first = justice)
    (secondPair : imageGround second = knowledge ∧ likenessGround second = love)
    (thirdPair : imageGround third = otherFeatures ∧ likenessGround third = essence)
    (descriptions : justice ≠ love ∧ justice ≠ essence ∧ love ≠ essence) :
    (first ≠ second ∧ first ≠ third ∧ second ≠ third) ∧ (imageGround first = faculties ∧ likenessGround first = justice) ∧ (imageGround second = knowledge ∧ likenessGround second = love) ∧ (imageGround third = otherFeatures ∧ likenessGround third = essence) ∧ ¬ (∀ x y, likenessGround x = likenessGround y) := by
  have firstSecond : first ≠ second := fun same => descriptions.1 (firstPair.2.symm.trans ((congrArg likenessGround same).trans secondPair.2))
  have firstThird : first ≠ third := fun same => descriptions.2.1 (firstPair.2.symm.trans ((congrArg likenessGround same).trans thirdPair.2))
  have secondThird : second ≠ third := fun same => descriptions.2.2 (secondPair.2.symm.trans ((congrArg likenessGround same).trans thirdPair.2))
  exact ⟨⟨firstSecond,firstThird,secondThird⟩,firstPair,secondPair,thirdPair,fun uniform => descriptions.1 (firstPair.2.symm.trans ((uniform first second).trans secondPair.2))⟩

/-- II.16. The second school retains the human image while assigning the two divine titles to different persons. Its human image is thus also an image of the persons designated by Image and Likeness. SCTA pll2d16c3-d1e3565. -/
theorem human_beings_can_be_called_images_of_the_persons_called_image_and_likeness_without_being_identical_to_either_of_them {Subject Title : Type}
    (human father son spirit : Subject)
    (imageName likenessName : Title)
    (owner : Title → Subject → Prop)
    (referent : Title → Subject)
    (image madeTo : Subject → Prop)
    (portrays : Subject → Subject → Prop)
    (creature : human ≠ son ∧ human ≠ spirit)
    (unlike : son ≠ spirit)
    (genesis : madeTo human)
    (paul : image human)
    (first : owner imageName father ∧ ¬ owner imageName son)
    (second : owner likenessName father ∧ owner likenessName son)
    (titles : referent imageName = son ∧ referent likenessName = spirit)
    (reading : portrays human (referent imageName) ∧ portrays human (referent likenessName)) :
    (imageName ≠ likenessName ∧ referent imageName ≠ referent likenessName) ∧ (image human ∧ madeTo human ∧ portrays human son ∧ portrays human spirit) ∧ (human ≠ son ∧ human ≠ spirit) := by
  have scopes := the_personal_reading_of_image_and_likeness_requires_different_possessive_scopes human son father imageName likenessName owner image madeTo creature.1 genesis paul first second
  have separate : referent imageName ≠ referent likenessName := fun same => unlike (titles.1.symm.trans (same.trans titles.2))
  exact ⟨⟨scopes.1,separate⟩,⟨paul,genesis,titles.1 ▸ reading.1,titles.2 ▸ reading.2⟩,creature⟩

/-- II.16. The qualifying expression to the image applies to the likeness of a creature without parity. The Son’s natural birth makes him equal and excludes that qualification. SCTA pll2d16c4-d1e3524. SCTA pll2d16c4-d1e3519. -/
theorem the_natural_equality_of_the_begotten_image_excludes_the_qualification_to_the_image_that_fits_the_unequal_created_image {Subject : Type}
    (human son : Subject)
    (image equalToExemplar begotten created approaches toImage : Subject → Prop)
    (humanTitle : image human)
    (sonTitle : image son)
    (unequal : ¬ equalToExemplar human)
    (birth : begotten son)
    (equality : ∀ x, begotten x → equalToExemplar x)
    (creation : created human ∧ approaches human)
    (fromLikeness : ∀ x, created x → approaches x → ¬ equalToExemplar x → toImage x)
    (scope : ∀ x, toImage x → ¬ equalToExemplar x) :
    (image human ∧ toImage human ∧ ¬ equalToExemplar human) ∧ (image son ∧ equalToExemplar son ∧ ¬ toImage son) ∧ ¬ (∀ x, image x → toImage x) := by
  have earlier := created_image_does_not_entail_equality_with_exemplar human son image equalToExemplar begotten humanTitle unequal birth equality
  have added := fromLikeness human creation.1 creation.2 unequal
  have excluded : ¬ toImage son := fun title => scope son title earlier.1
  exact ⟨⟨humanTitle,added,unequal⟩,⟨sonTitle,earlier.1,excluded⟩,fun all => excluded (all son sonTitle)⟩

/-- II.16. In the second distribution SCTA allows truth as the object of love alongside virtue. The Magister and Vetera Novis witnesses name virtue only. In either case the operations of knowing and loving remain distinguished. SCTA pll2d16c3-d1e3588. -/
theorem the_added_alternative_love_of_truth_in_one_witness_preserves_the_distinction_between_knowing_and_loving_an_object {Witness Object Operation : Type}
    (shorter longer : Witness)
    (virtue truth : Object)
    (knowing loving : Operation)
    (objectOfLikeness : Witness → Object → Prop)
    (imageOperation likenessOperation : Witness → Operation)
    (different : virtue ≠ truth)
    (forms : knowing ≠ loving)
    (shortText : ∀ x, objectOfLikeness shorter x ↔ x = virtue)
    (longText : ∀ x, objectOfLikeness longer x ↔ x = virtue ∨ x = truth)
    (assignment : ∀ w, imageOperation w = knowing ∧ likenessOperation w = loving) :
    (objectOfLikeness shorter virtue ∧ objectOfLikeness longer virtue) ∧ (objectOfLikeness longer truth ∧ ¬ objectOfLikeness shorter truth) ∧ shorter ≠ longer ∧ (∀ w, imageOperation w ≠ likenessOperation w) := by
  have shorterVirtue := (shortText virtue).2 rfl
  have longerVirtue := (longText virtue).2 (Or.inl rfl)
  have longerTruth := (longText truth).2 (Or.inr rfl)
  have excluded : ¬ objectOfLikeness shorter truth := fun h => different ((shortText truth).1 h).symm
  exact ⟨⟨shorterVirtue,longerVirtue⟩,⟨longerTruth,excluded⟩,(fun same => excluded (same ▸ longerTruth)),fun w same => forms ((assignment w).1.symm.trans (same.trans (assignment w).2))⟩

/-- II.16. The third proposal places likeness in the soul’s immortal and indivisible nature and image in formal features that express the exemplar. Albert explains the possibility by distinguishing an intrinsic ground from consequent properties. SCTA pll2d16c3-d1e3591. -/
theorem the_third_reading_can_place_likeness_in_the_souls_nature_and_image_in_the_powers_that_represent_the_exemplar {Ground : Type}
    (soulNature mentalPowers : Ground)
    (substantial represents immortal indivisible likenessGround imageGround : Ground → Prop)
    (nature : substantial soulNature ∧ immortal soulNature ∧ indivisible soulNature)
    (formal : represents mentalPowers)
    (resemblance : ∀ x, substantial x → immortal x → indivisible x → likenessGround x)
    (representation : ∀ x, represents x → imageGround x)
    (distinction : ∀ x, imageGround x → ¬ substantial x) :
    (likenessGround soulNature ∧ ¬ imageGround soulNature) ∧ (imageGround mentalPowers ∧ ¬ substantial mentalPowers) ∧ soulNature ≠ mentalPowers ∧ ¬ (∀ x, likenessGround x → imageGround x) := by
  have likeness := resemblance soulNature nature.1 nature.2.1 nature.2.2
  have image := representation mentalPowers formal
  have different : ¬ imageGround soulNature := fun h => distinction soulNature h nature.1
  exact ⟨⟨likeness,different⟩,⟨image,distinction mentalPowers image⟩,(fun same => different (same ▸ image)),fun uniform => different (uniform soulNature likeness)⟩

end Lombard
