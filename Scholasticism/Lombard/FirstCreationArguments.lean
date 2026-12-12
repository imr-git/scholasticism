import Scholasticism.Lombard.HumanIntentionArguments
import Scholasticism.Lombard.CreationAndAngelicTime
namespace Lombard

/-- II.1.3 §§1–3. SCTA pll2d1c3-d1e3514. One state of will can ground a temporal effect without a transition in the will. -/
theorem novelty_of_a_created_effect_does_not_require_a_new_will_in_its_maker {Time Will : Type}
    (earlier later : Time)
    (willAt : Time → Will)
    (existsAt : Time → Prop)
    (unchanged : willAt earlier = willAt later)
    (notYet : ¬ existsAt earlier)
    (created : existsAt later) :
    ¬ (∃ present : Will → Prop, ∀ t, existsAt t ↔ present (willAt t)) := by
  rintro ⟨present, readings⟩
  have atLater := (readings later).mp created
  have atEarlier : present (willAt earlier) := unchanged ▸ atLater
  exact notYet ((readings earlier).mpr atEarlier)

/-- II.1.6 §2. SCTA pll2d1c6-d1e3517. The appeal to the will whose cause is not to be sought uses I.45.4. -/
theorem the_almighty_will_to_unite_soul_and_body_needs_no_earlier_efficient_cause {Being Work : Type}
    (will : Being)
    (embodiment : Work)
    (wills : Being → Work → Prop)
    (causes greater : Being → Being → Prop)
    (choice : wills will embodiment)
    (priority : ∀ a b, causes a b → greater a b)
    (supreme : ∀ a, ¬ greater a will) :
    wills will embodiment ∧ ¬ (∃ a, causes a will) := by
  exact ⟨choice, a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle will causes greater priority supreme⟩

/-- II.1.6 §§3–4. SCTA pll2d1c6-d1e3520, pll2d1c6-d1e3547. The actual union of body and soul defeats a universal exclusion based on disparity alone. -/
theorem a_union_of_unequal_natures_defeats_inequality_as_a_bar_to_all_union {Nature : Type}
    (soul body : Nature)
    (unequal united : Nature → Nature → Prop)
    (disparity : unequal soul body)
    (embodiment : united soul body) :
    ¬ (∀ a b, unequal a b → ¬ united a b) := by
  intro obstacle
  exact obstacle soul body disparity embodiment

/-- II.2.1 §2. SCTA pll2d2c1-d1e3519. The attribute created distinguishes the referent in Sirach from divine Wisdom. -/
theorem the_first_created_wisdom_is_not_the_uncreated_divine_wisdom {Being : Type}
    (angelicWisdom divineWisdom : Being)
    (created : Being → Prop)
    (testimony : created angelicWisdom)
    (divinity : ¬ created divineWisdom) :
    angelicWisdom ≠ divineWisdom := by
  intro identity
  exact divinity (identity ▸ testimony)

/-- II.2.1 §§3–4. SCTA pll2d2c1-d1e3567. Equal beginnings forbid temporal priority although dignity is unequal. -/
theorem priority_in_dignity_need_not_be_priority_in_time {Being : Type}
    (angel matter : Being)
    (beginsAt : Being → Nat)
    (nobler : Being → Being → Prop)
    (rank : nobler angel matter)
    (common : beginsAt angel = beginsAt matter) :
    nobler angel matter ∧ ¬ (beginsAt angel < beginsAt matter) := by
  exact ⟨rank, by omega⟩

/-- II.2.5. SCTA pll2d2c5-d1e3514. Having form of nature initially and lacking the further form excludes a single undifferentiated sense of form. -/
theorem form_in_one_respect_coexists_with_an_absence_of_form_in_another {Subject Form : Type}
    (angel : Subject)
    (nature confirmation : Form)
    (hasForm : Subject → Form → Prop)
    (received : hasForm angel nature)
    (notYet : ¬ hasForm angel confirmation) :
    nature ≠ confirmation := by
  intro identity
  exact notYet (identity ▸ received)

/-- II.1. The analogy of the sun’s heat tests the transfer of a new effect to a new condition of the cause. SCTA pll2d1c3-d1e3514. -/
theorem a_change_in_a_solar_effect_is_no_universal_test_for_a_change_in_its_source {Time Heat : Type}
    (before after : Time)
    (sourceHeat : Time → Heat)
    (effect : Time → Prop)
    (continuity : sourceHeat before = sourceHeat after)
    (first : ¬ effect before)
    (produced : effect after) :
    before ≠ after ∧ ¬ (∀ a b, ¬ effect a → effect b → sourceHeat a ≠ sourceHeat b) := by
  exact ⟨fun same => first (same ▸ produced), fun all => all before after first produced continuity⟩

/-- II.2. The purportedly first created wisdom must first be distinguished from the uncreated divine wisdom. An exclusivist temporal reading then conflicts with the competing scriptural assertion about heaven and earth. Compare pll2d2c1-d1e3516, pll2d2c1-d1e3519 and pll2d2c1-d1e3534. SCTA pll2d2c1-d1e3555. -/
theorem the_strict_temporal_reading_of_sirach_conflicts_with_genesis_when_both_name_the_first_creatures {Being : Type}
    (angel divineWisdom matter : Being)
    (created : Being → Prop)
    (earlier : Being → Being → Prop)
    (spirit : created angel)
    (divinity : ¬ created divineWisdom)
    (body : created matter)
    (different : matter ≠ angel)
    (genesis : ∀ x, created x → ¬ earlier x matter) :
    angel ≠ divineWisdom ∧ ¬ earlier angel matter ∧ ¬ (∀ x, created x → x ≠ angel → earlier angel x) := by
  have differentWisdom := the_first_created_wisdom_is_not_the_uncreated_divine_wisdom angel divineWisdom created spirit divinity
  have notEarlier := genesis angel spirit
  exact ⟨differentWisdom, notEarlier, fun exclusive => notEarlier (exclusive matter body different)⟩

/-- II.2. The rival reading of Jerome distinguishes duration of angelic service from changes measured by the world’s cycles. Its greater domain is essential to allowing the service before the corporeal world. SCTA pll2d2c3-d1e3531. -/
theorem the_ages_proposed_by_readers_of_jerome_would_have_to_extend_beyond_the_cycles_of_the_world {Stage : Type}
    (service worldBeginning : Stage)
    (prior : Stage → Stage → Prop)
    (inWorldTime angelsServe : Stage → Prop)
    (alleged : prior service worldBeginning)
    (serviceThere : angelsServe service)
    (firstCycle : ∀ t, inWorldTime t → ¬ prior t worldBeginning)
    (onset : inWorldTime worldBeginning) :
    (angelsServe service ∧ ¬ inWorldTime service) ∧ service ≠ worldBeginning ∧ ¬ (∀ s, angelsServe s → inWorldTime s) := by
  have outside : ¬ inWorldTime service := fun t => firstCycle service t alleged
  exact ⟨⟨serviceThere, outside⟩, fun same => outside (same.symm ▸ onset), fun limited => outside (limited service serviceThere)⟩

/-- II.1. The same Latin verb ranges over making in some scriptural contexts and is reserved for production without prior matter in its proper use. SCTA pll2d1c2-d1e3514. -/
theorem the_scriptural_synonymy_of_creating_and_making_preserves_the_narrower_proper_sense_of_creation {Act Context : Type}
    (work : Act)
    (proper broad : Context)
    (fromNothing fromMatter : Act → Prop)
    (calledCreation : Context → Act → Prop)
    (formed : fromMatter work)
    (substrate : ¬ fromNothing work)
    (strictMeaning : ∀ x, calledCreation proper x ↔ fromNothing x)
    (scripturalUsage : ∀ x, calledCreation broad x ↔ (fromNothing x ∨ fromMatter x)) :
    (∀ x, calledCreation proper x → calledCreation broad x) ∧ (∃ x, calledCreation broad x ∧ ¬ calledCreation proper x) ∧ proper ≠ broad := by
  have scope := making_has_wider_scope_than_creation fromNothing fromMatter work formed substrate
  obtain ⟨w,made,priorMaterial⟩ := scope.2
  have broadly := (scripturalUsage w).2 made
  have narrowly : ¬ calledCreation proper w := fun said => priorMaterial ((strictMeaning w).1 said)
  exact ⟨fun x hx => (scripturalUsage x).2 (scope.1 x ((strictMeaning x).1 hx)),⟨w,broadly,narrowly⟩,fun same => narrowly (same ▸ broadly)⟩

/-- II.1. The dual origin given at the end of the account of embodiment supplies a concrete instance of chapter 2 on God producing both from a substrate and without one. SCTA pll2d1c6-d1e3547. -/
theorem the_same_maker_gives_being_to_the_soul_without_a_substrate_and_forms_the_body_from_earth {Work Maker : Type}
    (soul body : Work)
    (god : Maker)
    (maker : Work → Maker)
    (fromNothing fromEarth : Work → Prop)
    (origin : fromNothing soul)
    (formed : fromEarth body)
    (earth : ∀ x, fromEarth x → ¬ fromNothing x)
    (one : maker soul = god)
    (other : maker body = god) :
    (maker soul = maker body ∧ soul ≠ body) ∧ (∃ x, maker x = god ∧ fromNothing x) ∧ (∃ x, maker x = god ∧ fromEarth x ∧ ¬ fromNothing x) := by
  have material := earth body formed
  exact ⟨⟨one.trans other.symm,fun same => material (same ▸ origin)⟩,⟨soul,one,origin⟩,body,other,formed,material⟩

/-- II.1. The initial division of rational creatures is recalled in the last chapter. Sharing the rational capacity for beatitude does not imply identical bodily constitution. SCTA pll2d1c6-d1e3561. -/
theorem an_angel_and_a_human_share_the_rational_end_while_only_the_human_whole_includes_a_body {Creature : Type}
    (angel human : Creature)
    (rational spiritualPart whollySpiritual embodied orderedToBeatitude : Creature → Prop)
    (angelic : rational angel ∧ whollySpiritual angel)
    (humanity : rational human ∧ spiritualPart human ∧ embodied human)
    (purity : ∀ x, whollySpiritual x → ¬ embodied x)
    (endRule : ∀ x, rational x → orderedToBeatitude x) :
    (orderedToBeatitude angel ∧ orderedToBeatitude human) ∧ (whollySpiritual angel ∧ ¬ whollySpiritual human) ∧ (spiritualPart human ∧ angel ≠ human) := by
  have unbodied := purity angel angelic.2
  have mixed : ¬ whollySpiritual human := fun all => purity human all humanity.2.2
  exact ⟨⟨endRule angel angelic.1,endRule human humanity.1⟩,⟨angelic.2,mixed⟩,humanity.2.1,fun same => unbodied (same ▸ humanity.2.2)⟩

/-- II.1. The final proposed reason for embodiment places merit in serving God in the body. The grant of embodiment by itself leaves the exercise of that service open. SCTA pll2d1c6-d1e3547. -/
theorem the_proposed_crown_for_embodied_service_depends_on_the_service_and_does_not_follow_from_embodiment_alone {Person : Type}
    (faithful neglectful : Person)
    (embodied servesInBody eligibleByThisService : Person → Prop)
    (bodies : embodied faithful ∧ embodied neglectful)
    (service : servesInBody faithful)
    (omission : ¬ servesInBody neglectful)
    (merit : ∀ p, embodied p → servesInBody p → eligibleByThisService p)
    (ground : ∀ p, eligibleByThisService p → servesInBody p) :
    (eligibleByThisService faithful ∧ ¬ eligibleByThisService neglectful) ∧ ¬ (∀ p, embodied p → eligibleByThisService p) := by
  have good := merit faithful bodies.1 service
  have none : ¬ eligibleByThisService neglectful := fun h => omission (ground neglectful h)
  exact ⟨⟨good,none⟩,fun all => none (all neglectful bodies.2)⟩

/-- II.2. In the Master’s reading the faithful and the rebel began in one created heaven. Rising in pride and remaining without fault then explain their different histories. Luke names the one who fell; the initial universality is an additional premise. SCTA pll2d2c4-d1e3517. -/
theorem the_rebel_and_the_faithful_angel_share_their_first_dwelling_while_only_one_is_reported_to_leave_it {Angel Time : Type}
    (lucifer faithful : Angel)
    (first later : Time)
    (dwells : Angel → Time → Prop)
    (proud : Angel → Prop)
    (common : ∀ p, dwells p first)
    (revolt : proud lucifer)
    (perseverance : ¬ proud faithful)
    (departure : ∀ p, proud p → ¬ dwells p later)
    (remains : ∀ p, ¬ proud p → dwells p later) :
    (dwells lucifer first ∧ dwells faithful first) ∧ (¬ dwells lucifer later ∧ dwells faithful later) ∧ (lucifer ≠ faithful ∧ first ≠ later) ∧ ¬ (∀ p, dwells p first → dwells p later) := by
  have gone := departure lucifer revolt
  have stayed := remains faithful perseverance
  refine ⟨⟨common lucifer,common faithful⟩,⟨gone,stayed⟩,⟨?_,?_⟩,fun noLoss => gone (noLoss lucifer (common lucifer))⟩
  · intro same
    exact perseverance (same ▸ revolt)
  · intro same
    exact gone (same ▸ common lucifer)

/-- II.2. The objection identifies the heaven sought in Isaiah 14 with the empyrean already possessed. On a reading of ascent as first acquisition, that yields a contradiction. The Master identifies an alternative object as the divine height the speaker claims. Aquinas’s earlier second contrary argument repeats the exclusion of the empyrean. SCTA pl-l2d2c6-d1e113. -/
theorem isaiahs_ascent_cannot_be_a_first_entry_into_the_heaven_already_possessed_but_can_name_a_desired_height {End : Type}
    (empyrean divineHeight object : End)
    (has seeks : End → Prop)
    (dwelling : Prop)
    (original : dwelling)
    (creation : dwelling → has empyrean)
    (creature : ¬ has divineHeight)
    (desire : seeks object)
    (newEnd : ∀ x, seeks x → ¬ has x)
    (alternatives : object = empyrean ∨ object = divineHeight) :
    (has empyrean ∧ ¬ seeks empyrean) ∧ (object = divineHeight ∧ seeks divineHeight ∧ ¬ has divineHeight) ∧ (divineHeight ≠ empyrean ∧ object ≠ empyrean) := by
  have here := creation original
  have different := lucifers_aspiration_is_not_return_to_his_place empyrean divineHeight has here creature
  have noReturn : ¬ seeks empyrean := fun returnThere => newEnd empyrean returnThere here
  have noPlace : object ≠ empyrean := fun place => noReturn (place ▸ desire)
  have goalHeight := alternatives.resolve_left noPlace
  exact ⟨⟨here,noReturn⟩,⟨goalHeight,goalHeight ▸ desire,creature⟩,different,noPlace⟩

/-- II.2. Strabo’s gloss names brightness as the reason for the fiery name of the empyrean. The etymological inference concerns what grounds the name. Retaining the same appellation and luminous property leaves open a difference in thermal properties. SCTA pll2d2c4-d1e3542. -/
theorem the_predicate_fiery_can_mark_the_glossators_appeal_to_splendor_without_committing_him_to_an_inference_from_heat {Thing Quality : Type}
    (heaven : Thing)
    (brightness heat : Quality)
    (groundsName : Quality → Prop)
    (has : Thing → Quality → Prop)
    (calledFiery : Thing → Prop)
    (light : has heaven brightness)
    (reason : groundsName brightness)
    (excluded : ¬ groundsName heat)
    (usage : ∀ x q, has x q → groundsName q → calledFiery x) :
    (calledFiery heaven ∧ has heaven brightness ∧ brightness ≠ heat) ∧ (∃ test : Quality → Prop, test brightness ∧ ¬ test heat ∧ (∀ q, test q → groundsName q → calledFiery heaven)) ∧ (∃ test : Quality → Prop, test brightness ∧ test heat ∧ (∀ q, test q → groundsName q → calledFiery heaven)) := by
  have named := usage heaven brightness light reason
  have different : brightness ≠ heat := fun same => excluded (same ▸ reason)
  exact ⟨⟨named,light,different⟩,⟨fun q => q = brightness,rfl,Ne.symm different,fun _ _ _ => named⟩,⟨fun _ => True,True.intro,True.intro,fun _ _ _ => named⟩⟩

/-- II.1. The proposed exemplar and the single uncreated source. SCTA pll2d1c1-d1e3514. SCTA pll2d1c1-d1e3514. -/
theorem the_createdness_of_an_exemplar_distinct_from_the_creator_denies_its_independent_eternity_without_denying_exemplarity {Being : Type}
    (creator exemplar material : Being)
    (made uncreated model : Being → Prop)
    (origin : ∀ x, x ≠ creator → made x)
    (meaning : ∀ x, uncreated x → ¬ made x)
    (distinct : exemplar ≠ creator ∧ material ≠ creator)
    (role : model exemplar) :
    (model exemplar ∧ made exemplar ∧ made material) ∧ (¬ uncreated exemplar ∧ ¬ uncreated material) ∧ ¬ (∀ x, model x → uncreated x) := by
  have unique := genesis_excludes_a_second_uncreated_principle creator made uncreated origin meaning
  have noModel : ¬ uncreated exemplar := fun h => distinct.1 (unique exemplar h)
  exact ⟨⟨role,origin exemplar distinct.1,origin material distinct.2⟩,⟨noModel,fun h => distinct.2 (unique material h)⟩,fun all => noModel (all exemplar role)⟩

/-- II.1. Why the sequence of the words does not date the works. SCTA pll2d1c3-d1e3531. SCTA pll2d1c3-d1e3531. -/
theorem the_order_of_naming_heaven_and_earth_does_not_impose_the_builders_sequence_on_their_first_production {Thing Time : Type}
    (heaven earth : Thing)
    (first : Time)
    (begins : Thing → Time)
    (spokenBefore : Thing → Thing → Prop)
    (earlier : Time → Time → Prop)
    (creation : begins heaven = first ∧ begins earth = first)
    (sequence : spokenBefore heaven earth)
    (strict : ∀ t, ¬ earlier t t) :
    (begins heaven = begins earth ∧ spokenBefore heaven earth) ∧ ¬ (∀ x y, spokenBefore x y → earlier (begins x) (begins y)) := by
  have together := creation.1.trans creation.2.symm
  refine ⟨⟨together,sequence⟩,?_⟩
  intro all
  have prior := all heaven earth sequence
  rw [together] at prior
  exact strict _ prior

/-- II.1. Whether the impossibility concerns harming or being harmed. SCTA pll2d1c3-d1e3534. SCTA pll2d1c3-d1e3534. -/
theorem the_passive_reading_excludes_harm_to_the_giver_while_the_active_reading_concerns_harm_done_by_the_giver {Person : Type}
    (giver recipient : Person)
    (harms : Person → Person → Prop)
    (diminished injured : Prop)
    (distinct : giver ≠ recipient)
    (loss : diminished → harms recipient giver)
    (wound : injured → harms giver recipient) :
    ((∀ x, ¬ harms x giver) → ¬ diminished) ∧ ((∀ x, ¬ harms giver x) → ¬ injured) ∧ (∃ r : Person → Person → Prop, r recipient giver ∧ ¬ r giver recipient) ∧ (∃ r : Person → Person → Prop, r giver recipient ∧ ¬ r recipient giver) := by
  refine ⟨fun immunity h => immunity recipient (loss h),fun innocence h => innocence recipient (wound h),?_,?_⟩
  · exact ⟨fun x y => x = recipient ∧ y = giver,⟨rfl,rfl⟩,fun h => distinct h.1⟩
  · exact ⟨fun x y => x = giver ∧ y = recipient,⟨rfl,rfl⟩,fun h => distinct h.1.symm⟩

/-- II.1. The human recipient of two kinds of service. SCTA pll2d1c4-d1e3546. SCTA pll2d1c4-d1e3546. -/
theorem the_beneficiary_of_both_services_can_be_the_human_between_the_world_and_the_creator {Being Service : Type}
    (god human : Being)
    (worldly worship : Service)
    (recipient : Service → Being)
    (benefits : Service → Being → Prop)
    (directions : recipient worldly = human ∧ recipient worship = god)
    (worldlyAid : benefits worldly human)
    (devotion : benefits worship human)
    (perfection : ¬ benefits worship god) :
    (benefits worldly human ∧ benefits worship human ∧ worldly ≠ worship) ∧ ¬ (∀ s x, benefits s x → x = recipient s) := by
  have distinct : human ≠ god := fun eq => perfection (eq ▸ devotion)
  have acts : worldly ≠ worship := fun eq => distinct (directions.1.symm.trans ((congrArg recipient eq).trans directions.2))
  exact ⟨⟨worldlyAid,devotion,acts⟩,fun all => distinct ((all worship human devotion).trans directions.2)⟩

/-- II.1. The three relations called ours. SCTA pll2d1c4-d1e3546. SCTA pll2d1c4-d1e3546. -/
theorem enjoyment_of_the_highest_good_fellowship_with_angels_and_service_from_lower_things_are_distinct_senses_of_ours {Being : Type}
    (god human angel lower : Being)
    (enjoy fellowship serves calledOurs : Being → Prop)
    (benefits owns : Being → Being → Prop)
    (high : enjoy god)
    (peer : fellowship angel)
    (low : serves lower)
    (different : god ≠ human)
    (aid : benefits angel human)
    (title : owns god angel)
    (exclusive : ∀ a b x, owns a x → owns b x → a = b)
    (ministry : ∀ x, benefits x human → serves x)
    (usage : ∀ x, enjoy x ∨ fellowship x ∨ serves x → calledOurs x) :
    (calledOurs god ∧ calledOurs angel ∧ calledOurs lower) ∧ (fellowship angel ∧ serves angel ∧ ¬ owns human angel) ∧ ¬ (∀ x, calledOurs x → owns human x) := by
  have rights := CreationAndAngelicTime.ministry_for_another_need_not_confer_dominion_on_the_beneficiary god human angel benefits owns different aid title exclusive
  have companion := usage angel (Or.inr (Or.inl peer))
  exact ⟨⟨usage god (Or.inl high),companion,usage lower (Or.inr (Or.inr low))⟩,⟨peer,ministry angel rights.1,rights.2⟩,fun all => rights.2 (all angel companion)⟩

/-- II.1. The same body in a different condition. SCTA pll2d1c6-d1e3547. SCTA pll2d1c6-d1e3547. -/
theorem the_glory_promised_to_embodied_humans_does_not_require_abandonment_of_their_own_bodies {Stage Body : Type}
    (creation glory : Stage)
    (bodyOf : Stage → Body)
    (glorified fellowship : Stage → Prop)
    (same : bodyOf creation = bodyOf glory)
    (earthly : ¬ glorified creation)
    (gift : glorified glory)
    (promise : ∀ s, glorified s → fellowship s) :
    (creation ≠ glory ∧ bodyOf creation = bodyOf glory ∧ fellowship glory) ∧ ¬ (∀ t u, ¬ glorified t → glorified u → bodyOf t ≠ bodyOf u) := by
  have stages : creation ≠ glory := fun eq => earthly (eq ▸ gift)
  exact ⟨⟨stages,same,promise glory gift⟩,fun all => all creation glory earthly gift same⟩

/-- II.1. The rule of obedience for the two orders. SCTA pll2d1c6-d1e3547. SCTA pll2d1c6-d1e3547. -/
theorem the_same_rule_of_obedience_can_preserve_one_order_in_its_dwelling_and_raise_another_to_a_new_one {Spirit : Type}
    (angel human : Spirit)
    (aboveAtFirst obeys aboveAtEnd : Spirit → Prop)
    (places : aboveAtFirst angel ∧ ¬ aboveAtFirst human)
    (faithful : obeys angel ∧ obeys human)
    (preserve : ∀ p, aboveAtFirst p → obeys p → aboveAtEnd p)
    (raiseUp : ∀ p, ¬ aboveAtFirst p → obeys p → aboveAtEnd p) :
    (aboveAtEnd angel ∧ aboveAtEnd human) ∧ (aboveAtFirst angel ∧ ¬ aboveAtFirst human) ∧ ¬ (∀ p, aboveAtEnd p → aboveAtFirst p) := by
  have remains := preserve angel places.1 faithful.1
  have reaches := raiseUp human places.2 faithful.2
  exact ⟨⟨remains,reaches⟩,places,fun all => places.2 (all human reaches)⟩

/-- II.1. What the bodily analogy establishes about blessed union. SCTA pll2d1c6-d1e3520. SCTA pll2d1c6-d1e3520. -/
theorem the_argument_from_disparity_removes_a_barrier_to_blessed_union_while_the_promise_supplies_its_positive_ground {Nature : Type}
    (soul flesh god : Nature)
    (unequal joined promised :  Nature → Nature → Prop)
    (disparity : unequal soul flesh)
    (union : joined soul flesh)
    (promise : promised soul god)
    (efficacy : ∀ x y, promised x y → joined x y) :
    (¬ (∀ x y, unequal x y → ¬ joined x y)) ∧ joined soul god := by
  have limit := a_union_of_unequal_natures_defeats_inequality_as_a_bar_to_all_union soul flesh unequal joined disparity union
  exact ⟨limit,efficacy soul god promise⟩

/-- II.1. How the two divisions give three subjects of study. SCTA pll2d1c6-d1e3564. SCTA pll2d1c6-d1e3564. -/
theorem the_two_divisions_of_creatures_yield_three_subjects_for_the_teaching_that_follows {Creature : Type}
    (rational embodied angel human lower : Creature → Prop)
    (scope : ∀ x, ¬ rational x → embodied x)
    (spirit : ∀ x, angel x ↔ rational x ∧ ¬ embodied x)
    (animal : ∀ x, human x ↔ rational x ∧ embodied x)
    (body : ∀ x, lower x ↔ ¬ rational x ∧ embodied x) :
    (∀ x, angel x ∨ human x ∨ lower x) ∧ (∀ x, angel x → ¬ human x) ∧ (∀ x, lower x → ¬ angel x ∧ ¬ human x) := by
  constructor
  · intro x
    by_cases r : rational x
    · by_cases e : embodied x
      · exact Or.inr (Or.inl ((animal x).2 ⟨r,e⟩))
      · exact Or.inl ((spirit x).2 ⟨r,e⟩)
    · exact Or.inr (Or.inr ((body x).2 ⟨r,scope x r⟩))
  · exact ⟨fun x a m => ((spirit x).1 a).2 (((animal x).1 m).2),fun x l => ⟨fun a => ((body x).1 l).1 (((spirit x).1 a).1),fun m => ((body x).1 l).1 (((animal x).1 m).1)⟩⟩

/-- II.1. An operative cause and a moving artisan. SCTA pll2d1c3-d1e3514. SCTA pll2d1c3-d1e3514. -/
theorem a_new_work_without_bodily_motion_can_satisfy_the_causal_sense_of_making_without_satisfying_the_artisans_sense {Time Will : Type}
    (before after : Time)
    (willAt : Time → Will)
    (existsAt : Time → Prop)
    (causes moves artisanActs causalActs : Prop)
    (unchanged : willAt before = willAt after)
    (absent : ¬ existsAt before)
    (newWork : existsAt after)
    (maker : causes)
    (calm : ¬ moves)
    (bodily : artisanActs → moves)
    (agency : causes → causalActs) :
    (causalActs ∧ ¬ artisanActs) ∧ ¬ (∃ p : Will → Prop, ∀ t, existsAt t ↔ p (willAt t)) := by
  have distinction := novelty_of_a_created_effect_does_not_require_a_new_will_in_its_maker before after willAt existsAt unchanged absent newWork
  exact ⟨⟨agency maker,fun act => calm (bodily act)⟩,distinction⟩

/-- II.1. Creation for God and the creature’s gain. SCTA pll2d1c4-d1e3546. SCTA pll2d1c4-d1e3546. -/
theorem absence_of_need_in_the_creator_and_the_receipt_of_a_gift_by_the_creature_answer_different_questions_about_its_end {Being Perfection : Type}
    (human god : Being)
    (understands loves enjoys : Being → Prop)
    (hasAlready gains : Perfection → Prop)
    (benefits : Being → Prop)
    (rational : understands human)
    (love : ∀ x, understands x → loves x)
    (fruition : ∀ x, loves x → enjoys x)
    (fullness : ∀ p, hasAlready p)
    (gain : ∀ p, gains p → ¬ hasAlready p)
    (fruit : ∀ x, enjoys x → benefits x)
    (need : benefits god → (∃ p, gains p)) :
    (benefits human ∧ ¬ benefits god) ∧ human ≠ god := by
  have limits := worship_benefits_the_creature_without_perfecting_god human understands loves enjoys hasAlready gains rational love fruition fullness gain
  have gained := fruit human limits.1
  have noGain : ¬ benefits god := fun h => limits.2 (need h)
  exact ⟨⟨gained,noGain⟩,fun eq => noGain (eq ▸ gained)⟩

/-- II.1. A first created time and the proposal of an eternal world. SCTA pll2d1c3-d1e3531. SCTA pll2d1c3-d1e3531. -/
theorem a_world_present_at_the_first_time_cannot_have_a_strictly_earlier_world_at_every_time_of_its_existence {Time : Type}
    (first : Time)
    (worldAt : Time → Prop)
    (earlier : Time → Time → Prop)
    (eternalCreator : Prop)
    (beginning : worldAt first)
    (firstTime : ∀ t, ¬ earlier t first)
    (eternal : eternalCreator) :
    eternalCreator ∧ ¬ (∃ t, earlier t first) ∧ ¬ (∀ t, worldAt t → ∃ s, earlier s t ∧ worldAt s) := by
  refine ⟨eternal,fun ⟨t,h⟩ => firstTime t h,?_⟩
  intro alwaysBefore
  obtain ⟨s,prior,_⟩ := alwaysBefore first beginning
  exact firstTime s prior

/-- II.1. Possessing the same good in different degrees. SCTA pll2d1c4-d1e3514. SCTA pll2d1c4-d1e3514. -/
theorem a_shared_intelligible_good_can_be_possessed_with_unequal_fullness_by_two_rational_creatures {Subject Good : Type}
    (first second : Subject)
    (highest : Good)
    (object : Subject → Good)
    (understanding possession : Subject → Nat)
    (common : object first = highest ∧ object second = highest)
    (growth : understanding first < understanding second)
    (measure : ∀ x y, object x = object y → understanding x < understanding y → possession x < possession y) :
    (object first = object second ∧ possession first < possession second) ∧ ¬ (∀ x y, object x = object y → possession x = possession y) := by
  have one := common.1.trans common.2.symm
  have fuller := measure first second one growth
  exact ⟨⟨one,fuller⟩,fun all => (Nat.ne_of_lt fuller) (all first second one)⟩

/-- II.2. Three uses of the name wisdom. SCTA pll2d2c1-d1e3519. -/
theorem the_son_and_the_common_divine_wisdom_are_excluded_from_created_wisdom_on_a_ground_distinct_from_begetting {Sense : Type}
    (createdUse sonUse commonUse : Sense)
    (made begotten proceeds : Sense → Prop)
    (creature : made createdUse)
    (personal : ¬ made sonUse ∧ begotten sonUse)
    (essential : ¬ made commonUse ∧ ¬ begotten commonUse ∧ ¬ proceeds commonUse) :
    (createdUse ≠ sonUse ∧ createdUse ≠ commonUse) ∧ (sonUse ≠ commonUse ∧ ¬ proceeds commonUse) := by
  have excludesSon := the_first_created_wisdom_is_not_the_uncreated_divine_wisdom createdUse sonUse made creature personal.1
  have excludesCommon := the_first_created_wisdom_is_not_the_uncreated_divine_wisdom createdUse commonUse made creature essential.1
  exact ⟨⟨excludesSon,excludesCommon⟩,⟨fun eq => essential.2.1 (eq ▸ personal.2),essential.2.2⟩⟩

/-- II.2. Reading all together in Sirach. SCTA pll2d2c1-d1e3567. -/
theorem one_creator_of_all_things_and_a_common_first_instant_of_angel_and_matter_have_distinct_evidential_requirements {Creature : Type}
    (angel matter : Creature)
    (created : Creature → Prop)
    (beginsTogether beginsApart : Creature → Nat)
    (allCreated : ∀ x, created x)
    (same : beginsTogether angel = beginsTogether matter)
    (different : beginsApart angel ≠ beginsApart matter) :
    (created angel ∧ created matter) ∧ (beginsTogether angel = beginsTogether matter ∧ beginsApart angel ≠ beginsApart matter) ∧ ¬ (∀ dates : Creature → Nat, (∀ x, created x) → dates angel = dates matter) := by
  exact ⟨⟨allCreated angel,allCreated matter⟩,⟨same,different⟩,fun universal => different (universal beginsApart allCreated)⟩

/-- II.2. Nothing earlier and everything later. SCTA pll2d2c1-d1e3567. -/
theorem nothing_earlier_than_the_angel_does_not_mean_that_every_other_creature_is_later {Being : Type}
    (angel matter : Being)
    (begins : Being → Nat)
    (nobler : Being → Being → Prop)
    (dignity : nobler angel matter)
    (common : begins angel = begins matter)
    (first : ∀ x, ¬ begins x < begins angel)
    (distinct : matter ≠ angel) :
    (nobler angel matter ∧ (∀ x, ¬ begins x < begins angel)) ∧ ¬ (∀ x, x ≠ angel → begins angel < begins x) := by
  have noPriority := priority_in_dignity_need_not_be_priority_in_time angel matter begins nobler dignity common
  exact ⟨⟨noPriority.1,first⟩,fun all => noPriority.2 (all matter distinct)⟩

/-- II.2. What later creatures add to the question of lordship. SCTA pll2d2c2-d1e3517. -/
theorem lordship_over_time_at_its_beginning_does_not_date_lordship_over_the_man_who_begins_later {Time : Type}
    (first later : Time)
    (earlier : Time → Time → Prop)
    (lordOfTime humanExists lordOfHuman : Time → Prop)
    (noEarlier : ∀ t, ¬ earlier t first)
    (origin : lordOfTime first)
    (absent : ¬ humanExists first)
    (related : ∀ t, lordOfHuman t → humanExists t)
    (laterRule : lordOfHuman later) :
    (lordOfTime first ∧ ¬ (∃ t, earlier t first ∧ ¬ lordOfTime t)) ∧ (¬ lordOfHuman first ∧ lordOfHuman later ∧ first ≠ later) := by
  have earliest := CreationAndAngelicTime.being_lord_when_time_begins_entails_no_preceding_time_without_lordship first first first earlier lordOfTime noEarlier rfl rfl origin
  have notYet : ¬ lordOfHuman first := fun h => absent (related first h)
  exact ⟨earliest,notYet,laterRule,fun eq => notYet (eq ▸ laterRule)⟩

/-- II.2. A spirit considered apart from conversion. SCTA pll2d2c5-d1e3514. -/
theorem the_capacity_of_a_spirit_for_life_apart_from_conversion_does_not_by_itself_date_its_actual_conversion {Reading : Type}
    (immediate delayed : Reading)
    (turns perfected : Reading → Prop)
    (condition : ∀ r, perfected r → turns r)
    (atOnce : turns immediate ∧ perfected immediate)
    (waiting : ¬ turns delayed) :
    (perfected immediate ∧ ¬ perfected delayed) ∧ ¬ (∀ r, ¬ turns r) := by
  exact ⟨⟨atOnce.2,fun p => waiting (condition delayed p)⟩,fun all => all immediate atOnce.1⟩

/-- II.2. Stars and sons in Job’s praise. SCTA pll2d2c4-d1e3577. -/
theorem the_morning_stars_and_sons_in_jobs_address_supply_one_company_of_witnesses_on_bedes_interpretation {Being Time : Type}
    (foundation : Time)
    (star son angel : Being → Prop)
    (praises existsAt : Being → Time → Prop)
    (song : ∃ x, star x ∧ praises x foundation)
    (gloss : ∀ x, star x ↔ angel x)
    (sons : ∀ x, son x ↔ angel x)
    (living : ∀ x t, praises x t → existsAt x t) :
    (∃ x, angel x ∧ existsAt x foundation) ∧ (∃ x, star x ∧ son x ∧ praises x foundation) ∧ ¬ (∀ x, star x → ¬ son x) := by
  have witness := CreationAndAngelicTime.the_praise_in_job_requires_an_angelic_witness_at_the_foundation foundation star angel praises existsAt song (fun x s => (gloss x).1 s) living
  obtain ⟨p,s,praise⟩ := song
  have child := (sons p).2 ((gloss p).1 s)
  exact ⟨witness,⟨p,s,child,praise⟩,fun disjoint => disjoint p s child⟩

/-- II.2. What changes when matter or spirit receives further form. SCTA pll2d2c5-d1e3514. -/
theorem the_first_conditions_of_matter_and_spirit_exclude_different_subsequent_forms_under_the_same_comparison {Subject Form : Type}
    (world angel : Subject)
    (confusion order nature conversion : Form)
    (hasForm : Subject → Form → Prop)
    (mixture : hasForm world confusion)
    (undivided : ¬ hasForm world order)
    (alive : hasForm angel nature)
    (waiting : ¬ hasForm angel conversion) :
    (confusion ≠ order ∧ nature ≠ conversion) ∧ (¬ (∀ f, ¬ hasForm world f) ∧ ¬ (∀ f, ¬ hasForm angel f)) := by
  have physical := form_in_one_respect_coexists_with_an_absence_of_form_in_another world confusion order hasForm mixture undivided
  have spiritual := form_in_one_respect_coexists_with_an_absence_of_form_in_another angel nature conversion hasForm alive waiting
  exact ⟨⟨physical,spiritual⟩,fun none => none confusion mixture,fun none => none nature alive⟩

/-- II.2. Which span does Jerome measure?. SCTA pll2d2c3-d1e3531. -/
theorem the_count_of_years_for_our_world_does_not_measure_the_service_that_jeromes_readers_put_outside_its_cycles {Reading : Type}
    (short long : Reading)
    (worldYears assignedEarlierYears : Reading → Nat)
    (fixed : worldYears short = worldYears long)
    (bounds : worldYears short < 6000)
    (different : assignedEarlierYears short ≠ assignedEarlierYears long) :
    (worldYears long < 6000 ∧ worldYears short < 6000) ∧ ¬ (∃ f : Nat → Nat, ∀ r, assignedEarlierYears r = f (worldYears r)) := by
  refine ⟨⟨fixed ▸ bounds,bounds⟩,?_⟩
  rintro ⟨f,measure⟩
  exact different ((measure short).trans ((congrArg f fixed).trans (measure long).symm))

/-- II.2. Two temporal readings and Augustine’s third question. SCTA pll2d2c1-d1e3567. -/
theorem augustines_reading_in_the_word_can_accompany_a_temporal_beginning_without_making_the_word_the_first_created_instant {Being : Type}
    (word world : Being)
    (made firstWork : Being → Prop)
    (through : Being → Being → Prop)
    (divine : ¬ made word)
    (initial : firstWork world)
    (work : ∀ x, firstWork x → made x)
    (source : through world word) :
    (firstWork world ∧ through world word ∧ world ≠ word) ∧ ¬ (∀ x p, firstWork x → through x p → firstWork p) := by
  have separation : world ≠ word := fun eq => divine (eq ▸ work world initial)
  exact ⟨⟨initial,source,separation⟩,fun all => divine (work word (all world word initial source))⟩

/-- II.2. Before the ages, from the ages, and within the ages. SCTA pll2d2c3-d1e3514. -/
theorem the_beginning_of_the_ages_with_creation_does_not_put_every_individual_creature_at_the_first_instant {Being : Type}
    (world person : Being)
    (first : Nat)
    (begins : Being → Nat)
    (created : Being → Prop)
    (order : created world ∧ begins world = first)
    (individual : created person ∧ first < begins person)
    (boundary : ∀ x, created x → first ≤ begins x) :
    (∀ x, created x → ¬ begins x < first) ∧ (begins world ≠ begins person ∧ ¬ (∀ x, created x → begins x = first)) := by
  have later := individual.2
  refine ⟨fun x h => Nat.not_lt.mpr (boundary x h),?_,?_⟩
  · rw [order.2]
    exact Nat.ne_of_lt later
  · intro every
    exact (Nat.ne_of_lt later) (every person individual.1).symm

/-- II.2. Preference, report and assent. SCTA pll2d2c3-d1e3550. -/
theorem the_two_descriptions_of_jeromes_words_leave_the_masters_preference_distinct_from_an_unqualified_verdict {Reading : Type}
    (reportOnly endorsed : Reading)
    (reports assents prefersCommon : Reading → Prop)
    (words : reports reportOnly ∧ reports endorsed)
    (preference : prefersCommon reportOnly ∧ prefersCommon endorsed)
    (otherReading : ¬ assents reportOnly ∧ assents endorsed) :
    (∃ r, reports r ∧ prefersCommon r ∧ ¬ assents r) ∧ (∃ r, reports r ∧ prefersCommon r ∧ assents r) ∧ ¬ (∀ r, reports r ∧ prefersCommon r → ¬ assents r) := by
  exact ⟨⟨reportOnly,words.1,preference.1,otherReading.1⟩,⟨endorsed,words.2,preference.2,otherReading.2⟩,fun every => every endorsed ⟨words.2,preference.2⟩ otherReading.2⟩

/-- II.2. The additional testimony for the whole initial company. SCTA pll2d2c4-d1e3601. -/
theorem the_common_initial_habitation_requires_testimony_about_all_the_angels_in_addition_to_the_one_fall {Angel : Type}
    (fallen faithful : Angel)
    (angel falls fills resident : Angel → Prop)
    (rebel : angel fallen ∧ falls fallen)
    (loyal : angel faithful ∧ ¬ falls faithful)
    (fall : ∀ a, falls a → resident a)
    (company : ∀ a, angel a → fills a)
    (dwelling : ∀ a, fills a → resident a) :
    (resident fallen ∧ resident faithful ∧ (∀ a, angel a → resident a)) ∧ ¬ (∀ a, resident a → falls a) := by
  have allThere := fun a h => dwelling a (company a h)
  have stays := allThere faithful loyal.1
  exact ⟨⟨fall fallen rebel.2,stays,allThere⟩,fun test => loyal.2 (test faithful stays)⟩

end Lombard
