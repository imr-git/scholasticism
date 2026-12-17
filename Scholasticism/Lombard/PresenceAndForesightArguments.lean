import Scholasticism.Lombard.KnowledgeAndAuthorshipArguments
namespace Lombard

/-- I.37.1 §5. Ambrose contrasts the universal presence of the Spirit with the limits of each creature. -/
theorem the_omnipresent_spirit_cannot_be_a_locally_bounded_creature {Being Place : Type}
    (spirit : Being)
    (created : Being → Prop)
    (present : Being → Place → Prop)
    (limit : ∀ c, created c → ∃ p, ¬ present c p)
    (fills : ∀ p, present spirit p) :
    ¬ created spirit := by
  intro creature
  obtain ⟨p, missing⟩ := limit spirit creature
  exact missing (fills p)

/-- I.37.2 §3 and 3 §3. The return to the Spirit’s temporal gift separates presence, sanctifying possession and explicit cognition. -/
theorem a_sanctified_infant_can_receive_the_gift_before_explicit_knowledge {Person : Type}
    (adult infant : Person)
    (present possesses lovesGod knowsGod : Person → Prop)
    (universal : present adult)
    (lacksLove : ¬ lovesGod adult)
    (grace : ∀ p, possesses p → lovesGod p)
    (sanctified : possesses infant)
    (immaturity : ¬ knowsGod infant) :
    (∃ p, present p ∧ ¬ possesses p) ∧ ¬ (∀ p, possesses p → knowsGod p) := by
  exact ⟨universal_presence_need_not_include_sanctifying_possession adult present possesses lovesGod universal lacksLove grace,
    fun requiresKnowledge => immaturity (requiresKnowledge infant sanctified)⟩

/-- I.37.4 §§1–2. The sun’s rays supply a counterexample to inevitable contamination by contact. -/
theorem contact_with_an_unclean_object_need_not_defile_what_reaches_it {Agent Object : Type}
    (ray : Agent)
    (unclean : Object)
    (reaches : Agent → Object → Prop)
    (dirty : Object → Prop)
    (defiled : Agent → Prop)
    (contact : reaches ray unclean)
    (filth : dirty unclean)
    (purity : ¬ defiled ray) :
    ¬ (∀ a x, reaches a x → dirty x → defiled a) := by
  intro supposed
  exact purity (supposed ray unclean contact filth)

/-- I.37.6–8. Definite presence and dimensional extension have distinct conditions on the example of a created spirit. -/
theorem a_created_spirit_can_be_locally_limited_without_bodily_dimensions {Being Place : Type}
    (angel : Being)
    (here elsewhere : Place)
    (present : Being → Place → Prop)
    (extended : Being → Prop)
    (ministering : present angel here)
    (absent : ¬ present angel elsewhere)
    (incorporeal : ¬ extended angel) :
    (∃ p q, present angel p ∧ ¬ present angel q) ∧ ¬ extended angel := by
  exact ⟨⟨here, elsewhere, ministering, absent⟩, incorporeal⟩

/-- I.37.9 §§2–3. A new created terminus is compatible with failure of the abandonment condition for local motion. -/
theorem new_presence_to_a_creature_need_not_be_motion_between_places {Place : Type}
    (presentBefore presentAfter : Place → Prop)
    (newCreature motion : Prop)
    (creation : newCreature)
    (universal : ∀ p, presentAfter p)
    (departure : motion → ∃ p, presentBefore p ∧ ¬ presentAfter p) :
    newCreature ∧ ¬ motion := by
  refine ⟨creation, ?_⟩
  intro moved
  obtain ⟨p, _, missing⟩ := departure moved
  exact missing (universal p)

/-- I.38.1 §§1,5,8–9. The return to I.35’s domains excludes coercive authorship inferred from foreknowledge. -/
theorem foreknowledge_of_a_fault_cannot_make_god_the_author_of_every_foreknown_event {Event : Type}
    (fault : Event)
    (future foreknown prepared good caused : Event → Prop)
    (occurrence : future fault)
    (evil : ¬ good fault)
    (foresight : ∀ x, future x → foreknown x)
    (preparation : ∀ x, prepared x → good x)
    (authorship : ∀ x, caused x → good x) :
    (foreknown fault ∧ ¬ prepared fault) ∧ ¬ (∀ x, foreknown x → caused x) := by
  have scope := foreknown_evil_exceeds_the_scope_of_predestined_goods fault future foreknown prepared good occurrence evil foresight preparation
  exact ⟨scope, fun allCaused => evil (authorship fault (allCaused fault scope.1))⟩

/-- I.38.1 §6. A created source for divine knowledge conflicts with the absence of a created cause of the uncreated. -/
theorem a_temporal_work_cannot_be_the_origin_of_uncreated_knowledge {Being : Type}
    (work knowledge : Being)
    (created : Being → Prop)
    (causes : Being → Being → Prop)
    (temporal : created work)
    (eternal : ¬ created knowledge)
    (dependency : ∀ x y, created x → causes x y → created y) :
    ¬ causes work knowledge := by
  intro source
  exact eternal (dependency work knowledge temporal source)

/-- I.37 c.2. Lombard explicitly recalls I.17 when differentiating the special presence through the Spirit from ubiquity, and adds that the three indwell inseparably. SCTA pll1d37c2-d1e3575. -/
theorem the_shared_indwelling_of_the_three_remains_distinct_from_their_universal_presence {Person : Type}
    (creature saint : Person)
    (present hasSpirit lovesGod fatherDwells sonDwells : Person → Prop)
    (there : present creature)
    (withoutLove : ¬ lovesGod creature)
    (possession : ∀ p, hasSpirit p → lovesGod p)
    (gift : hasSpirit saint)
    (inseparable : ∀ p, hasSpirit p → fatherDwells p ∧ sonDwells p) :
    (∃ p, present p ∧ ¬ hasSpirit p) ∧ (∃ p, hasSpirit p ∧ fatherDwells p ∧ sonDwells p) := by
  have distinction := universal_presence_need_not_include_sanctifying_possession creature present hasSpirit lovesGod there withoutLove possession
  exact ⟨distinction, ⟨saint, gift, inseparable saint gift⟩⟩

/-- I.37 c.3 §1. Augustine considers divine indwelling before the existence of any created temple. SCTA pll1d37c3-d1e3504. -/
theorem the_temples_dependence_on_its_divine_inhabitant_does_not_reverse {Stage : Type}
    (before : Stage)
    (godExists templeExists upheld : Stage → Prop)
    (prior : godExists before)
    (unbuilt : ¬ templeExists before)
    (dependence : ∀ t, upheld t → godExists t) :
    ¬ (∀ t, godExists t → templeExists t) ∧ (∀ t, ¬ godExists t → ¬ upheld t) := by
  exact ⟨fun needs => unbuilt (needs before prior), fun t absent standing => absent (dependence t standing)⟩

/-- I.37 c.3 §5. Lombard reports a school explaining ubiquity through conservation of places and their inhabitants. SCTA pll1d37c3-d1e3638. -/
theorem the_reported_causal_reading_of_ubiquity_distinguishes_sustaining_each_place_from_occupying_it {Place : Type}
    (unoccupied : Place)
    (placeExists sustains occupies : Place → Prop)
    (places : ∀ p, placeExists p)
    (conservation : ∀ p, placeExists p → sustains p)
    (noOccupation : ¬ occupies unoccupied) :
    (∀ p, sustains p) ∧ ¬ (∀ p, sustains p → occupies p) := by
  have every := fun p => conservation p (places p)
  exact ⟨every, fun rule => noOccupation (rule unoccupied (every unoccupied))⟩

/-- I.38. Augustine mentions what would be asked, when, and whether it would be granted, within immutable foreknowledge. SCTA pll1d38c1-d1e3513. -/
theorem knowledge_of_future_petitions_and_of_both_answers_can_precede_creation_without_learning_from_their_occurrence {Stage Petition : Type}
    (before after : Stage)
    (first second : Petition)
    (granted : Petition → Prop)
    (knownRequest knownAnswer : Stage → Petition → Prop)
    (foreseen : ∀ p, knownRequest before p ∧ knownAnswer before p)
    (unchanged : ∀ p, knownAnswer before p ↔ knownAnswer after p)
    (grant : granted first)
    (refusal : ¬ granted second) :
    (knownRequest before first ∧ knownAnswer after first ∧ granted first) ∧ (knownRequest before second ∧ knownAnswer after second ∧ ¬ granted second) ∧ first ≠ second := by
  have firstKnown := foreseen first
  have secondKnown := foreseen second
  exact ⟨⟨firstKnown.1, (unchanged first).1 firstKnown.2, grant⟩, ⟨secondKnown.1, (unchanged second).1 secondKnown.2, refusal⟩, fun equal => refusal (equal ▸ grant)⟩

/-- I.38 c.2 §2. Once the author turns the assertion around ("everything
that happens is foreknown"), completeness of foreknowledge supplies its
joint reading. The earlier factivity result still excludes foreknowledge of
the particular event in an alternative in which God prevents it.
Quaracchi I, pp. 244–245, §359; SCTA pll1d38c2-d1e3511. -/
theorem the_joint_reading_of_all_events_being_foreknown_is_compatible_with_an_alternative_without_this_event {Order Event : Type} (actual : Order) (reading : Event)
    (occurs foreknown : Order → Event → Prop) (withheld : Order → Prop)
    (factive : ∀ w e, foreknown w e → occurs w e)
    (complete : ∀ w e, occurs w e → foreknown w e) (reads : occurs actual reading)
    (possible : ∃ w, withheld w) (prevents : ∀ w, withheld w → ¬ occurs w reading) :
    (¬ ∃ w e, occurs w e ∧ ¬ foreknown w e) ∧ foreknown actual reading ∧
      (∃ w, ¬ occurs w reading ∧ ¬ foreknown w reading) ∧
      ¬ (∀ w, foreknown w reading) := by
  obtain ⟨different, omission⟩ := possible
  have actualKnowledge := complete actual reading reads
  have contingency : ∃ w, ¬ occurs w reading := ⟨different, prevents different omission⟩
  obtain ⟨_, alternative⟩ := foreknowledge_is_infallible_in_each_circumstance actual
    (fun w => foreknown w reading) (fun w => occurs w reading)
    (fun w => factive w reading) actualKnowledge contingency
  refine ⟨?_, actualKnowledge, alternative, ?_⟩
  · rintro ⟨w, e, happens, unknown⟩
    exact unknown (complete w e happens)
  · intro unvarying
    obtain ⟨w, _, unknown⟩ := alternative
    exact unknown (unvarying w)

/-- I.38 c.2 §2. Logical independence of the two implications. The
valuations are tests of entailment, never models of divine knowledge.
SCTA pll1d38c2-d1e3511. -/
theorem excluding_false_foresight_and_excluding_unforeseen_events_are_distinct_logical_requirements :
    (∃ (occurs foreknown : Unit → Prop),
      (∀ e, foreknown e → occurs e) ∧ ¬ (∀ e, occurs e → foreknown e)) ∧
    (∃ (occurs foreknown : Unit → Prop),
      (∀ e, occurs e → foreknown e) ∧ ¬ (∀ e, foreknown e → occurs e)) := by
  constructor
  · exact ⟨fun _ => True, fun _ => False, fun _ h => h.elim,
      fun covers => covers () True.intro⟩
  · exact ⟨fun _ => False, fun _ => True, fun _ h => h.elim,
      fun sound => sound () True.intro⟩

/-- I.37. Lombard distinguishes changes in internal qualities such as knowledge and forgetfulness from the subsequent dispute about local motion of created spirits. SCTA pll1d37c7-d1e3501. -/
theorem a_change_of_knowledge_at_the_same_place_exhibits_temporal_change_without_local_motion {Stage Place : Type}
    (earlier later : Stage)
    (place : Stage → Place)
    (knows : Stage → Prop)
    (changesInTime movesLocally : Stage → Stage → Prop)
    (learned : ¬ knows earlier ∧ knows later)
    (location : place earlier = place later)
    (quality : ∀ x y, ¬ knows x → knows y → changesInTime x y)
    (motion : ∀ x y, movesLocally x y → place x ≠ place y) :
    earlier ≠ later ∧ changesInTime earlier later ∧ ¬ movesLocally earlier later ∧ ¬ (∀ x y, changesInTime x y → movesLocally x y) := by
  have temporal := quality earlier later learned.1 learned.2
  have noMotion : ¬ movesLocally earlier later := fun moved => motion earlier later moved location
  exact ⟨fun same => learned.1 (same.symm ▸ learned.2), temporal, noMotion, fun all => noMotion (all earlier later temporal)⟩

/-- I.37. The temple can be removed without the fall of God. The reading about divine withdrawal concerns the dependent saints, while God continues to be. Compare pll1d37c3-d1e3504. SCTA pll1d37c3-d1e3501. -/
theorem self_dwelling_before_creation_allows_the_temple_to_depend_on_its_inhabitant {Stage : Type}
    (before : Stage)
    (inHimself godExists templeExists stands indwells withdraws : Stage → Prop)
    (priorDwelling : inHimself before)
    (selfPresence : ∀ t, inHimself t → godExists t)
    (unbuilt : ¬ templeExists before)
    (support : ∀ t, stands t → indwells t)
    (inhabitant : ∀ t, indwells t → godExists t)
    (withdrawal : ∀ t, withdraws t → ¬ indwells t) :
    (inHimself before ∧ ¬ templeExists before) ∧ ¬ (∀ t, godExists t → templeExists t) ∧ (∀ t, withdraws t → ¬ stands t) := by
  have dependence := the_temples_dependence_on_its_divine_inhabitant_does_not_reverse before godExists templeExists stands (selfPresence before priorDwelling) unbuilt (fun t h => inhabitant t (support t h))
  exact ⟨⟨priorDwelling, unbuilt⟩, dependence.1, fun t departure standing => withdrawal t departure (support t standing)⟩

/-- I.37. Augustine compares the pilgrim saints under faith to angels by sight, and the future vision of the saints to present angelic vision. SCTA pll1d37c3-d1e3504. -/
theorem the_temple_by_faith_becomes_a_temple_by_sight_while_angels_already_see {Subject Stage Mode : Type}
    (pilgrim angel : Subject)
    (now later : Stage)
    (faith sight : Mode)
    (templeBy : Subject → Stage → Mode → Prop)
    (journey : templeBy pilgrim now faith)
    (awaiting : ¬ templeBy pilgrim now sight)
    (promise : templeBy pilgrim later sight)
    (angelic : templeBy angel now sight) :
    faith ≠ sight ∧ now ≠ later ∧ pilgrim ≠ angel ∧ (∃ mode, templeBy pilgrim later mode ∧ templeBy angel now mode) := by
  exact ⟨fun eq => awaiting (eq ▸ journey), fun eq => awaiting (eq.symm ▸ promise), fun eq => awaiting (eq.symm ▸ angelic), ⟨sight, promise, angelic⟩⟩

/-- I.37. John Chrysostom, Homily on Hebrews 2.1. Knowing that God is everywhere and that incorporeal power causes good does not yield comprehension of the manner. He also distinguishes apprehended things that cannot be expressed. SCTA pll1d37c3-d1e3618. -/
theorem chrysostoms_two_examples_distinguish_correct_affirmation_from_comprehension_of_the_manner {Claim : Type}
    (ubiquity cause understood : Claim)
    (knowsThat says graspsManner apprehends canExpress : Claim → Prop)
    (first : knowsThat ubiquity ∧ says ubiquity ∧ ¬ graspsManner ubiquity)
    (second : knowsThat cause ∧ says cause ∧ ¬ graspsManner cause)
    (inarticulate : apprehends understood ∧ ¬ canExpress understood) :
    (∀ x, (x = ubiquity ∨ x = cause) → knowsThat x ∧ says x ∧ ¬ graspsManner x) ∧ ¬ (∀ x, knowsThat x → graspsManner x) ∧ ¬ (∀ x, apprehends x → canExpress x) := by
  refine ⟨?_, fun sufficient => first.2.2 (sufficient ubiquity first.1), fun speech => inarticulate.2 (speech understood inarticulate.1)⟩
  intro x examples
  rcases examples with rfl | rfl
  · exact first
  · exact second

/-- I.37. Lombard accepts the truth of the conservation account while holding that the words about essential presence contain more than the account a human being can grasp. Compare pll1d37c3-d1e3638. SCTA pll1d37c3-d1e3641. -/
theorem the_conservation_account_is_true_of_every_place_while_the_manner_of_essential_presence_exceeds_it {Place Explanation : Type}
    (site : Place)
    (causal fullAccount : Explanation)
    (placeExists sustains occupies : Place → Prop)
    (graspable : Explanation → Prop)
    (places : ∀ p, placeExists p)
    (conservation : ∀ p, placeExists p → sustains p)
    (noOccupation : ¬ occupies site)
    (explication : graspable causal)
    (limit : ¬ graspable fullAccount) :
    (∀ p, sustains p) ∧ ¬ (∀ p, sustains p → occupies p) ∧ causal ≠ fullAccount := by
  have granted := the_reported_causal_reading_of_ubiquity_distinguishes_sustaining_each_place_from_occupying_it site placeExists sustains occupies places conservation noOccupation
  exact ⟨granted.1, granted.2, fun eq => limit (eq ▸ explication)⟩

/-- I.38. Lombard glosses Origen’s because as a condition without which the prediction cannot be true, and expressly excludes a created source of uncreated knowledge. SCTA pll1d38c1-d1e3585. SCTA pll1d38c1-d1e3610. -/
theorem future_occurrence_can_be_a_condition_of_true_foreknowledge_without_producing_the_act_of_knowing {History Being : Type}
    (actual alternative : History)
    (event knowledge : Being)
    (occurs foreknown : History → Prop)
    (created : Being → Prop)
    (causes : Being → Being → Prop)
    (completeness : ∀ h, occurs h → foreknown h)
    (factivity : ∀ h, foreknown h → occurs h)
    (actualEvent : occurs actual)
    (alternativeEvent : ¬ occurs alternative)
    (temporal : created event)
    (eternal : ¬ created knowledge)
    (dependency : ∀ x y, created x → causes x y → created y) :
    (foreknown actual ∧ ¬ foreknown alternative) ∧ (∀ h, foreknown h ↔ occurs h) ∧ ¬ causes event knowledge := by
  have independence := a_temporal_work_cannot_be_the_origin_of_uncreated_knowledge event knowledge created causes temporal eternal dependency
  exact ⟨⟨completeness actual actualEvent, fun h => alternativeEvent (factivity alternative h)⟩, fun h => ⟨factivity h, completeness h⟩, independence⟩

/-- I.38. Augustine’s creative knowledge concerns what God makes. Lombard proposes the qualification that the known good was willed and disposed. In the case of a judged fault, notice and approval come apart. SCTA pll1d38c1-d1e3610, pll1d38c1-d1e3656. SCTA pll1d38c1-d1e3626. -/
theorem knowing_a_good_as_willed_and_disposed_and_knowing_a_judged_fault_have_different_causal_scope {Object : Type}
    (work fault : Object)
    (known approved disposed made judged : Object → Prop)
    (goodWork : known work ∧ approved work ∧ disposed work)
    (execution : ∀ x, known x → approved x → disposed x → made x)
    (sentence : judged fault)
    (justice : ∀ x, judged x → known x)
    (disapproval : ¬ approved fault)
    (authorship : ∀ x, made x → approved x) :
    (known work ∧ made work) ∧ (known fault ∧ ¬ made fault) ∧ ¬ (∀ x, known x → approved x) := by
  have contrast := judgment_of_an_unapproved_fault_requires_knowledge_of_it fault judged known approved sentence justice disapproval
  have production := execution work goodWork.1 goodWork.2.1 goodWork.2.2
  exact ⟨⟨goodWork.1, production⟩, ⟨contrast.1, fun h => disapproval (authorship fault h)⟩, contrast.2⟩

/-- I.38. A true prediction specifies both the persons and the act they will choose. The printed quotation of Augustine says that a good choice in the alternative would be foreseen as such. SCTA pll1d38c1-d1e3635. SCTA pll1d38c1-d1e3638. -/
theorem a_prediction_identifying_the_agent_tracks_that_persons_choice_in_the_alternative_where_good_is_chosen {History Person Act : Type}
    (actual better : History)
    (agent : Person)
    (fault good : Act)
    (choice forecast : History → Person → Act)
    (truth : ∀ h p, forecast h p = choice h p)
    (prophecy : forecast actual agent = fault)
    (betterWill : choice better agent = good)
    (differentActs : fault ≠ good) :
    (choice actual agent = fault ∧ forecast better agent = good) ∧ forecast better agent ≠ fault ∧ actual ≠ better ∧ ¬ (∀ h, forecast h agent = fault) := by
  have actualChoice := (truth actual agent).symm.trans prophecy
  have betterPrediction := (truth better agent).trans betterWill
  have excludes : forecast better agent ≠ fault := fun h => differentActs (h.symm.trans betterPrediction)
  exact ⟨⟨actualChoice, betterPrediction⟩, excludes, fun h => excludes (h ▸ prophecy), fun universal => excludes (universal better)⟩

/-- I.38. Context of the Origen quotation. Romans VIII speaks of the foreknowledge of persons joined in love. On Rufinus’s text this differs in scope from ordinary awareness of those who stray. SCTA pll1d38c1-d1e3585. -/
theorem the_foreknowledge_of_those_joined_in_love_in_romans_eight_has_a_narrower_extension_than_divine_awareness {Person : Type}
    (oneWhoStrays : Person)
    (known joined predestined : Person → Prop)
    (awareness : ∀ p, known p)
    (pauline : ∀ p, joined p → predestined p)
    (exception : ¬ predestined oneWhoStrays) :
    (known oneWhoStrays ∧ ¬ joined oneWhoStrays) ∧ ¬ (∀ p, known p → predestined p) ∧ ¬ (∀ p, known p → joined p) := by
  have absence : ¬ joined oneWhoStrays := fun h => exception (pauline oneWhoStrays h)
  exact ⟨⟨awareness oneWhoStrays, absence⟩, fun h => exception (h oneWhoStrays (awareness _)), fun h => absence (h oneWhoStrays (awareness _))⟩

/-- I.37. In the full Ambrosian passage, all creatures have a limit belonging to their nature. An invisible creature need not be enclosed by spatial bounds. The Spirit’s exclusion from creaturely nature rests on his unrestricted power, not on a universal identification of natural with spatial limitation. SCTA pll1d37c1-d1e3585. -/
theorem the_invisible_creatures_limit_of_nature_does_not_require_spatial_enclosure_while_the_spirits_power_excludes_a_creaturely_nature {Being : Type}
    (angel spirit : Being)
    (created boundedByNature enclosedByPlace unrestrictedPower : Being → Prop)
    (creature : created angel)
    (finite : ∀ x, created x → boundedByNature x)
    (invisible : ¬ enclosedByPlace angel)
    (unlimited : unrestrictedPower spirit)
    (powerLimit : ∀ x, boundedByNature x → ¬ unrestrictedPower x) :
    (boundedByNature angel ∧ ¬ enclosedByPlace angel) ∧ ¬ (∀ x, boundedByNature x → enclosedByPlace x) ∧ ¬ created spirit := by
  have natural := finite angel creature
  exact ⟨⟨natural,invisible⟩,fun spatial => invisible (spatial angel natural),fun made => powerLimit spirit (finite spirit made) unlimited⟩

/-- I.37. In the supporting argument omitted from Lombard’s extract, the apostles go to distinct places and receive a common spiritual gift. Ambrose distinguishes the reach of the single giver from the local missions of his recipients. SCTA pll1d37c1-d1e3585. -/
theorem the_division_of_apostolic_missions_between_regions_does_not_divide_the_spirit_who_gives_the_same_gift_in_each {Person Region Gift : Type}
    (first second spirit : Person)
    (firstRegion secondRegion : Region)
    (assigned : Person → Region)
    (present : Person → Region → Prop)
    (gift : Gift)
    (bestows : Person → Person → Gift → Prop)
    (one : assigned first = firstRegion)
    (two : assigned second = secondRegion)
    (places : firstRegion ≠ secondRegion)
    (firstAway : ¬ present first secondRegion)
    (everywhere : ∀ r, present spirit r)
    (grace : bestows spirit first gift ∧ bestows spirit second gift) :
    (first ≠ second ∧ first ≠ spirit) ∧ (present spirit (assigned first) ∧ present spirit (assigned second)) ∧ (bestows spirit first gift ∧ bestows spirit second gift) := by
  have recipients : first ≠ second := fun same => places (one.symm.trans ((congrArg assigned same).trans two))
  have giver : first ≠ spirit := fun same => firstAway (same.symm ▸ everywhere secondRegion)
  exact ⟨⟨recipients,giver⟩,⟨everywhere (assigned first),everywhere (assigned second)⟩,grace⟩

/-- I.37. Lombard next quotes the argument about filling heaven and earth, the world and Jesus. In Ambrose’s continuation a restriction of the Lukan text to Christ according to the flesh leaves the distinct Wisdom witness to worldwide plenitude intact. SCTA pll1d37c1-d1e3604. -/
theorem ambroses_witness_from_wisdom_still_supports_the_spirits_lordship_when_luke_is_read_of_christ_according_to_the_flesh {Being Place : Type}
    (spirit : Being)
    (created lordly : Being → Prop)
    (present : Being → Place → Prop)
    (lukeReadOfFlesh : Prop)
    (limit : ∀ c, created c → ∃ p, ¬ present c p)
    (world : ∀ p, present spirit p)
    (divineMark : ∀ x, (∀ p, present x p) → lordly x)
    (restricted : lukeReadOfFlesh) :
    (lukeReadOfFlesh ∧ lordly spirit ∧ ¬ created spirit) ∧ ¬ (lukeReadOfFlesh → ¬ lordly spirit) := by
  have uncreated := the_omnipresent_spirit_cannot_be_a_locally_bounded_creature spirit created present limit world
  have lordship := divineMark spirit world
  exact ⟨⟨restricted,lordship,uncreated⟩,fun objection => objection restricted lordship⟩

/-- I.37. The Master applies Augustine’s distinction between the whole soul’s presence in each part and the differing intensity of its operation. The same soul need not be more or less divided between the two members. SCTA pll1d37c2-d1e3523. -/
theorem unequal_degrees_of_operation_in_two_members_are_compatible_with_the_whole_souls_presence_in_each {Part : Type}
    (first second : Part)
    (whole : Part → Prop)
    (activity : Part → Nat)
    (presence : ∀ p, whole p)
    (unequal : activity first < activity second) :
    (whole first ∧ whole second) ∧ first ≠ second ∧ ¬ (∀ x y, whole x → whole y → activity x = activity y) := by
  have distinct : first ≠ second := fun eq => Nat.lt_irrefl _ (eq ▸ unequal)
  exact ⟨⟨presence first,presence second⟩,distinct,fun uniform => (Nat.ne_of_lt unequal) (uniform first second (presence first) (presence second))⟩

/-- I.37. Letter 166 §4 develops the local touch also found in I.8 c.4. The other living parts retain their life when the whole soul perceives the touch at this one site. SCTA pll1d37c2-d1e3523. -/
theorem awareness_of_a_touch_at_one_site_does_not_require_the_whole_soul_to_vacate_the_other_living_members {Part Event : Type}
    (point elsewhere : Part)
    (impression : Event)
    (wholeSoulPresent living : Part → Prop)
    (occurs : Part → Event → Prop)
    (perceivedByWhole : Event → Prop)
    (presence : ∀ region, wholeSoulPresent region)
    (localEffect : occurs point impression)
    (limited : ¬ occurs elsewhere impression)
    (sensation : ∀ region e, wholeSoulPresent region → occurs region e → perceivedByWhole e)
    (life : ∀ region, wholeSoulPresent region → living region) :
    (perceivedByWhole impression ∧ ¬ (∀ region, occurs region impression)) ∧ (point ≠ elsewhere ∧ living elsewhere ∧ wholeSoulPresent elsewhere) ∧ ¬ (perceivedByWhole impression → ¬ wholeSoulPresent elsewhere) := by
  have touch :=  the_whole_souls_awareness_of_a_local_impression_need_not_extend_the_impression_to_every_bodily_part point elsewhere impression wholeSoulPresent occurs perceivedByWhole presence localEffect limited sensation
  have presentThere := presence elsewhere
  exact ⟨⟨touch.1,touch.2.1⟩,⟨touch.2.2,life elsewhere presentThere,presentThere⟩,fun leaves => leaves touch.1 presentThere⟩

/-- I.37. Augustine’s interpretation of John 17:24 distinguishes being where Christ is, being with him by faith, and being with him by sight. The next clause about beholding his glory specifies the sense of the promise. SCTA pll1d37c2-d1e3541. -/
theorem the_promise_of_being_with_christ_by_sight_exceeds_both_common_presence_and_present_faith {Person : Type}
    (pilgrim blessed : Person)
    (present faith sight participates seesGlory : Person → Prop)
    (everywhere : ∀ p, present p)
    (pilgrimage : faith pilgrim ∧ ¬ sight pilgrim)
    (enjoys : sight blessed)
    (communion : ∀ p, faith p → participates p)
    (promised : ∀ p, seesGlory p ↔ sight p) :
    (present pilgrim ∧ participates pilgrim ∧ ¬ seesGlory pilgrim) ∧ (present blessed ∧ seesGlory blessed) ∧ ¬ (∀ p, present p → seesGlory p) ∧ ¬ (∀ p, participates p → seesGlory p) := by
  have lacks : ¬ seesGlory pilgrim := fun sees => pilgrimage.2 ((promised pilgrim).1 sees)
  have now := communion pilgrim pilgrimage.1
  exact ⟨⟨everywhere pilgrim,now,lacks⟩,⟨everywhere blessed,(promised blessed).2 enjoys⟩,fun rule => lacks (rule pilgrim (everywhere pilgrim)),fun rule => lacks (rule pilgrim now)⟩

/-- I.37. Three ways of being present to a creature. SCTA pll1d37c1-d1e3507. -/
theorem the_unions_proper_to_christ_and_to_the_adopted_exceed_the_common_presence_in_different_ways {Subject : Type}
    (christ saint commonThing : Subject)
    (present adopted united : Subject → Prop)
    (commonality : ∀ x, present x)
    (assumed : united christ ∧ ¬ adopted christ)
    (sanctified : adopted saint ∧ ¬ united saint)
    (ordinary : ¬ adopted commonThing ∧ ¬ united commonThing) :
    (present christ ∧ united christ ∧ ¬ adopted christ) ∧ (present saint ∧ adopted saint ∧ ¬ united saint) ∧ (∃ x, present x ∧ ¬ adopted x ∧ ¬ united x) ∧ ¬ (∀ x, united x ↔ adopted x) := by
  exact ⟨⟨commonality christ,assumed⟩,⟨commonality saint,sanctified⟩,⟨commonThing,commonality commonThing,ordinary⟩,fun all => assumed.2 ((all christ).1 assumed.1)⟩

/-- I.37. What the readers of the Song can know. SCTA pll1d37c1-d1e3528. -/
theorem gracious_indwelling_in_the_commentary_on_the_song_can_precede_complete_knowledge_of_god {Subject : Type}
    (believer other : Subject)
    (present indwells graced attends comprehends : Subject → Prop)
    (everywhere : ∀ x, present x)
    (privilege : ∀ x, indwells x → graced x)
    (without : ¬ graced other)
    (care : attends believer)
    (bestowed : indwells believer)
    (partialSight : ¬ comprehends believer) :
    (∃ x, present x ∧ ¬ indwells x) ∧ (attends believer ∧ indwells believer ∧ ¬ comprehends believer) ∧ ¬ (∀ x, indwells x → comprehends x) := by
  have ordinary := presence_exceeds_gracious_indwelling other present indwells graced everywhere privilege without
  exact ⟨ordinary,⟨care,bestowed,partialSight⟩,fun all => partialSight (all believer bestowed)⟩

/-- I.37. The giver is whole and reception admits degrees. SCTA pll1d37c1-d1e3546. -/
theorem whole_presence_in_two_temple_members_allows_different_degrees_of_gracious_reception {Recipient : Type}
    (first second : Recipient)
    (whollyPresent : Recipient → Prop)
    (capacity received : Recipient → Nat)
    (all : ∀ p, whollyPresent p)
    (unequal : capacity first < capacity second)
    (measure : ∀ p, received p = capacity p) :
    (whollyPresent first ∧ whollyPresent second) ∧ received first < received second ∧ ¬ (∀ x y, whollyPresent x → whollyPresent y → received x = received y) := by
  have difference : received first < received second := by rw [measure,measure]; exact unequal
  exact ⟨⟨all first,all second⟩,difference,fun collapse => (Nat.ne_of_lt difference) (collapse first second (all first) (all second))⟩

/-- I.37. The throne and the footstool. SCTA pll1d37c2-d1e3519. -/
theorem a_throne_of_wisdom_and_a_footstool_of_judgment_can_both_be_present_to_one_who_dwells_in_the_just {Person : Type}
    (elect proud : Person)
    (present obeys judged throne footstool indwelt : Person → Prop)
    (everywhere : ∀ p, present p)
    (willing : obeys elect)
    (verdict : judged proud)
    (seat : ∀ p, obeys p → throne p)
    (underfoot : ∀ p, judged p → footstool p)
    (dwelling : ∀ p, throne p → indwelt p)
    (ungraced : ¬ indwelt proud) :
    (throne elect ∧ indwelt elect) ∧ (footstool proud ∧ present proud ∧ ¬ indwelt proud) ∧ ¬ (∀ p, present p → throne p) := by
  have t := seat elect willing
  exact ⟨⟨t,dwelling elect t⟩,⟨underfoot proud verdict,everywhere proud,ungraced⟩,fun all => ungraced (dwelling proud (all proud (everywhere proud)))⟩

/-- I.37. The soul and the three persons in one temple. SCTA pll1d37c3-d1e3533. -/
theorem the_souls_presence_throughout_a_body_does_not_leave_the_three_persons_competing_for_its_remaining_space {Temple : Type}
    (body : Temple)
    (soulFills spiritDwells fatherDwells sonDwells : Temple → Prop)
    (living : soulFills body)
    (sanctified : spiritDwells body)
    (inseparable : ∀ t, spiritDwells t ↔ (fatherDwells t ∧ sonDwells t)) :
    (soulFills body ∧ spiritDwells body ∧ fatherDwells body ∧ sonDwells body) ∧ ¬ (∀ t, soulFills t → ¬ spiritDwells t) ∧ ¬ (∃ t, fatherDwells t ∧ sonDwells t ∧ ¬ spiritDwells t) := by
  have both := (inseparable body).1 sanctified
  exact ⟨⟨living,sanctified,both⟩,fun excludes => excludes body living sanctified,fun ⟨t,f,s,no⟩ => no ((inseparable t).2 ⟨f,s⟩)⟩

/-- I.37. An infant who has God and an adult who knows him. SCTA pll1d37c3-d1e3583. -/
theorem the_counterexamples_of_the_sanctified_infant_and_the_ungrateful_knower_test_both_directions_of_the_identification {Person : Type}
    (adult infant blessed : Person)
    (present possesses loves knows : Person → Prop)
    (presentAdult : present adult)
    (ungenerous : ¬ loves adult)
    (giftOfLove : ∀ p, possesses p → loves p)
    (giftInfant : possesses infant)
    (immature : ¬ knows infant)
    (knowsAdult : knows adult)
    (perfection : knows blessed ∧ possesses blessed) :
    (knows adult ∧ ¬ possesses adult) ∧ (possesses infant ∧ ¬ knows infant) ∧ (knows blessed ∧ possesses blessed) ∧ ¬ (∀ p, knows p → possesses p) ∧ ¬ (∀ p, possesses p → knows p) := by
  have infantCase := a_sanctified_infant_can_receive_the_gift_before_explicit_knowledge adult infant present possesses loves knows presentAdult ungenerous giftOfLove giftInfant immature
  have missing : ¬ possesses adult := fun h => ungenerous (giftOfLove adult h)
  exact ⟨⟨knowsAdult,missing⟩,⟨giftInfant,immature⟩,perfection,fun converse => missing (converse adult knowsAdult),infantCase.2⟩

/-- I.37. The scope of the sunray comparison. SCTA pll1d37c4-d1e3566. -/
theorem an_exterior_thing_may_contaminate_one_contact_and_leave_another_pure_without_defiling_the_unchangeable_truth {Being Thing : Type}
    (ray god : Being)
    (filth : Thing)
    (touches : Being → Thing → Prop)
    (dirty : Thing → Prop)
    (stained changes : Being → Prop)
    (contact : touches ray filth)
    (dirt : dirty filth)
    (clear : ¬ stained ray)
    (alteration : ∀ b, stained b → changes b)
    (immutable : ¬ changes god)
    (presence : touches god filth) :
    ¬ (∀ b x, touches b x → dirty x → stained b) ∧ (touches god filth ∧ dirty filth ∧ ¬ stained god) := by
  have missing := contact_with_an_unclean_object_need_not_defile_what_reaches_it ray filth touches dirty stained contact dirt clear
  exact ⟨missing,presence,dirt,fun defilement => immutable (alteration god defilement)⟩

/-- I.37. The three alternatives for essential presence. SCTA pll1d37c4-d1e3584. -/
theorem excluding_no_presence_and_merely_partial_presence_yields_ubiquity_without_enclosing_the_one_present {Place Stage : Type}
    (here : Place)
    (before after : Stage)
    (present : Place → Prop)
    (bounded : Prop)
    (nearByActs : Stage → Prop)
    (alternatives : (∀ p, present p) ∨ (∃ p, ¬ present p))
    (somewhere : present here)
    (boundary : ∀ p q, present p → ¬ present q → bounded)
    (unbounded : ¬ bounded)
    (improvement : ¬ nearByActs before ∧ nearByActs after) :
    (∀ p, present p) ∧ (nearByActs after ∧ ¬ nearByActs before) ∧ ¬ (∃ q, ¬ present q) := by
  have all : ∀ p, present p := by
    rcases alternatives with all | ⟨p,absent⟩
    · exact all
    · exact False.elim (unbounded (boundary here p somewhere absent))
  exact ⟨all,⟨improvement.2,improvement.1⟩,fun ⟨q,hq⟩ => hq (all q)⟩

/-- I.37. The governor and the subject moved. SCTA pll1d37c6-d1e3511. -/
theorem moving_the_creature_in_time_or_place_does_not_make_the_administering_creator_change_in_either_respect {Being : Type}
    (god spirit body : Being)
    (governs : Being → Being → Prop)
    (inTime inPlace : Being → Prop)
    (first : governs god spirit ∧ inTime spirit)
    (second : governs god body ∧ inPlace body)
    (immutable : ¬ inTime god ∧ ¬ inPlace god) :
    (∃ x, governs god x ∧ inTime x) ∧ (∃ x, governs god x ∧ inPlace x) ∧ ¬ (∀ c x, governs c x → inTime x → inTime c) ∧ ¬ (∀ c x, governs c x → inPlace x → inPlace c) := by
  exact ⟨⟨spirit,first⟩,⟨body,second⟩,fun transfer => immutable.1 (transfer god spirit first.1 first.2),fun transfer => immutable.2 (transfer god body second.1 second.2)⟩

/-- I.37. What the entry of further spirits does to available space. SCTA pll1d37c7-d1e3510. -/
theorem the_passage_of_an_incorporeal_messenger_between_places_does_not_reduce_the_space_available_for_bodies {Being Place Stage : Type}
    (angel : Being)
    (here elsewhere : Place)
    (before after : Stage)
    (present : Stage → Being → Place → Prop)
    (extended : Being → Prop)
    (occupied : Stage → Nat)
    (capacity : Nat → Nat)
    (wasAway : ¬ present before angel here)
    (arrives : present after angel here)
    (absent : ¬ present after angel elsewhere)
    (incorporeal : ¬ extended angel)
    (sameOccupancy : occupied before = occupied after) :
    (∃ p q, present after angel p ∧ ¬ present after angel q) ∧ (¬ present before angel here ∧ present after angel here ∧ ¬ extended angel) ∧ capacity (occupied before) = capacity (occupied after) ∧ ¬ (∀ b p, ¬ present before b p → present after b p → capacity (occupied before) ≠ capacity (occupied after)) := by
  have finite := a_created_spirit_can_be_locally_limited_without_bodily_dimensions angel here elsewhere (present after) extended arrives absent incorporeal
  have same := congrArg capacity sameOccupancy
  exact ⟨finite.1,⟨wasAway,arrives,finite.2⟩,same,fun all => all angel here wasAway arrives same⟩

/-- I.37. The seraph and the one who empowers it. SCTA pll1d37c8-d1e3522. -/
theorem the_seraphs_mission_to_one_and_the_spirits_work_in_all_distinguish_two_uses_of_being_sent {Agent Person : Type}
    (seraph spirit : Agent)
    (isaiah other : Person)
    (sent : Agent → Prop)
    (reaches : Agent → Person → Prop)
    (empowers : Agent → Agent → Prop)
    (sendings : sent seraph ∧ sent spirit)
    (minister : reaches seraph isaiah ∧ ¬ reaches seraph other)
    (all : ∀ p, reaches spirit p)
    (gift : empowers spirit seraph) :
    (sent seraph ∧ sent spirit ∧ empowers spirit seraph) ∧ seraph ≠ spirit ∧ ¬ (∀ a, sent a → (∀ p, reaches a p)) ∧ (reaches seraph isaiah ∧ reaches spirit isaiah) := by
  have diff : seraph ≠ spirit := fun heq => minister.2 (heq ▸ all other)
  exact ⟨⟨sendings.1,sendings.2,gift⟩,diff,fun equalMissions => minister.2 (equalMissions seraph sendings.1 other),⟨minister.1,all isaiah⟩⟩

/-- I.37. The measure of wisdom in two unequal bodies. SCTA pll1d37c9-d1e3515. -/
theorem the_wisdom_of_two_unequal_bodies_and_the_stationary_stone_test_two_independent_inferences_about_presence {Person : Type}
    (small large : Person)
    (size wisdom : Person → Nat)
    (shared : Nat)
    (larger : size small < size large)
    (equalWisdom : wisdom small = wisdom large)
    (common : shared = wisdom small) :
    (size small < size large ∧ wisdom small = wisdom large) ∧ shared = wisdom large ∧ ¬ (∀ p q, size p < size q → wisdom p < wisdom q) ∧ ¬ (wisdom large < shared) := by
  have both : shared = wisdom large := common.trans equalWisdom
  constructor
  · exact ⟨larger,equalWisdom⟩
  refine ⟨both,?_,?_⟩
  · intro increase
    exact (Nat.ne_of_lt (increase small large larger)) equalWisdom
  · rw [both]
    exact Nat.lt_irrefl _

/-- I.37. The stone, immobility and Augustine’s question. SCTA pll1d37c9-d1e3534. -/
theorem the_unchanging_reach_of_wisdom_excludes_successive_abandonment_without_implying_inertness {Being Place : Type}
    (wisdom stone : Being)
    (start finish : Place)
    (reachesBefore reachesAfter : Being → Place → Prop)
    (localMotion active inert : Being → Prop)
    (rock : reachesAfter stone start ∧ reachesAfter stone finish)
    (everywhere : ∀ p, reachesAfter wisdom p)
    (departure : ∀ b, localMotion b → (∃ p, reachesBefore b p ∧ ¬ reachesAfter b p))
    (working : active wisdom)
    (inactivity : ∀ b, inert b → ¬ active b) :
    (reachesAfter stone start ∧ reachesAfter stone finish) ∧ (reachesAfter wisdom start ∧ reachesAfter wisdom finish ∧ ¬ localMotion wisdom) ∧ ¬ inert wisdom ∧ ¬ (∀ b, ¬ localMotion b → inert b) := by
  have still : ¬ localMotion wisdom := by
    intro moved
    obtain ⟨p,_,missing⟩ := departure wisdom moved
    exact missing (everywhere p)
  have awake : ¬ inert wisdom := fun dull => inactivity wisdom dull working
  exact ⟨rock,⟨everywhere start,everywhere finish,still⟩,awake,fun rule => awake (rule wisdom still)⟩

/-- I.37. Why a temple is called a place only by extension. SCTA pll1d37c9-d1e3562. -/
theorem being_a_temple_of_god_neither_makes_the_temple_his_spatial_container_nor_makes_god_a_place {Being : Type}
    (god temple : Being)
    (contains presentTo : Being → Being → Prop)
    (isTemple isPlace bodily dimensional : Being → Prop)
    (shrine : isTemple temple)
    (indwelling : ∀ t, isTemple t → presentTo god t)
    (enclosure : ∀ t x, contains t x → bodily x)
    (space : ∀ x, isPlace x → dimensional x)
    (incorporeal : ¬ bodily god)
    (unextended : ¬ dimensional god) :
    (presentTo god temple ∧ ¬ contains temple god) ∧ ¬ isPlace god ∧ ¬ (∀ t, isTemple t → contains t god) := by
  have outside : ¬ contains temple god := fun h => incorporeal (enclosure temple god h)
  exact ⟨⟨indwelling temple shrine,outside⟩,fun place => unextended (space god place),fun all => outside (all temple shrine)⟩

/-- I.37. An ending of presence through the ending of its created object. SCTA pll1d37c9-d1e3589. -/
theorem the_beginning_and_end_of_presence_to_a_created_terminus_can_both_follow_from_changes_on_the_created_side {Place Stage : Type}
    (newPlace lostPlace : Place)
    (before after : Stage)
    (existsAt present : Stage → Place → Prop)
    (departs : Prop)
    (begins : ¬ existsAt before newPlace ∧ existsAt after newPlace)
    (ends : existsAt before lostPlace ∧ ¬ existsAt after lostPlace)
    (account : ∀ t p, present t p ↔ existsAt t p)
    (motion : departs → (∃ p, existsAt after p ∧ present before p ∧ ¬ present after p)) :
    (¬ present before newPlace ∧ present after newPlace) ∧ (present before lostPlace ∧ ¬ present after lostPlace) ∧ ¬ departs := by
  have first : ¬ present before newPlace := fun h => begins.1 ((account before newPlace).1 h)
  have last : ¬ present after lostPlace := fun h => ends.2 ((account after lostPlace).1 h)
  refine ⟨⟨first,(account after newPlace).2 begins.2⟩,⟨(account before lostPlace).2 ends.1,last⟩,?_⟩
  intro h
  obtain ⟨p,survives,_,absent⟩ := motion h
  exact absent ((account after p).2 survives)

/-- I.37. Gabriel at his post and on his mission. SCTA pll1d37c8-d1e3504. -/
theorem gabriels_external_ministry_may_change_location_while_his_contemplation_of_god_continues {Stage Place : Type}
    (before after : Stage)
    (old newPlace : Place)
    (serves : Stage → Place → Prop)
    (godPresent : Place → Prop)
    (contemplates : Stage → Prop)
    (origin : serves before old ∧ ¬ serves before newPlace)
    (destination : serves after newPlace)
    (everywhere : ∀ p, godPresent p)
    (assistance : ∀ t p, serves t p → godPresent p → contemplates t) :
    (contemplates before ∧ contemplates after) ∧ (¬ serves before newPlace ∧ serves after newPlace) ∧ ¬ (∀ p, ¬ serves before p → serves after p → ¬ contemplates after) := by
  have first := assistance before old origin.1 (everywhere old)
  have second := assistance after newPlace destination (everywhere newPlace)
  exact ⟨⟨first,second⟩,⟨origin.2,destination⟩,fun loss => loss newPlace origin.2 destination second⟩

/-- I.38. The ranges of knowledge, foresight and authorship on returning to the question. SCTA pll1d38c1-d1e3501. -/
theorem returning_from_ubiquity_to_foreknowledge_keeps_the_eternal_object_and_the_unmade_fault_in_different_ranges {Object : Type}
    (god wrong : Object)
    (known future foreknown authored : Object → Prop)
    (self : known god)
    (eternal : ¬ future god)
    (range : ∀ x, foreknown x → future x)
    (completeness : ∀ x, future x → foreknown x)
    (later : future wrong)
    (evil : ¬ authored wrong) :
    (known god ∧ ¬ foreknown god) ∧ (foreknown wrong ∧ ¬ authored wrong) ∧ ¬ (∀ x, known x → foreknown x) ∧ ¬ (∀ x, foreknown x → authored x) := by
  have p := an_eternal_object_of_self_knowledge_lies_outside_foreknowledge_even_when_every_future_is_known god known future foreknown self eternal range completeness
  have w := completeness wrong later
  exact ⟨p.1,⟨w,evil⟩,p.2.1,fun all => evil (all wrong w)⟩

/-- I.38. Why the two conditionals do not specify the direction of production. SCTA pll1d38c1-d1e3510. -/
theorem two_inseparable_conditions_for_a_future_event_and_its_true_prediction_do_not_by_themselves_establish_either_efficient_cause {Order Event Reality : Type}
    (actual : Order)
    (wrong : Event)
    (act : Reality)
    (outcome forecast : Order → Event → Prop)
    (produces : Reality → Event → Prop)
    (causesKnowledge : Event → Reality → Prop)
    (created : Reality → Prop)
    (authored : Event → Prop)
    (factive : ∀ w e, forecast w e → outcome w e)
    (complete : ∀ w e, outcome w e → forecast w e)
    (happens : outcome actual wrong)
    (agency : ∀ e, produces act e → authored e)
    (fault : ¬ authored wrong)
    (derivation : ∀ x, causesKnowledge wrong x → created x)
    (uncreated : ¬ created act) :
    (∀ w e, forecast w e ↔ outcome w e) ∧ (outcome actual wrong ∧ forecast actual wrong) ∧ ¬ produces act wrong ∧ ¬ causesKnowledge wrong act := by
  exact ⟨fun w e => ⟨factive w e,complete w e⟩,⟨happens,complete actual wrong happens⟩,fun cause => fault (agency wrong cause),fun cause => uncreated (derivation act cause)⟩

/-- I.38. The changing work and the unchanging art. SCTA pll1d38c1-d1e3547. -/
theorem the_succession_of_times_in_the_work_of_the_divine_art_does_not_add_a_new_item_of_knowledge_to_its_author {Stage State : Type}
    (earlier later : Stage)
    (outcome : Stage → State)
    (knowledge : Stage → Stage → State)
    (change : outcome earlier ≠ outcome later)
    (art : ∀ t s, knowledge t s = outcome s) :
    (knowledge earlier earlier ≠ knowledge earlier later) ∧ (knowledge earlier later = knowledge later later) ∧ (∀ s, knowledge earlier s = knowledge later s) ∧ ¬ (∀ s t, outcome s ≠ outcome t → knowledge s t ≠ knowledge t t) := by
  have same : ∀ s, knowledge earlier s = knowledge later s := fun s => (art earlier s).trans (art later s).symm
  have different : knowledge earlier earlier ≠ knowledge earlier later := fun eq => change ((art earlier earlier).symm.trans (eq.trans (art earlier later)))
  exact ⟨different,same later,same,fun transfer => transfer earlier later change (same later)⟩

/-- I.38. Judas and the two meanings of foreknowledge in Origen. SCTA pll1d38c1-d1e3585. -/
theorem origens_judas_illustration_distinguishes_the_subjects_willed_treason_from_its_prior_announcement {Order Person Act : Type}
    (actual better : Order)
    (judas : Person)
    (betray imitate : Act)
    (chooses reports : Order → Person → Act)
    (known joined predestined : Person → Prop)
    (accuracy : ∀ w p, reports w p = chooses w p)
    (prophecy : reports actual judas = betray)
    (possibility : chooses better judas = imitate)
    (difference : betray ≠ imitate)
    (awareness : ∀ p, known p)
    (election : ∀ p, joined p → predestined p)
    (exception : ¬ predestined judas) :
    (chooses actual judas = betray ∧ reports better judas = imitate) ∧ ¬ (∀ w, reports w judas = betray) ∧ (known judas ∧ ¬ joined judas) ∧ ¬ (∀ p, known p → predestined p) := by
  have prior := a_prediction_identifying_the_agent_tracks_that_persons_choice_in_the_alternative_where_good_is_chosen actual better judas betray imitate chooses reports accuracy prophecy possibility difference
  have scope := the_foreknowledge_of_those_joined_in_love_in_romans_eight_has_a_narrower_extension_than_divine_awareness judas known joined predestined awareness election exception
  exact ⟨prior.1,prior.2.2.2,scope.1,scope.2.1⟩

/-- I.38. The Master’s reason for narrowing Augustine’s apparently general claim. SCTA pll1d38c1-d1e3626. -/
theorem lombards_reconciliation_restricts_augustines_causal_language_to_works_approved_and_disposed_by_their_author {Work : Type}
    (good wrong : Work)
    (known approved disposed made judged : Work → Prop)
    (plan : known good ∧ approved good ∧ disposed good)
    (execution : ∀ x, known x → approved x → disposed x → made x)
    (verdict : judged wrong)
    (justice : ∀ x, judged x → known x)
    (fault : ¬ approved wrong)
    (authorship : ∀ x, made x → approved x) :
    (∃ x, known x ∧ made x) ∧ (∃ x, known x ∧ ¬ made x) ∧ ¬ (∀ x, known x → made x) ∧ ¬ (∀ x, known x → approved x) := by
  have scope := knowing_a_good_as_willed_and_disposed_and_knowing_a_judged_fault_have_different_causal_scope good wrong known approved disposed made judged plan execution verdict justice fault authorship
  exact ⟨⟨good,scope.1⟩,⟨wrong,scope.2.1⟩,fun all => scope.2.1.2 (all wrong scope.2.1.1),scope.2.2⟩

/-- I.38. The scriptural inability and the agent’s unwillingness. SCTA pll1d38c1-d1e3638. -/
theorem the_inability_to_believe_ascribed_to_an_unwilling_subject_does_not_make_the_prior_prophecy_a_coercive_agent {Order Person Act : Type}
    (actual willing : Order)
    (agent : Person)
    (refuse believe : Act)
    (choice forecast : Order → Person → Act)
    (refusalInability : Order → Prop)
    (accuracy : ∀ w p, forecast w p = choice w p)
    (actualReport : forecast actual agent = refuse)
    (otherChoice : choice willing agent = believe)
    (different : refuse ≠ believe)
    (reading : ∀ w, refusalInability w ↔ choice w agent = refuse) :
    (refusalInability actual ∧ ¬ refusalInability willing) ∧ (forecast willing agent = believe ∧ forecast willing agent ≠ refuse) ∧ ¬ (∀ w, refusalInability w) := by
  have p := a_prediction_identifying_the_agent_tracks_that_persons_choice_in_the_alternative_where_good_is_chosen actual willing agent refuse believe choice forecast accuracy actualReport otherChoice different
  have no : ¬ refusalInability willing := fun h => different (((reading willing).1 h).symm.trans otherChoice)
  exact ⟨⟨(reading actual).2 p.1.1,no⟩,⟨p.1.2,p.2.1⟩,fun all => no (all willing)⟩

/-- I.38. Variation across orders and change through time. SCTA pll1d38c2-d1e3507. -/
theorem different_outcomes_across_two_possible_orders_do_not_require_a_change_of_the_actually_held_prediction_over_time {Order Stage Outcome : Type}
    (actual other : Order)
    (before after : Stage)
    (deed : Order → Outcome)
    (prediction : Order → Stage → Outcome)
    (alternative : deed actual ≠ deed other)
    (truth : ∀ w t, prediction w t = deed w) :
    (prediction actual before ≠ prediction other before) ∧ (prediction actual before = prediction actual after) ∧ ¬ (∃ w s t, prediction w s ≠ prediction w t) ∧ ¬ (∃ w t, prediction w t ≠ deed w) := by
  have fixed : ∀ w s t, prediction w s = prediction w t := fun w s t => (truth w s).trans (truth w t).symm
  have diff : prediction actual before ≠ prediction other before := fun eq => alternative ((truth actual before).symm.trans (eq.trans (truth other before)))
  exact ⟨diff,fixed actual before after,fun ⟨w,s,t,h⟩ => h (fixed w s t),fun ⟨w,t,h⟩ => h (truth w t)⟩

/-- I.38. The two conclusions suppressed in the shorter witness. SCTA pll1d38c2-d1e3511. -/
theorem the_omission_of_the_actual_reading_and_the_absence_of_an_unforeseen_event_can_be_true_together {Order Event : Type}
    (actual : Order)
    (reading : Event)
    (happens foreknown : Order → Event → Prop)
    (withheld : Order → Prop)
    (sound : ∀ w e, foreknown w e → happens w e)
    (full : ∀ w e, happens w e → foreknown w e)
    (reads : happens actual reading)
    (canWithhold : ∃ w, withheld w)
    (prevents : ∀ w, withheld w → ¬ happens w reading) :
    (foreknown actual reading ∧ happens actual reading) ∧ (∃ w, ¬ happens w reading ∧ ¬ foreknown w reading) ∧ ¬ (∃ w e, happens w e ∧ ¬ foreknown w e) ∧ ¬ (∃ w e, foreknown w e ∧ ¬ happens w e) := by
  have p := the_joint_reading_of_all_events_being_foreknown_is_compatible_with_an_alternative_without_this_event actual reading happens foreknown withheld sound full reads canWithhold prevents
  exact ⟨⟨p.2.1,reads⟩,p.2.2.1,p.1,fun ⟨w,e,h,no⟩ => no (sound w e h)⟩

end Lombard
