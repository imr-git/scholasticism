import Scholasticism.Lombard.GrantedPowerAndResistanceArguments
namespace Lombard

/-- III.1.1, applying I.15.9. The underived Father can be manifested without being sent. SCTA pl-l3d1c1-d1e132, pl-l3d1c1-d1e136. -/
theorem visible_manifestation_of_the_father_does_not_make_him_the_one_sent {Person : Type}
    (father son : Person)
    (known fromAnother sent : Person → Prop)
    (manifest : known father)
    (underived : ¬ fromAnother father)
    (origin : ∀ p, sent p → fromAnother p)
    (mission : sent son) :
    (∃ p, known p ∧ ¬ sent p) ∧ son ≠ father := by
  have counter := being_made_known_is_insufficient_to_call_the_father_sent father known fromAnother sent manifest underived origin
  exact ⟨counter, fun eq => underived (eq ▸ origin son mission)⟩

/-- III.1.1–2. Personal identity in the actual two births and the distinction from possibility. SCTA pl-l3d1c1-d1e117, pl-l3d1c1-d1e154, pl-l3d1c1-d1e157, pl-l3d1c1-d1e166, pl-l3d1c2-d1e117. -/
theorem one_filial_subject_by_both_births_is_compatible_with_another_possible_incarnation {Person : Type}
    (eternalSon child father : Person)
    (incarnate possible : Person → Prop)
    (birth : child = eternalSon)
    (event : incarnate child)
    (unique : ∀ p, incarnate p → p = eternalSon)
    (persons : father ≠ eternalSon)
    (capacity : possible father) :
    incarnate eternalSon ∧ (∃ p, possible p ∧ ¬ incarnate p) := by
  exact ⟨birth ▸ event, ⟨father, capacity, fun h => persons (unique father h)⟩⟩

/-- III.1.3. Common agency in a personally specified union. SCTA pl-l3d1c3-d1e117, pl-l3d1c3-d1e120, pl-l3d1c3-d1e123, pl-l3d1c3-d1e136, pl-l3d1c3-d1e151. -/
theorem all_three_can_effect_an_assumption_with_one_personal_recipient {Person : Type}
    (father son spirit : Person)
    (effectsUnion : Person → Person → Prop)
    (agents : ∀ p, effectsUnion p son)
    (oneRecipient : ∀ p q, effectsUnion p q → q = son)
    (persons : father ≠ son) :
    (effectsUnion father son ∧ effectsUnion spirit son) ∧ ¬ (∀ p q, effectsUnion p q → effectsUnion p p) := by
  exact ⟨⟨agents father, agents spirit⟩, fun all => persons (oneRecipient father father (all father son (agents father)))⟩

/-- III.2.1–2. The healing principle rules out a reading of the flesh as a mere image. SCTA pl-l3d2c1-d1e117, pl-l3d2c1-d1e132, pl-l3d2c1-d1e148, pl-l3d2c1-d1e151, pl-l3d2c2-d1e126. -/
theorem a_merely_simulated_body_cannot_supply_the_assumed_constituents_of_human_healing {Constituent : Type}
    (body mind : Constituent)
    (humanPart healed assumed : Constituent → Prop)
    (simulation : Prop)
    (flesh : humanPart body)
    (soul : humanPart mind)
    (whole : ∀ c, humanPart c → healed c)
    (remedy : ∀ c, healed c → assumed c)
    (mereImage : simulation → ¬ assumed body) :
    (assumed body ∧ assumed mind) ∧ ¬ simulation := by
  have both := whole_human_healing_requires_flesh_and_soul body mind humanPart healed assumed flesh soul whole remedy
  exact ⟨both, fun apparent => mereImage apparent both.1⟩

/-- III.2.2–3. The ordering of the explanatory role is compatible with a common temporal beginning. SCTA pl-l3d2c3-d1e117, pl-l3d2c3-d1e120, pl-l3d2c3-d1e132, pl-l3d2c3-d1e142. -/
theorem mediation_by_the_soul_does_not_put_its_assumption_at_an_earlier_time {Time : Type}
    (conception soulUnion fleshUnion : Time)
    (earlier : Time → Time → Prop)
    (soul : soulUnion = conception)
    (body : fleshUnion = conception)
    (irreflexive : ∀ t, ¬ earlier t t) :
    soulUnion = fleshUnion ∧ ¬ earlier soulUnion fleshUnion := by
  have simultaneous := soul.trans body.symm
  exact ⟨simultaneous, fun h => irreflexive fleshUnion (simultaneous ▸ h)⟩

/-- III.1. Lombard tests the proposal that each divine person acts to unite flesh to himself. SCTA pl-l3d1c3-d1e136. -/
theorem each_person_assuming_for_himself_would_divide_the_work_by_its_recipient {Person Work : Type}
    (father son : Person)
    (work : Person → Work)
    (recipient : Work → Person)
    (proper : father ≠ son)
    (oneOperation : work father = work son) :
    ¬ (recipient (work father) = father ∧ recipient (work son) = son) := by
  rintro ⟨toFather, toSon⟩
  exact proper (toFather.symm.trans ((congrArg recipient oneOperation).trans toSon))

/-- III.2. John of Damascus distinguishes the common account predicated across persons from the parts constituting an individual. SCTA pl-l3d2c1-d1e132, pl-l3d2c1-d1e136. -/
theorem one_account_of_human_nature_does_not_identify_the_constituents_of_each_human_being {Person Constituent Species : Type}
    (first second : Person)
    (soul body : Constituent)
    (kind : Person → Species)
    (has : Person → Constituent → Prop)
    (twoPeople : first ≠ second)
    (common : kind first = kind second)
    (composition : ∀ p, has p soul ∧ has p body)
    (distinct : soul ≠ body) :
    (∃ x y, x ≠ y ∧ kind x = kind y) ∧ (∃ x y, x ≠ y ∧ has first x ∧ has first y) := by
  exact ⟨⟨first, second, twoPeople, common⟩, ⟨soul, body, distinct, (composition first).1, (composition first).2⟩⟩

/-- III.2. The example of a ray passing through filth defeats the universal minor premise of the apparent-body objection. SCTA pl-l3d2c2-d1e126. -/
theorem contact_with_an_unclean_object_does_not_alone_entail_defilement {Reality : Type}
    (ray impurity : Reality)
    (touches : Reality → Reality → Prop)
    (unclean : Reality → Prop)
    (contact : touches ray impurity)
    (filth : unclean impurity)
    (remainsClean : ¬ unclean ray) :
    ¬ (∀ x y, touches x y → unclean y → unclean x) := by
  exact fun transfer => remainsClean (transfer ray impurity contact filth)

/-- III.2. Damascene distinguishes a species predicated of several human subjects from the unique Christ. SCTA pl-l3d2c1-d1e136. -/
theorem damascenes_unique_incarnate_subject_excludes_reading_christ_as_a_common_species_of_incarnate_persons {Person : Type}
    (christ : Person)
    (incarnate : Person → Prop)
    (unionHere : incarnate christ)
    (unique : ∀ p, incarnate p → p = christ) :
    (∃ p, incarnate p) ∧ ¬ (∃ p q, incarnate p ∧ incarnate q ∧ p ≠ q) := by
  exact ⟨⟨christ, unionHere⟩, fun ⟨p, q, one, two, different⟩ => different ((unique p one).trans (unique q two).symm)⟩

/-- III.1. Luke 15.8-10 supplies the woman, the lamp and the recovery. Lombard reads them as the Fathers wisdom manifest in assumed humanity recovering the image bearer lost through sin. Psalm 103.24 supplies the common principle of creation and repair. SCTA pl-l3d1c1-d1e120. -/
theorem the_wisdom_through_whom_the_lost_image_bearer_was_made_is_the_one_who_recovers_it {Agent Creature : Type}
    (wisdom : Agent)
    (human : Creature)
    (createsThrough recovers : Agent → Creature → Prop)
    (carriesLamp : Agent → Prop)
    (lost marked : Creature → Prop)
    (creation : createsThrough wisdom human)
    (image : marked human)
    (loss : lost human)
    (lamp : ∀ p, carriesLamp p → p = wisdom)
    (finding : ∃ p, carriesLamp p ∧ recovers p human) :
    (createsThrough wisdom human ∧ recovers wisdom human) ∧ (lost human ∧ marked human) ∧ (∃ p, carriesLamp p ∧ createsThrough p human ∧ recovers p human) := by
  obtain ⟨seeker, bearing, recovered⟩ := finding
  have same := lamp seeker bearing
  have restored : recovers wisdom human := same ▸ recovered
  exact ⟨⟨creation, restored⟩, ⟨loss, image⟩, ⟨wisdom, same ▸ bearing, creation, restored⟩⟩

/-- III.1. Gregory relates the lost stamped coin to likeness impaired by sin, and its finding to the restoration of likeness through the light in human flesh. SCTA pl-l3d1c1-d1e120. -/
theorem the_royal_imprint_can_identify_the_lost_coin_before_the_likeness_signified_by_its_recovery_is_restored {Stage : Type}
    (fallen restored : Stage)
    (bearsImprint estranged likenessRenewed : Stage → Prop)
    (royal : bearsImprint fallen)
    (separation : estranged fallen)
    (recovery : likenessRenewed restored)
    (healing : ∀ s, likenessRenewed s → ¬ estranged s) :
    (bearsImprint fallen ∧ ¬ likenessRenewed fallen) ∧ ¬ estranged restored ∧ fallen ≠ restored := by
  have absent : ¬ likenessRenewed fallen := fun renewed => healing fallen renewed separation
  have recovered := healing restored recovery
  exact ⟨⟨royal, absent⟩, recovered, fun same => recovered (same ▸ separation)⟩

/-- III.2. John 1:27 and the Baptist’s sanctification do not give him an exhaustive knowledge of the manner of union. Gregory distinguishes prophetic recognition from being able to investigate the mystery signified by the fastening. SCTA pl-l3d2c2-d1e123. -/
theorem the_baptist_can_recognize_the_incarnation_without_being_able_to_unfold_for_others_the_manner_of_the_union {Person Subject : Type}
    (baptist : Person)
    (fact manner : Subject)
    (holy : Person → Prop)
    (recognizes canInvestigate canUnfold : Person → Subject → Prop)
    (fromWomb : holy baptist)
    (prophecy : recognizes baptist fact)
    (confessed : ¬ canInvestigate baptist manner)
    (explanation : ∀ p t, canUnfold p t → canInvestigate p t) :
    (holy baptist ∧ recognizes baptist fact ∧ ¬ canUnfold baptist manner) ∧ ¬ (∀ p, holy p → recognizes p fact → canUnfold p manner) := by
  have limited := fun h => confessed (explanation baptist manner h)
  exact ⟨⟨fromWomb, prophecy, limited⟩, fun rule => limited (rule baptist fromWomb prophecy)⟩

/-- III.2. John of Damascus supplies the intellect as the medium of a fitting union. Lombard also assigns flesh and soul a common temporal beginning. The congruity condition would fail for flesh with no rational medium, although it gives the soul no temporal priority. SCTA pl-l3d2c2-d1e117, pl-l3d2c3-d1e117. -/
theorem requiring_rational_mediation_for_a_fitting_union_with_flesh_does_not_put_the_souls_assumption_before_the_bodys {Body Soul Time : Type}
    (body : Body)
    (first soulUnion fleshUnion : Time)
    (fits : Body → Prop)
    (mediates : Soul → Body → Prop)
    (rational : Soul → Prop)
    (earlier : Time → Time → Prop)
    (actual : fits body)
    (fitness : ∀ b, fits b → ∃ s, rational s ∧ mediates s b)
    (mind : soulUnion = first)
    (flesh : fleshUnion = first)
    (irreflexive : ∀ t, ¬ earlier t t) :
    (∃ s, rational s ∧ mediates s body) ∧ (∀ b, (∀ s, rational s → ¬ mediates s b) → ¬ fits b) ∧ (soulUnion = fleshUnion ∧ ¬ earlier soulUnion fleshUnion) := by
  have when := mediation_by_the_soul_does_not_put_its_assumption_at_an_earlier_time first soulUnion fleshUnion earlier mind flesh irreflexive
  refine ⟨fitness body actual, ?_, when⟩
  intro b none candidate
  obtain ⟨s, intellect, medium⟩ := fitness b candidate
  exact none s intellect medium

/-- III.2. Lombard glosses spirit as the upper part of the soul and soul here as that very same soul in respect of its lower part. Their difference in reaching God by intellectual knowledge does not require two substantial souls. SCTA pl-l3d2c2-d1e126. -/
theorem the_spirit_and_the_lower_soul_can_differ_in_their_operations_while_belonging_to_one_and_the_same_soul {Power Soul : Type}
    (higher lower : Power)
    (bearer : Power → Soul)
    (reachesByIntellect : Power → Prop)
    (oneSoul : bearer higher = bearer lower)
    (intellect : reachesByIntellect higher)
    (sense : ¬ reachesByIntellect lower) :
    (higher ≠ lower ∧ bearer higher = bearer lower) ∧ ¬ (∀ x y, bearer x = bearer y → (reachesByIntellect x ↔ reachesByIntellect y)) ∧ ¬ (∀ x y, x ≠ y → bearer x ≠ bearer y) := by
  have apart : higher ≠ lower := fun same => sense (same ▸ intellect)
  exact ⟨⟨apart, oneSoul⟩, fun rule => sense ((rule higher lower oneSoul).1 intellect), fun rule => rule higher lower apart oneSoul⟩

/-- III.2. Lombard brings common agency and the singular subject of mediation together in a passage ascribed to Augustine. The form assumed by the Son alone is made by the Trinity. SCTA pl-l3d2c3-d1e132. -/
theorem the_three_persons_can_prepare_the_form_of_the_servant_while_the_son_alone_is_the_mediator_in_both_natures {Person : Type}
    (father son spirit : Person)
    (effectsUnion : Person → Person → Prop)
    (isMediator divine human : Person → Prop)
    (operation : ∀ p, effectsUnion p son)
    (recipient : ∀ p q, effectsUnion p q → q = son)
    (apart : father ≠ son)
    (mediation : isMediator son)
    (both : ∀ p, isMediator p → divine p ∧ human p)
    (needsAssumption : ∀ p, isMediator p → effectsUnion p p) :
    (effectsUnion father son ∧ effectsUnion spirit son) ∧ (isMediator son ∧ divine son ∧ human son) ∧ (∀ p, isMediator p → p = son) ∧ ¬ isMediator father := by
  have acts := all_three_can_effect_an_assumption_with_one_personal_recipient father son spirit effectsUnion operation recipient apart
  exact ⟨acts.1, ⟨mediation, both son mediation⟩, fun p m => recipient p p (needsAssumption p m), fun m => apart (recipient father father (needsAssumption father m))⟩

/-- III.2. Gregory’s immediate union in the womb excludes a purely human first stage followed by divinity earned by merit. The longer original explains the contrast behind the repeated immediacy in the Sentences. SCTA pl-l3d2c3-d1e142. -/
theorem gregorys_immediate_unity_excludes_the_history_of_a_merely_human_child_later_promoted_to_divinity_by_merit {Time : Type}
    (conception : Time)
    (before : Time → Time → Prop)
    (human divineByPerson : Time → Prop)
    (initialHuman : human conception)
    (immediate : divineByPerson conception)
    (first : ∀ t, human t → ¬ before t conception) :
    (human conception ∧ divineByPerson conception) ∧ ¬ (∃ start promotion, human start ∧ ¬ divineByPerson start ∧ (start = conception ∨ before start conception) ∧ before start promotion) := by
  refine ⟨⟨initialHuman, immediate⟩, ?_⟩
  rintro ⟨t, promotion, man, alone, coincides | earlier, _⟩
  · exact alone (coincides.symm ▸ immediate)
  · exact first t man earlier

/-- III.2. Lombard deduces soul and body from the constitution of the complete assumed humanity in the profession transmitted as Jerome. The quoted opening is Pelagius, Libellus fidei §9. The immediately preceding healing argument has a different premise. SCTA pl-l3d2c1-d1e120. -/
theorem the_profession_of_one_son_in_two_complete_natures_requires_both_the_soul_and_the_body_under_the_name_of_assumed_humanity {Person Nature Part : Type}
    (son : Person)
    (deity humanity : Nature)
    (soul body : Part)
    (borneBy : Nature → Person)
    (complete assumed : Nature → Prop)
    (constitutes : Nature → Part → Prop)
    (assumedPart : Part → Prop)
    (one : borneBy deity = son ∧ borneBy humanity = son)
    (natures : deity ≠ humanity)
    (whole : complete humanity ∧ assumed humanity)
    (parts : constitutes humanity soul ∧ constitutes humanity body)
    (inclusion : ∀ n p, complete n → assumed n → constitutes n p → assumedPart p) :
    (borneBy deity = borneBy humanity ∧ deity ≠ humanity) ∧ (assumedPart soul ∧ assumedPart body) ∧ ¬ (∀ x y, borneBy x = borneBy y → x = y) := by
  have same := one.1.trans one.2.symm
  have enter := inclusion humanity
  exact ⟨⟨same,natures⟩,⟨enter soul whole.1 whole.2 parts.1,enter body whole.1 whole.2 parts.2⟩,fun identify => natures (identify deity humanity same)⟩

/-- III.2. The profession used at I.25 c.3 and III.2 c.1 supplies opposite tests for a proposed inference from the number of natures to the number of persons. This comparison uses both actual confessions and is an expository cross-reference. SCTA pl-l3d2c1-d1e120. -/
theorem the_two_uses_of_the_profession_exclude_inferring_either_personal_identity_from_shared_nature_or_natural_identity_from_one_person {Person Nature Name Part : Type}
    (father son spirit : Person)
    (divine human : Nature)
    (soul body : Part)
    (nature : Person → Nature)
    (paternal : Name)
    (mark : Person → Name)
    (common : Name → Prop)
    (essential : Nature → Name → Prop)
    (said : Person → Name → Prop)
    (borneBy : Nature → Person)
    (complete assumed : Nature → Prop)
    (constitutes : Nature → Part → Prop)
    (assumedPart : Part → Prop)
    (unity : nature father = nature son ∧ nature son = nature spirit)
    (marks : mark father ≠ mark son)
    (usage : ∀ p n, common n → (said p n ↔ essential (nature p) n))
    (proper : ∀ p, said p paternal ↔ mark p = mark father)
    (one : borneBy divine = son ∧ borneBy human = son)
    (natures : divine ≠ human)
    (whole : complete human ∧ assumed human)
    (parts : constitutes human soul ∧ constitutes human body)
    (inclusion : ∀ n p, complete n → assumed n → constitutes n p → assumedPart p) :
    (¬ (∀ x y, nature x = nature y → x = y)) ∧ (¬ (∀ x y, borneBy x = borneBy y → x = y)) ∧ (assumedPart soul ∧ assumedPart body) := by
  have trinity := the_exception_for_personal_names_in_the_profession_of_faith_prevents_transferring_paternity_with_common_divine_predicates father son spirit nature paternal mark common essential said unity marks usage proper
  have incarnation := the_profession_of_one_son_in_two_complete_natures_requires_both_the_soul_and_the_body_under_the_name_of_assumed_humanity son divine human soul body borneBy complete assumed constitutes assumedPart one natures whole parts inclusion
  exact ⟨fun identify => trinity.1.1 (identify father son trinity.1.2),incarnation.2.2,incarnation.2.1⟩

end Lombard
