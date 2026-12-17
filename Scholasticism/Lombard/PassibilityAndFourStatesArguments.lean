import Scholasticism.Lombard.FullnessAndScopeOfWisdomArguments
namespace Lombard

/-- III.15.1. Inculpable ignorance is a counterexample to unrestricted acceptance of every nonculpable defect. SCTA pl-l3d15c1-d1e136, pl-l3d15c1-d1e142, pl-l3d15c1-d1e145, pl-l3d15c1-d1e160, pl-l3d15c1-d1e175. -/
theorem innocent_ignorance_limits_the_unqualified_universal_about_assumed_infirmities {Defect : Type}
    (ignorance : Defect)
    (human culpable assumed fitting : Defect → Prop)
    (limitation : human ignorance)
    (innocence : ¬ culpable ignorance)
    (excluded : ¬ assumed ignorance)
    (restricted : ∀ d, human d → fitting d → assumed d) :
    ¬ (∀ d, human d → ¬ culpable d → assumed d) ∧ ¬ fitting ignorance := by
  exact ⟨fun all => excluded (all ignorance limitation innocence), fun includeIt => excluded (restricted ignorance limitation includeIt)⟩

/-- III.15.2–4. Genuine sorrow for another does not require distraction of reason or personal fear of death. SCTA pl-l3d15c2-d1e117, pl-l3d15c2-d1e120, pl-l3d15c2-d1e123, pl-l3d15c2-d1e142, pl-l3d15c2-d1e163, pl-l3d15c3-d1e145, pl-l3d15c4-d1e117, pl-l3d15c4-d1e120. -/
theorem a_felt_sorrow_can_have_an_object_without_deflecting_contemplation {Event : Type}
    (petersFall ownDeath : Event)
    (sorrow : Event → Prop)
    (rightContemplation overwhelming : Prop)
    (forApostle : sorrow petersFall)
    (noSelfFear : ¬ sorrow ownDeath)
    (steady : rightContemplation)
    (displacement : overwhelming → ¬ rightContemplation) :
    (sorrow petersFall ∧ ¬ overwhelming) ∧ petersFall ≠ ownDeath := by
  exact ⟨⟨forApostle, fun h => displacement h steady⟩, fun eq => noSelfFear (eq ▸ forApostle)⟩

/-- III.16.1. Mere aptitude before sin does not entail the penal necessity introduced after sin. SCTA pl-l3d16c1-d1e117, pl-l3d16c1-d1e120, pl-l3d16c1-d1e136. -/
theorem ability_to_die_in_innocence_is_insufficient_for_a_necessity_grounded_in_fault {Condition : Type}
    (eden fallen : Condition)
    (apt penalNecessity guilty : Condition → Prop)
    (natural : apt eden)
    (innocence : ¬ guilty eden)
    (penalOrigin : ∀ x, penalNecessity x → guilty x)
    (fall : penalNecessity fallen) :
    (apt eden ∧ ¬ penalNecessity eden) ∧ eden ≠ fallen := by
  have noDebt : ¬ penalNecessity eden := fun h => innocence (penalOrigin eden h)
  exact ⟨⟨natural, noDebt⟩, fun eq => noDebt (eq ▸ fall)⟩

/-- III.16.2. The coexistence of traits drawn from pilgrimage and glory prevents an inference to their incompatibility. SCTA pl-l3d16c2-d1e117, pl-l3d16c2-d1e120. -/
theorem traits_of_the_way_and_of_glory_can_belong_to_one_person_together {Person : Type}
    (christ : Person)
    (suffers contemplates canSin : Person → Prop)
    (way : suffers christ)
    (glory : contemplates christ)
    (stability : ¬ canSin christ) :
    (∃ p, suffers p ∧ contemplates p ∧ ¬ canSin p) ∧ ¬ (∀ p, suffers p → ¬ contemplates p) := by
  exact ⟨⟨christ, way, glory, stability⟩, fun exclude => exclude christ way glory⟩

/-- III.15. The agent of sensation is the soul on either account, and the use of the body varies by the object felt. SCTA pl-l3d15c1-d1e120, pl-l3d15c1-d1e123. -/
theorem one_soul_can_feel_through_the_body_and_without_a_bodily_instrument {Sensation : Type}
    (hunger fear : Sensation)
    (feltBySoul throughBody : Sensation → Prop)
    (bodily : feltBySoul hunger ∧ throughBody hunger)
    (affect : feltBySoul fear ∧ ¬ throughBody fear) :
    hunger ≠ fear ∧ ¬ (∀ s, feltBySoul s → throughBody s) := by
  exact ⟨fun h => affect.2 (h ▸ bodily.2), fun rule => affect.2 (rule fear affect.1)⟩

/-- III.15. Lombard restricts the apparently negative testimony of Hilary and Jerome by separating natural debt and dominance from undergone passion. SCTA pl-l3d15c1-d1e270, pl-l3d15c1-d1e276, pl-l3d15c1-d1e295, pl-l3d15c2-d1e117, pl-l3d15c3-d1e117, pl-l3d15c3-d1e139, pl-l3d15c3-d1e145. -/
theorem excluding_a_desert_of_suffering_does_not_exclude_the_pain_voluntarily_undergone {Person : Type}
    (christ : Person)
    (suffers owesPain ruledByPassion : Person → Prop)
    (passion : suffers christ)
    (voluntary : ¬ owesPain christ)
    (undominated : ¬ ruledByPassion christ) :
    ¬ (∀ p, suffers p → owesPain p) ∧ ¬ (∀ p, suffers p → ruledByPassion p) := by
  exact ⟨fun rule => voluntary (rule christ passion), fun rule => undominated (rule christ passion)⟩

/-- III.15. Hilary distinguishes the endpoint of the sorrow from its object in the words sorrowful unto death. SCTA pl-l3d15c4-d1e117, pl-l3d15c4-d1e120. -/
theorem the_terminus_of_sorrow_need_not_be_the_object_for_which_one_grieves {Event : Type}
    (death disciplesFall : Event)
    (endsSorrow causesSorrow : Event → Prop)
    (limitOfSorrow : endsSorrow death)
    (compassion : causesSorrow disciplesFall)
    (denial : ¬ causesSorrow death) :
    disciplesFall ≠ death ∧ ¬ (∀ e, endsSorrow e → causesSorrow e) := by
  exact ⟨fun h => denial (h ▸ compassion), fun rule => denial (rule death limitOfSorrow)⟩

/-- III.15. Jerome and Ambrose restrict the mode and object of Christ’s true suffering. SCTA pl-l3d15c1-d1e249, pl-l3d15c1-d1e258. -/
theorem a_person_can_truly_suffer_in_humanity_while_the_divine_nature_remains_impassible {Person Nature : Type}
    (son : Person)
    (human divine : Nature)
    (suffersIn : Person → Nature → Prop)
    (impassible : Nature → Prop)
    (assumed : suffersIn son human)
    (deity : impassible divine)
    (integrity : ∀ p n, impassible n → ¬ suffersIn p n) :
    (∃ n, suffersIn son n) ∧ ¬ suffersIn son divine ∧ human ≠ divine := by
  have exempt := integrity son divine deity
  exact ⟨⟨human, assumed⟩, exempt, fun same => exempt (same ▸ assumed)⟩

/-- III.15. Hilary cites the confident approach to the armed party. Lombard distinguishes the interpretation of the exclusion. SCTA pl-l3d15c3-d1e132. -/
theorem hilarys_argument_from_courage_targets_fear_that_would_prevent_the_voluntary_passion {Disposition : Type}
    (fear : Disposition)
    (wouldPreventApproach present : Disposition → Prop)
    (approached : Prop)
    (action : approached)
    (prevents : ∀ x, present x → wouldPreventApproach x → ¬ approached)
    (opposed : wouldPreventApproach fear) :
    ¬ present fear ∧ ¬ (∀ x, wouldPreventApproach x → present x) := by
  have absent : ¬ present fear := fun h => prevents fear h opposed action
  exact ⟨absent, fun all => absent (all fear opposed)⟩

/-- III.15. Ambrose compares Peter’s profession with the Son’s troubled soul. SCTA pl-l3d15c1-d1e218. -/
theorem the_comparison_with_peter_excludes_ranking_dignity_by_the_presence_of_human_fear {Person : Type}
    (peter christ : Person)
    (greater : Person → Person → Prop)
    (expressesFear : Person → Prop)
    (superior : greater christ peter)
    (troubled : expressesFear christ)
    (profession : ¬ expressesFear peter) :
    ∃ x y, greater x y ∧ expressesFear x ∧ ¬ expressesFear y := by
  exact ⟨christ, peter, superior, troubled, profession⟩

/-- III.15. The same kind of condition is real in Christ and in other humans, while its reason differs. SCTA pl-l3d15c1-d1e179. -/
theorem the_true_infirmity_of_the_assumed_humanity_is_compatible_with_freedom_from_the_inherited_cause_in_this_case {Person : Type}
    (christ another : Person)
    (weakened inherited freelyAssumed : Person → Prop)
    (ours : weakened another ∧ inherited another)
    (reality : weakened christ)
    (unfallen : ¬ inherited christ)
    (mercy : freelyAssumed christ) :
    (weakened another ∧ inherited another) ∧ (weakened christ ∧ freelyAssumed christ) ∧ ¬ (∀ p, weakened p → inherited p) := by
  exact ⟨ours, ⟨reality, mercy⟩, fun all => unfallen (all christ reality)⟩

/-- III.15. Hilary compares different recipients and appeals to unusual predicates of the body; Lombard treats this testimony as difficult. SCTA pl-l3d15c3-d1e117, pl-l3d15c3-d1e120. -/
theorem hilarys_analogy_challenges_a_uniform_inference_from_outward_contact_to_its_usual_inward_effect {Recipient : Type}
    (ordinary exceptional : Recipient)
    (undergoes usualEffect : Recipient → Prop)
    (first : undergoes ordinary ∧ usualEffect ordinary)
    (second : undergoes exceptional ∧ ¬ usualEffect exceptional) :
    ordinary ≠ exceptional ∧ ¬ (∀ r, undergoes r → usualEffect r) := by
  exact ⟨fun same => second.2 (same ▸ first.2), fun transfer => second.2 (transfer exceptional second.1)⟩

/-- III.15. The De synodis testimony distinguishes the ongoing identity of the divine Word and the human condition in which he suffers. SCTA pl-l3d15c4-d1e147. -/
theorem hilarys_distinction_between_what_is_undergone_and_divine_passibility_is_consistent_with_real_human_suffering {Person Nature : Type}
    (son : Person)
    (human divine : Nature)
    (suffersIn : Person → Nature → Prop)
    (impassible unchanged : Nature → Prop)
    (humanPassion : suffersIn son human)
    (deity : impassible divine)
    (integrity : ∀ p n, impassible n → ¬ suffersIn p n)
    (stability : unchanged divine) :
    (∃ n, suffersIn son n) ∧ (unchanged divine ∧ ¬ suffersIn son divine) ∧ human ≠ divine := by
  have distinction := a_person_can_truly_suffer_in_humanity_while_the_divine_nature_remains_impassible son human divine suffersIn impassible humanPassion deity integrity
  exact ⟨distinction.1, ⟨stability, distinction.2.1⟩, distinction.2.2⟩

/-- III.15. Hunger, thirst, sorrow, and fear are offered as signs of genuine constituents of the assumed humanity. The same soul senses with and without a bodily instrument. SCTA pl-l3d15c1-d1e117, pl-l3d15c1-d1e120, pl-l3d15c1-d1e123. -/
theorem the_two_kinds_of_actual_suffering_are_evidence_for_a_real_body_and_a_real_soul {Sensation : Type}
    (hunger fear : Sensation)
    (feltBySoul throughBody : Sensation → Prop)
    (trueBody trueSoul : Prop)
    (bodily : feltBySoul hunger ∧ throughBody hunger)
    (affect : feltBySoul fear ∧ ¬ throughBody fear)
    (instrument : ∀ s, feltBySoul s → throughBody s → trueBody)
    (subjectOfSensation : ∀ s, feltBySoul s → trueSoul) :
    (trueBody ∧ trueSoul) ∧ hunger ≠ fear ∧ ¬ (∀ s, feltBySoul s → throughBody s) := by
  have distinct := one_soul_can_feel_through_the_body_and_without_a_bodily_instrument hunger fear feltBySoul throughBody bodily affect
  exact ⟨⟨instrument hunger bodily.1 bodily.2, subjectOfSensation fear affect.1⟩, distinct⟩

/-- III.15. Augustine grants the counterfactual without blaming the creator. Lombard distinguishes initial nonpossession from culpable deprivation of a capacity previously received. SCTA pl-l3d15c1-d1e163, pl-l3d15c1-d1e175. -/
theorem the_same_incapacity_can_precede_a_gift_without_penalty_and_follow_its_culpable_loss_as_penalty {Stage : Type}
    (original endowed fallen : Stage)
    (canAdvance priorFault forfeited penalty : Stage → Prop)
    (initial : ¬ canAdvance original ∧ ¬ priorFault original)
    (received : canAdvance endowed)
    (loss : ¬ canAdvance fallen ∧ forfeited fallen)
    (justice : ∀ t, penalty t → priorFault t)
    (penalLoss : ∀ t, forfeited t → ¬ canAdvance t → penalty t) :
    (¬ canAdvance original ∧ ¬ penalty original) ∧ (¬ canAdvance fallen ∧ penalty fallen) ∧ original ≠ endowed ∧ ¬ (∀ t, ¬ canAdvance t → penalty t) := by
  have natural : ¬ penalty original := fun h => initial.2 (justice original h)
  have deprived := penalLoss fallen loss.2 loss.1
  exact ⟨⟨initial.1, natural⟩, ⟨loss.1, deprived⟩, fun eq => initial.1 (eq ▸ received), fun rule => natural (rule original initial.1)⟩

/-- III.15. Isaiah, the Gospel, and the person of Christ speaking in the Psalm are read as witnesses to real sorrow. Augustine distinguishes the evils suffered from the vices of an agent. SCTA pl-l3d15c1-d1e188, pl-l3d15c1-d1e191, pl-l3d15c1-d1e197, pl-l3d15c1-d1e206. -/
theorem the_psalms_evils_include_human_sorrows_without_entailing_moral_vices {Affect : Type}
    (sorrow : Affect)
    (borne sufferedEvil vice : Affect → Prop)
    (apparentOnly : Prop)
    (testimony : borne sorrow)
    (humanSorrow : sufferedEvil sorrow)
    (withoutFault : ¬ vice sorrow)
    (claim : apparentOnly → (∀ s, sufferedEvil s → ¬ borne s)) :
    (∃ s, borne s ∧ sufferedEvil s ∧ ¬ vice s) ∧ ¬ apparentOnly ∧ ¬ (∀ s, sufferedEvil s → vice s) := by
  exact ⟨⟨sorrow, testimony, humanSorrow, withoutFault⟩, fun h => claim h sorrow humanSorrow testimony, fun moralizes => withoutFault (moralizes sorrow humanSorrow)⟩

/-- III.15. Ambrose identifies the nature in which the subject suffers and rises. The resurrection belongs to what fell, while deity remains impassible. SCTA pl-l3d15c1-d1e218, pl-l3d15c1-d1e237, pl-l3d15c1-d1e258. -/
theorem the_human_nature_in_which_christ_dies_and_rises_is_distinguished_from_the_impassible_divinity {Person Nature : Type}
    (christ : Person)
    (human divine : Nature)
    (suffersIn diedIn risenIn : Person → Nature → Prop)
    (impassible : Nature → Prop)
    (passion : suffersIn christ human)
    (divinity : impassible divine)
    (integrity : ∀ p n, impassible n → ¬ suffersIn p n)
    (death : ∀ p n, diedIn p n → suffersIn p n)
    (restoration : ∀ p n, risenIn p n → diedIn p n)
    (resurrection : risenIn christ human ∨ risenIn christ divine) :
    (suffersIn christ human ∧ ¬ suffersIn christ divine) ∧ (risenIn christ human ∧ diedIn christ human) ∧ ¬ risenIn christ divine := by
  have incarnate := a_person_can_truly_suffer_in_humanity_while_the_divine_nature_remains_impassible christ human divine suffersIn impassible passion divinity integrity
  have notDivine : ¬ risenIn christ divine := fun h => incarnate.2.1 (death christ divine (restoration christ divine h))
  have humanRising := resurrection.resolve_right notDivine
  exact ⟨⟨passion, incarnate.2.1⟩, ⟨humanRising, restoration christ human humanRising⟩, notDivine⟩

/-- III.15. Ambrose’s shift of person in my wounds, not yours distinguishes the sufferer from the one on whose account he sorrows. The denial of his personal desert leaves real voluntary compassion. SCTA pl-l3d15c1-d1e249, pl-l3d15c1-d1e270. -/
theorem ambroses_attribution_of_grief_to_compassion_identifies_a_real_sorrow_on_anothers_account {Person : Type}
    (christ wounded : Person)
    (suffers owesPain ruledByPassion : Person → Prop)
    (grievesFor : Person → Person → Prop)
    (pain : suffers christ)
    (innocent : ¬ owesPain christ)
    (free : ¬ ruledByPassion christ)
    (compassion : grievesFor christ wounded)
    (noSelf : ¬ grievesFor christ christ) :
    (suffers christ ∧ grievesFor christ wounded ∧ wounded ≠ christ) ∧ ¬ (∀ p, suffers p → owesPain p) ∧ ¬ (∀ p q, grievesFor p q → p = q) := by
  have distinctions := excluding_a_desert_of_suffering_does_not_exclude_the_pain_voluntarily_undergone christ suffers owesPain ruledByPassion pain innocent free
  have other : wounded ≠ christ := fun h => noSelf (h ▸ compassion)
  exact ⟨⟨pain, compassion, other⟩, distinctions.1, fun h => other (h christ wounded compassion).symm⟩

/-- III.15. Augustine rejects a rule of reading that could erase the Gospel’s accounts of Christ’s eating and sleeping by the same reasoning used to deny his sorrow. The earlier language about Paul and the commander has a different purpose. SCTA pl-l3d15c1-d1e276, pl-l3d15c2-d1e142, pl-l3d15c2-d1e154, pl-l3d15c2-d1e163. -/
theorem a_uniform_denial_of_the_gospels_human_acts_would_remove_eating_and_sleeping_along_with_sorrow {Act : Type}
    (grief sleeping eating : Act)
    (reported genuine apparentlyHuman : Act → Prop)
    (purelyApparent : Prop)
    (testimony : reported grief ∧ reported sleeping ∧ reported eating)
    (parallel : apparentlyHuman grief ∧ apparentlyHuman sleeping ∧ apparentlyHuman eating)
    (ordinary : genuine sleeping ∧ genuine eating)
    (denial : purelyApparent → (∀ a, reported a → apparentlyHuman a → ¬ genuine a))
    (sharedWarrant : ¬ genuine grief → purelyApparent) :
    genuine grief ∧ genuine sleeping ∧ genuine eating ∧ ¬ purelyApparent := by
  have impossible : ¬ purelyApparent := fun h => denial h sleeping testimony.2.1 parallel.2.1 ordinary.1
  exact ⟨Classical.byContradiction (fun no => impossible (sharedWarrant no)), ordinary.1, ordinary.2, impossible⟩

/-- III.15. Augustine illustrates the asymmetry between bodily and psychical pain by grief at an imminent bodily passion. The Master quotes the asymmetry itself. SCTA pl-l3d15c1-d1e206. -/
theorem sorrow_before_a_bodily_wound_explains_the_one_way_dependence_of_bodily_pain_on_the_soul {Stage : Type}
    (anticipation wound : Stage)
    (bodilyPain soulGrieves : Stage → Prop)
    (first : soulGrieves anticipation ∧ ¬ bodilyPain anticipation)
    (later : bodilyPain wound)
    (requiresSoul : ∀ t, bodilyPain t → soulGrieves t) :
    (soulGrieves wound ∧ soulGrieves anticipation ∧ anticipation ≠ wound) ∧ (∀ t, ¬ soulGrieves t → ¬ bodilyPain t) ∧ ¬ (∀ t, soulGrieves t → bodilyPain t) := by
  exact ⟨⟨requiresSoul wound later,first.1,fun same => first.2 (same ▸ later)⟩,fun t quiet pain => quiet (requiresSoul t pain),fun converse => first.2 (converse anticipation first.1)⟩

/-- III.15. The Master quotes the bodily-pain reading of the Psalm. In his Psalter he also gives sorrow for the perishing people. Augustine adduces Paul as evidence of real sorrow in a faithful member of Christ. SCTA pl-l3d15c1-d1e206. -/
theorem augustines_pauline_example_distinguishes_sorrow_over_anothers_sin_from_loss_of_grace_in_the_one_who_grieves {Person Affect : Type}
    (paul : Person)
    (sorrow : Affect)
    (borne sufferedEvil vice : Affect → Prop)
    (apparentOnly : Prop)
    (member grievesForOthers lostGrace : Person → Prop)
    (testimony : borne sorrow)
    (humanSorrow : sufferedEvil sorrow)
    (withoutFault : ¬ vice sorrow)
    (claim : apparentOnly → (∀ s, sufferedEvil s → ¬ borne s))
    (apostle : member paul ∧ grievesForOthers paul)
    (inGrace : ∀ p, member p → ¬ lostGrace p) :
    (∃ s, borne s ∧ sufferedEvil s ∧ ¬ vice s) ∧ ¬ apparentOnly ∧ (∃ p, grievesForOthers p ∧ ¬ lostGrace p) ∧ ¬ (∀ p, grievesForOthers p → lostGrace p) := by
  have head := the_psalms_evils_include_human_sorrows_without_entailing_moral_vices sorrow borne sufferedEvil vice apparentOnly testimony humanSorrow withoutFault claim
  have memberGrace := inGrace paul apostle.1
  exact ⟨head.1,head.2.1,⟨paul,apostle.2,memberGrace⟩,fun exclude => memberGrace (exclude paul apostle.2)⟩

/-- III.15. Lombard’s gloss on Psalm 21 explicitly grants real fear of death voluntarily taken up while reading the words as chiefly for weak members. His application of the Psalm in the Sentences distinguishes necessity, dominion, and genuine experience. SCTA pl-l3d15c1-d1e276, pl-l3d15c2-d1e142. -/
theorem the_voice_of_the_members_and_genuine_voluntary_fear_can_coexist_in_the_same_prayer {Person Utterance : Type}
    (christ : Person)
    (prayer : Utterance)
    (suffers owesPain ruledByPassion : Person → Prop)
    (speaksForMembers expressesFear : Utterance → Prop)
    (sorrow : suffers christ)
    (freedom : ¬ owesPain christ)
    (undominated : ¬ ruledByPassion christ)
    (members : speaksForMembers prayer)
    (manifest : expressesFear prayer) :
    (speaksForMembers prayer ∧ expressesFear prayer) ∧ ¬ owesPain christ ∧ ¬ (∀ p, suffers p → owesPain p) ∧ ¬ (∀ u, speaksForMembers u → ¬ expressesFear u) := by
  have debt := excluding_a_desert_of_suffering_does_not_exclude_the_pain_voluntarily_undergone christ suffers owesPain ruledByPassion sorrow freedom undominated
  exact ⟨⟨members,manifest⟩,freedom,debt.1,fun mute => mute prayer members manifest⟩

/-- III.15. The cited admonition of Jerome originally concerns Matthew 26:1–2. The announced crucifixion and freely going to meet it are inconsistent with the fear under which one would flee. SCTA pl-l3d15c1-d1e295. -/
theorem the_announced_crucifixion_and_the_voluntary_journey_exclude_the_fear_that_would_have_prevented_the_approach {Journey : Type}
    (approach : Journey)
    (foresees keepsCourse paralyzingFear : Journey → Prop)
    (prediction : foresees approach)
    (consent : keepsCourse approach)
    (flight : ∀ j, foresees j → paralyzingFear j → ¬ keepsCourse j) :
    (foresees approach ∧ keepsCourse approach ∧ ¬ paralyzingFear approach) ∧ ¬ (∀ j, foresees j → paralyzingFear j) := by
  have brave : ¬ paralyzingFear approach := fun dread => flight approach prediction dread consent
  exact ⟨⟨prediction,consent,brave⟩,fun presume => brave (presume approach prediction)⟩

/-- III.15. Jerome provides several objects of grief, and Hilary distinguishes its object from the terminus designated by unto death. The proposed causes belong to the respective patristic readings. SCTA pl-l3d15c2-d1e123, pl-l3d15c4-d1e120. -/
theorem the_sorrow_over_the_disciples_in_jeromes_garden_reading_has_an_object_distinct_from_its_bodily_terminus {Event : Type}
    (death disciplesFall judas city : Event)
    (endsSorrow causesSorrow : Event → Prop)
    (endPoint : endsSorrow death)
    (disciples : causesSorrow disciplesFall)
    (exclusion : ¬ causesSorrow death)
    (otherObjects : causesSorrow judas ∧ causesSorrow city) :
    (disciplesFall ≠ death ∧ judas ≠ death ∧ city ≠ death) ∧ ¬ (∀ e, endsSorrow e → causesSorrow e) := by
  have limit := the_terminus_of_sorrow_need_not_be_the_object_for_which_one_grieves death disciplesFall endsSorrow causesSorrow endPoint disciples exclusion
  exact ⟨⟨limit.1,fun same => exclusion (same ▸ otherObjects.1),fun same => exclusion (same ▸ otherObjects.2)⟩,limit.2⟩

/-- III.15. Hilary X.23 compares Christ’s extraordinary bodily operations with those of other bodies. The examples refute a universal transfer of operations between bodies of one human nature. Aquinas’s commentary expressly refers walking upon the water to the power of the united divinity. SCTA pl-l3d15c3-d1e117, pl-l3d15c3-d1e120. -/
theorem walking_upon_the_water_and_passing_closed_doors_distinguish_operations_without_dividing_the_nature_of_the_flesh {Body Nature Work : Type}
    (christ ordinary : Body)
    (nature : Body → Nature)
    (water doors : Work)
    (accomplishes : Body → Work → Prop)
    (byUnitedPower : Body → Work → Prop)
    (shared : nature christ = nature ordinary)
    (extraordinary : byUnitedPower christ water ∧ byUnitedPower christ doors)
    (effective : ∀ b w, byUnitedPower b w → accomplishes b w)
    (commonLimit : ¬ accomplishes ordinary water)
    (doorLimit : ¬ accomplishes ordinary doors) :
    (nature christ = nature ordinary ∧ accomplishes christ water ∧ accomplishes christ doors) ∧ christ ≠ ordinary ∧ ¬ (∀ b c, nature b = nature c → ∀ w, accomplishes b w → accomplishes c w) ∧ ¬ (∀ b, nature b = nature christ → accomplishes b doors) := by
  have walks := effective christ water extraordinary.1
  have passes := effective christ doors extraordinary.2
  exact ⟨⟨shared,walks,passes⟩,(fun same => commonLimit (same ▸ walks)),fun transfer => commonLimit (transfer christ ordinary shared water walks),fun all => doorLimit (all ordinary shared.symm)⟩

/-- III.15. Hilary X.28 appeals to the restoration of a servant’s ear. The agent can remove the pain of another while on the Master’s interpretation freely undergoing his own subsequent pain. The change in the patient cannot establish universal insensibility in the healer. SCTA pl-l3d15c3-d1e132. -/
theorem restoring_anothers_wounded_ear_and_freely_enduring_ones_own_pain_concern_different_subjects_and_occasions {Person Occasion : Type}
    (christ servant : Person)
    (arrest passion : Occasion)
    (restores : Person → Person → Occasion → Prop)
    (painBefore painAfter : Person → Occasion → Prop)
    (goesForward : Person → Occasion → Prop)
    (recovery : restores christ servant arrest)
    (injury : painBefore servant arrest)
    (power : ∀ h p t, restores h p t → ¬ painAfter p t)
    (freely : goesForward christ passion)
    (feels : painAfter christ passion)
    (twoPersons : christ ≠ servant)
    (twoEvents : arrest ≠ passion) :
    (painBefore servant arrest ∧ ¬ painAfter servant arrest) ∧ (goesForward christ passion ∧ painAfter christ passion) ∧ (christ ≠ servant ∧ arrest ≠ passion) ∧ ¬ (∀ h p t, restores h p t → ∀ s, ¬ painAfter h s) := by
  have healed := power christ servant arrest recovery
  exact ⟨⟨injury,healed⟩,⟨freely,feels⟩,⟨twoPersons,twoEvents⟩,fun transfer => transfer christ servant arrest recovery passion feels⟩

/-- III.15. Aquinas’s exposition of this very paragraph separates three exclusions in the Master’s solution. Sensible bodily pain can occur without domination of reason, a debt of fault or a penal necessity grounded upon such a debt. His later Summa expressly admits a proximate natural cause. SCTA pl-l3d15c3-d1e139, pl-l3d15c3-d1e145. -/
theorem the_masters_three_exclusions_allow_sensible_pain_without_its_dominion_its_desert_or_its_penal_necessity {Person : Type}
    (christ : Person)
    (wounded sensitive suffers owesPain dominated penalNecessity calm : Person → Prop)
    (actual : wounded christ ∧ sensitive christ)
    (perception : ∀ p, wounded p → sensitive p → suffers p)
    (noDebt : ¬ owesPain christ)
    (equilibrium : calm christ)
    (steadfast : ∀ p, calm p → ¬ dominated p)
    (penal : ∀ p, penalNecessity p → owesPain p) :
    (suffers christ ∧ ¬ dominated christ ∧ ¬ owesPain christ ∧ ¬ penalNecessity christ) ∧ ¬ (∀ p, suffers p → owesPain p) ∧ ¬ (∀ p, suffers p → dominated p) ∧ ¬ (∀ p, suffers p → penalNecessity p) := by
  have felt := perception christ actual.1 actual.2
  have free := steadfast christ equilibrium
  have earlier := excluding_a_desert_of_suffering_does_not_exclude_the_pain_voluntarily_undergone christ suffers owesPain dominated felt noDebt free
  have notOwed : ¬ penalNecessity christ := fun h => noDebt (penal christ h)
  exact ⟨⟨felt,free,noDebt,notOwed⟩,earlier.1,earlier.2,fun all => notOwed (all christ felt)⟩

/-- III.15. Hilary X.23’s fuller text calls the flesh the bread from heaven; X.35 identifies the conception through the Spirit and birth from the Virgin. The Master abbreviates the bread phrase. Neither the Johannine comparison nor heavenly formative agency asserts that the flesh’s material came from heaven. SCTA pl-l3d15c3-d1e120, pl-l3d15c3-d1e139. -/
theorem hilarys_heavenly_designation_of_the_flesh_does_not_require_either_celestial_matter_or_substantial_origin_from_the_spirit {Matter : Type}
    (maternal celestial sourceMatter : Matter)
    (outOfSpirit bySpiritPower conversion spiritFather heavenlyTitle : Prop)
    (alternatives : outOfSpirit ∨ bySpiritPower)
    (change : outOfSpirit → conversion)
    (immutable : ¬ conversion)
    (paternity : spiritFather → outOfSpirit)
    (title : bySpiritPower → heavenlyTitle)
    (birth : sourceMatter = maternal)
    (origins : maternal ≠ celestial) :
    (bySpiritPower ∧ heavenlyTitle ∧ ¬ spiritFather ∧ ¬ outOfSpirit) ∧ (sourceMatter = maternal ∧ sourceMatter ≠ celestial) ∧ ¬ (heavenlyTitle → sourceMatter = celestial) := by
  have cause := substantial_origin_is_excluded_where_it_would_convert_the_spirit_into_flesh outOfSpirit bySpiritPower conversion spiritFather alternatives change immutable paternity
  have name := title cause.1
  have terrestrial : sourceMatter ≠ celestial := fun up => origins (birth.symm.trans up)
  exact ⟨⟨cause.1,name,cause.2,fun material => immutable (change material)⟩,⟨birth,terrestrial⟩,fun transfer => terrestrial (transfer name)⟩

end Lombard
