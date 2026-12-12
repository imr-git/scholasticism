import Scholasticism.Lombard.FaithInTheMediatorAndHopeArguments
import Scholasticism.Aquinas.PassibilityBodilyPainAndSorrow

namespace Aquinas.FearWonderZealAndTheUnattainedBodilyGood

/-- III.15.7, arg. 1. The lionlike confidence of the just in Proverbs is a claim about terror. The objection extends the term to every fear. -/
theorem proverbs_excludes_sensory_fear_in_the_just_only_if_every_such_fear_counts_as_terror
    {P : Type}
    (christ : P)
    (just afraid terrified : P → Prop)
    (justice : just christ)
    (proverbs : ∀ p, just p → ¬ terrified p)
    (reading : ∀ p, afraid p → terrified p) :
    ¬ afraid christ := fun h => proverbs christ justice (reading christ h)

/-- III.15.7, ad 1. Mark’s beginning to fear is read of a first affective movement. Proverbs denies the terror by which the good of reason is abandoned. -/
theorem the_beginning_of_fear_can_occur_without_the_terror_that_turns_a_person_away_from_rational_good
    {P : Type}
    (christ : P)
    (beginsFear abandonsGood terrified : P → Prop)
    (mark : beginsFear christ)
    (perseveres : ¬ abandonsGood christ)
    (terror : ∀ p, terrified p → abandonsGood p) :
    (beginsFear christ ∧ ¬ terrified christ) ∧ ¬ (∀ p, beginsFear p → terrified p) := by
  have h := fun t => perseveres (terror christ t)
  exact ⟨⟨mark,h⟩,fun all => h (all christ mark)⟩

/-- III.15.7, arg. 2. Hilary points to the exhortation to martyrdom. Moving from what disciples received to a condition of their teacher requires a premise about the sort of fear excluded. -/
theorem delivering_the_martyrs_from_fear_rules_out_the_teachers_fear_if_his_exhortation_requires_his_own_complete_absence_of_fear
    {P : Type}
    (christ apostle : P)
    (removesFear : P → P → Prop)
    (scaredOfDeath : P → Prop)
    (hilary : removesFear christ apostle)
    (prerequisite : ∀ p q, removesFear p q → ¬ scaredOfDeath p) :
    ¬ scaredOfDeath christ := prerequisite christ apostle hilary

/-- III.15.7, ad 2. The reply reads Hilary as excluding a necessity of fearing while allowing fear assumed to manifest the truth of the human nature. -/
theorem freely_assumed_fear_can_manifest_true_humanity_without_a_compulsion_to_fear
    {M : Type}
    (movement : M)
    (freelyAssumed fear compelled manifests : M → Prop)
    (voluntary : freelyAssumed movement ∧ fear movement)
    (free : ∀ m, freelyAssumed m → ¬ compelled m)
    (sign : ∀ m, freelyAssumed m → fear m → manifests m) :
    (fear movement ∧ manifests movement) ∧ ¬ compelled movement := ⟨⟨voluntary.2,sign movement voluntary.1 voluntary.2⟩,free movement voluntary.1⟩

/-- III.15.7, arg. 3. The objection calls punishment and fault avoidable and assumes that what Christ can avoid in some respect cannot be feared in another. -/
theorem a_divine_power_to_avoid_an_evil_excludes_natural_fear_only_if_avoidability_is_unqualified_across_powers
    {E : Type}
    (feared avoidable : E → Prop)
    (power : ∀ e, avoidable e)
    (rule : ∀ e, feared e → ¬ avoidable e) :
    ∀ e, ¬ feared e := fun e h => rule e h (power e)

/-- III.15.7, ad 3. The reply distinguishes divine ability from the weakness of the flesh with respect to the same coming evil. -/
theorem what_divine_power_can_prevent_can_remain_difficult_to_avoid_for_the_flesh
    {E : Type}
    (passion : E)
    (preventableByGod hardForFlesh naturallyFearful : E → Prop)
    (power : preventableByGod passion)
    (weakness : hardForFlesh passion)
    (object : ∀ e, hardForFlesh e → naturallyFearful e) :
    (preventableByGod passion ∧ naturallyFearful passion) ∧ ¬ (∀ e, preventableByGod e → ¬ naturallyFearful e) := by
  have h := object passion weakness
  exact ⟨⟨power,h⟩,fun all => all passion power h⟩

/-- III.15.7, s. c.. Mark 14 reports the beginning of fear. An actual initial movement establishes the affect in the sensitive appetite. -/
theorem marks_beginning_to_fear_attests_a_genuine_initial_affect_without_settling_whether_it_rules_reason
    {M : Type}
    (garden : M)
    (beginsFear fear : M → Prop)
    (mark : beginsFear garden)
    (inception : ∀ m, beginsFear m → fear m) :
    ∃ m, beginsFear m ∧ fear m := ⟨garden,mark,inception garden mark⟩

/-- III.15.8, arg. 1. The objection reads Aristotle’s example of an effect with an unknown cause as an exhaustive condition of wonder. -/
theorem wonder_is_excluded_by_absence_of_ignorance_if_every_wonder_arises_from_an_unknown_cause
    {E : Type}
    (wonder unknownCause : E → Prop)
    (account : ∀ e, wonder e → unknownCause e)
    (knowledge : ∀ e, ¬ unknownCause e) :
    ¬ (∃ e, wonder e) := fun ⟨e,w⟩ => knowledge e (account e w)

/-- III.15.8, arg. 2. Damascene’s classification of wonder as fear and the magnanimous person of the Ethics are joined in a claim about Christ. The scope of the affect determines its force. -/
theorem magnanimity_excludes_all_wonder_if_every_instance_is_the_overpowering_kind_attributed_to_a_great_imagination
    {P : Type}
    (christ : P)
    (magnanimous wonders overawed : P → Prop)
    (virtue : magnanimous christ)
    (aristotle : ∀ p, magnanimous p → ¬ overawed p)
    (transfer : ∀ p, wonders p → overawed p) :
    ¬ wonders christ := fun w => aristotle christ virtue (transfer christ w)

/-- III.15.8, arg. 3. The objection attributes the ability to produce great things to Christ and generalizes a maxim about a maker’s wonder across every mode of knowing. -/
theorem the_power_to_make_great_things_excludes_wonder_if_what_one_can_make_cannot_be_wonderful_to_one_in_any_mode
    {O : Type}
    (great canMake wondersAt : O → Prop)
    (divine : ∀ x, great x → canMake x)
    (maker : ∀ x, canMake x → ¬ wondersAt x) :
    ∀ x, great x → ¬ wondersAt x := fun x h => maker x (divine x h)

/-- III.15.8, ad 3. Aquinas denies wonder under divine power while admitting a new experience in human acquired knowledge. These can concern the same occasion. -/
theorem a_divine_ability_to_make_an_object_need_not_remove_its_novelty_for_human_experience
    {O : Type}
    (encounter : O)
    (canMake experienceNew humanWonder : O → Prop)
    (power : canMake encounter)
    (meeting : experienceNew encounter)
    (novelty : ∀ x, experienceNew x → humanWonder x) :
    (canMake encounter ∧ humanWonder encounter) ∧ ¬ (∀ x, canMake x → ¬ humanWonder x) := by
  have h := novelty encounter meeting
  exact ⟨⟨power,h⟩,fun all => all encounter power h⟩

/-- III.15.8, s. c.. The evangelist attributes wonder to Jesus on hearing the centurion. The testimony gives an individual occasion rather than an unrestricted thesis about what Jesus previously knew. -/
theorem matthews_report_identifies_the_centurions_speech_as_an_occasion_of_wonder
    {O : Type}
    (confession : O)
    (heard marveled : O → Prop)
    (matthew : heard confession ∧ marveled confession) :
    ∃ x, heard x ∧ marveled x := ⟨confession,matthew⟩

/-- III.15.9, arg. 1. James’s anger of man is read unqualifiedly, and First Corinthians attributes justice to Christ. Scale of the subject in James is the disputed premise. -/
theorem james_excludes_every_anger_from_christ_if_all_anger_is_opposed_to_the_justice_attributed_to_him
    {M : Type}
    (inChrist anger orderedToJustice : M → Prop)
    (paul : ∀ m, inChrist m → orderedToJustice m)
    (jamesReading : ∀ m, anger m → ¬ orderedToJustice m) :
    ∀ m, inChrist m → ¬ anger m := fun m h a => jamesReading m a (paul m h)

/-- III.15.9, ad 1. Gregory distinguishes anger anticipating reason from anger following it. The latter belongs to an action of justice whose principal direction is assigned to reason. -/
theorem anger_following_reason_can_be_an_instrument_of_justice_without_being_its_principal_agent
    {M : Type}
    (zeal : M)
    (followsReason instrumental : M → Prop)
    (principallyAnger : M → Prop)
    (order : followsReason zeal)
    (useOfPassion : ∀ m, followsReason m → instrumental m)
    (principal : ∀ m, instrumental m → ¬ principallyAnger m) :
    instrumental zeal ∧ ¬ principallyAnger zeal := ⟨useOfPassion zeal order,principal zeal (useOfPassion zeal order)⟩

/-- III.15.9, arg. 2. The Aristotelian opposition is taken without distinguishing disordered excess from the passion moderated to its mean. -/
theorem perfect_meekness_excludes_every_anger_if_all_anger_is_contrary_to_meekness
    {P : Type}
    (christ : P)
    (meek angry : P → Prop)
    (virtue : meek christ)
    (opposition : ∀ p, angry p → ¬ meek p) :
    ¬ angry christ := fun h => opposition christ h virtue

/-- III.15.9, arg. 3. The objection separates vice which blinds from zeal which disturbs. Excluding blindness and disturbance removes both only if each effect is inevitable. -/
theorem gregorys_two_effects_on_the_minds_eye_would_exclude_both_kinds_of_anger_if_both_effects_were_unavoidable
    {M : Type}
    (particular : M)
    (vicious zealous blinded distracted : M → Prop)
    (vice : ∀ m, vicious m → blinded m)
    (zeal : ∀ m, zealous m → distracted m)
    (free : ¬ blinded particular ∧ ¬ distracted particular) :
    ¬ (vicious particular ∨ zealous particular) := fun h => h.elim (fun v => free.1 (vice particular v)) (fun z => free.2 (zeal particular z))

/-- III.15.9, ad 3. Divine ordering allows the sensitive and intellectual powers to exercise their respective activity together. The ordinary causal obstruction is accordingly distinguishable from the passion itself. -/
theorem the_ordinary_interference_of_intense_anger_with_contemplation_is_not_required_when_distinct_powers_exercise_their_acts_freely
    {T : Type}
    (occasion : T)
    (zealous contemplation impeded : T → Prop)
    (anger : zealous occasion)
    (intellect : contemplation occasion)
    (free : ∀ t, contemplation t → ¬ impeded t) :
    (zealous occasion ∧ ¬ impeded occasion) ∧ ¬ (∀ t, zealous t → impeded t) := by
  have h := free occasion intellect
  exact ⟨⟨anger,h⟩,fun all => h (all occasion anger)⟩

/-- III.15.9, s. c.. The Gospel’s interpretive use of the psalm identifies the subject of zeal. Its classification as righteous anger supplies the additional premise required by the question. -/
theorem john_applies_the_psalms_zeal_for_the_house_to_christ_and_its_classification_supplies_an_instance_of_anger
    {P : Type}
    (christ : P)
    (houseZeal justAnger : P → Prop)
    (john : houseZeal christ)
    (account : ∀ p, houseZeal p → justAnger p) :
    ∃ p, houseZeal p ∧ justAnger p := ⟨christ,john,account christ john⟩

/-- III.15.10, arg. 1. The objection combines the definitions of wayfarer and comprehensor. Its incompatibility principle is about the same goal under one respect. -/
theorem being_on_the_way_to_an_end_excludes_rest_at_that_end_in_one_and_the_same_respect
    {G : Type}
    (good : G)
    (tends rests : G → Prop)
    (wayfarer comprehensor : Prop)
    (path : wayfarer → tends good)
    (endOfWay : comprehensor → rests good)
    (incompatible : ∀ g, tends g → ¬ rests g) :
    ¬ (wayfarer ∧ comprehensor) := fun h => incompatible good (path h.1) (endOfWay h.2)

/-- III.15.10, arg. 2. The objection cites Augustine to distinguish the soul that enjoys from the body receiving an overflow. The conclusion needs the soul’s possession to exclude every remaining respect of the wayfarer. -/
theorem enjoyment_in_the_mind_would_exclude_every_remaining_way_if_no_bodily_good_were_relevant_to_complete_beatitude
    (possessesFruition lackingBodilyGlory wayfarer : Prop)
    (blessed : possessesFruition)
    (mortal : lackingBodilyGlory)
    (restriction : possessesFruition → lackingBodilyGlory → ¬ wayfarer) :
    ¬ wayfarer := restriction blessed mortal

/-- III.15.10, ad 2. Lombard distinguishes the divine fruition possessed from the resurrection expected. Aquinas adds the relation of the body’s good to beatitude as its secondary or instrumental completion. -/
theorem an_expected_bodily_good_can_complete_beatitude_secondarily_while_the_principal_good_is_already_enjoyed
    {P G : Type}
    (christ : P)
    (fruition resurrection : G)
    (possesses expects : P → G → Prop)
    (seesClearly faithVirtue hopeVirtue : P → Prop)
    (primary secondary : G → Prop)
    (knowledge : seesClearly christ)
    (future : expects christ resurrection)
    (enjoyment : possesses christ fruition)
    (body : ¬ possesses christ resurrection)
    (faith : ∀ p, faithVirtue p → ¬ seesClearly p)
    (hope : ∀ p, hopeVirtue p → ¬ possesses p fruition)
    (properEnd : primary fruition)
    (bodilyGood : secondary resurrection) :
    (primary fruition ∧ possesses christ fruition) ∧ (secondary resurrection ∧ expects christ resurrection) ∧ fruition ≠ resurrection ∧ ¬ hopeVirtue christ := by
  have stages := Lombard.present_fruition_and_clear_knowledge_exclude_the_two_theological_virtues_on_distinct_grounds christ fruition resurrection possesses expects seesClearly faithVirtue hopeVirtue knowledge future enjoyment body faith hope
  exact ⟨⟨properEnd,enjoyment⟩,⟨bodilyGood,stages.2.1.2⟩,stages.2.1.1,stages.1.2⟩

/-- III.15.10, arg. 3. Departed souls enjoy God and their bodies remain in the grave. To transfer their designation to Christ requires that these describe every relevant circumstance. -/
theorem the_comparison_with_departed_saints_requires_enjoyment_and_mortality_to_exhaust_the_relevant_comparison
    {P : Type}
    (christ saint : P)
    (enjoys mortalBody wayfarer : P → Prop)
    (saintState : enjoys saint ∧ mortalBody saint ∧ ¬ wayfarer saint)
    (christState : enjoys christ ∧ mortalBody christ)
    (comparison : ∀ p q, enjoys p → enjoys q → mortalBody p → mortalBody q → ¬ wayfarer p → ¬ wayfarer q) :
    ¬ wayfarer christ := comparison saint christ saintState.1 christState.1 saintState.2.1 christState.2 saintState.2.2

/-- III.15.10, ad 3. The reply gives two differences. The souls of the departed saints are impassible and their buried bodies perform no act tending to bodily glory. Christ’s bodily sufferings can be ordered to that still future good. -/
theorem active_passibility_in_christs_earthly_life_marks_a_difference_from_the_departed_saints
    {P : Type}
    (christ saint : P)
    (enjoys passible bodilyAction tends : P → Prop)
    (vision : enjoys christ ∧ enjoys saint)
    (living : passible christ ∧ bodilyAction christ)
    (dead : ¬ passible saint ∧ ¬ bodilyAction saint)
    (ordered : ∀ p, passible p → bodilyAction p → tends p) :
    (enjoys christ ∧ enjoys saint ∧ tends christ) ∧ (¬ passible saint ∧ ¬ bodilyAction saint) ∧ christ ≠ saint := ⟨⟨vision.1,vision.2,ordered christ living.1 living.2⟩,dead,fun e => dead.2 (e ▸ living.2)⟩

/-- III.15.10, s. c.. Jeremiah compares the addressee to a traveler stopping on earth. The actual application of the image to Christ and its technical interpretation are separate premises. -/
theorem jeremiahs_image_of_the_sojourner_supplies_the_wayfarer_predication_on_its_christological_reading
    {P : Type}
    (christ : P)
    (addressed sojourner wayfarer : P → Prop)
    (reading : addressed christ)
    (jeremiah : ∀ p, addressed p → sojourner p)
    (comparison : ∀ p, sojourner p → wayfarer p) :
    sojourner christ ∧ wayfarer christ := ⟨jeremiah christ reading,comparison christ (jeremiah christ reading)⟩

end Aquinas.FearWonderZealAndTheUnattainedBodilyGood
