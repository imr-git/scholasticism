import Scholasticism.Aquinas.SupplementHumanityOfTheJudge

namespace Aquinas.Supplement

/-- ST Suppl. 90.2, arg. 1 John 19.37 and the same flesh. -/
theorem identity_of_the_crucified_flesh_would_preserve_infirmity_only_if_identity_fixed_all_its_conditions
    (Kind : Type)
    (cross judgment : Kind)
    (body condition : Kind → Nat)
    (sameBody : body cross = body judgment)
    (persistence : ∀ s t, body s = body t → condition s = condition t)
    : condition cross = condition judgment := persistence _ _ sameBody

/-- ST Suppl. 90.2, arg. 2 Matthew and Chrysostom on the signs of the Passion. -/
theorem the_sign_of_the_cross_excludes_glory_only_if_a_mark_of_past_injury_requires_a_current_injury
    (Kind : Type)
    (body : Kind)
    (marks currentlyWounded glorious : Kind → Prop)
    (appearance : marks body)
    (temporalReading : ∀ x, marks x → currentlyWounded x)
    (excludes : ∀ x, currentlyWounded x → ¬ glorious x)
    : ¬ glorious body := excludes _ (temporalReading _ appearance)

/-- ST Suppl. 90.2, arg. 3 Ordinary eyes at the public judgment. -/
theorem one_observer_unable_to_see_glorious_humanity_would_exclude_it_as_a_form_visible_to_everyone
    (Person : Type)
    (observer : Person)
    (canSee : Person → Prop)
    (limitation : ¬ canSee observer)
    : ¬ (∀ p, canSee p) := fun h => limitation (h observer)

/-- ST Suppl. 90.2, arg. 4 The king in his beauty. -/
theorem a_promise_to_the_just_excludes_a_common_sight_only_if_the_entire_reward_consists_in_the_bare_sight
    (Person : Type)
    (enemy : Person)
    (sees reward : Person → Prop)
    (noReward : ¬ reward enemy)
    (commonEffect : ∀ p, sees p → reward p)
    : ¬ sees enemy := fun h => noReward (commonEffect _ h)

/-- ST Suppl. 90.2, arg. 5 The same form in judging and in being judged. -/
theorem a_gloss_promising_the_same_form_requires_a_reading_of_form_as_condition_to_establish_continued_weakness
    (sameForm sameQuality weakAtTrial weakAtJudgment : Prop)
    (gloss : sameForm)
    (proposedSense : sameForm → sameQuality)
    (history : weakAtTrial)
    (transfer : sameQuality → weakAtTrial → weakAtJudgment)
    : weakAtJudgment := transfer (proposedSense gloss) history

/-- ST Suppl. 90.2, s. c. 1 Luke 21.27. -/
theorem lukes_power_and_majesty_support_the_reading_of_glorious_manifestation
    (Kind : Type)
    (advent : Kind)
    (powerful majestic manifestsGlory : Kind → Prop)
    (luke : powerful advent ∧ majestic advent)
    (sense : ∀ a, powerful a → majestic a → manifestsGlory a)
    : manifestsGlory advent := sense _ luke.1 luke.2

/-- ST Suppl. 90.2, s. c. 2 The judge above the judged. -/
theorem a_judge_outstanding_above_already_glorious_subjects_must_exceed_the_minimum_assigned_to_glory_under_the_proposed_order
    (threshold subject judge : Nat)
    (glory : threshold ≤ subject)
    (superiority : subject < judge)
    : threshold < judge := Nat.lt_of_le_of_lt glory superiority

/-- ST Suppl. 90.2, s. c. 3 The two advents compared. -/
theorem the_reversal_from_undergoing_trial_to_exercising_judgment_changes_the_fitting_public_manifestation
    (Kind : Type)
    (first second : Kind)
    (undergoes judges weak glorious : Kind → Prop)
    (roles : undergoes first ∧ judges second)
    (appearances : (∀ a, undergoes a → weak a) ∧ (∀ a, judges a → glorious a))
    : weak first ∧ glorious second := ⟨appearances.1 _ roles.1,appearances.2 _ roles.2⟩

/-- ST Suppl. 90.2, co. Representation before the Father and communication of divine gifts. -/
theorem the_two_directions_of_mediation_explain_why_the_two_advents_manifest_different_conditions
    (Kind : Type)
    (first last : Kind)
    (representsHuman communicatesJustice manifestsWeakness manifestsGlory : Kind → Prop)
    (offices : representsHuman first ∧ communicatesJustice last)
    (solidarity : ∀ e, representsHuman e → manifestsWeakness e)
    (display : ∀ e, communicatesJustice e → manifestsGlory e)
    : manifestsWeakness first ∧ manifestsGlory last := ⟨solidarity _ offices.1,display _ offices.2⟩

/-- ST Suppl. 90.2, ad 1 The same flesh in another state. -/
theorem numerical_identity_of_flesh_is_consistent_with_a_changed_condition
    (Kind : Type)
    (body : Kind)
    (first last : Nat)
    (different : first ≠ last)
    : (body,first) ≠ (body,last) := fun h => different (congrArg Prod.snd h)

/-- ST Suppl. 90.2, ad 2 The wounds as signs of victory. -/
theorem the_earlier_proof_on_healed_scars_supports_memorial_testimony_without_a_present_passivity
    (Kind : Type)
    (body : Kind)
    (scars recallsPassion currentlyWounded : Kind → Prop)
    (marks : scars body)
    (testimony : ∀ x, scars x → recallsPassion x)
    (healed : ¬ currentlyWounded body)
    : recallsPassion body ∧ ¬ (∀ x, recallsPassion x → currentlyWounded x) := by
  have h := Aquinas.Tertia.the_presence_of_scars_can_ground_testimony_without_present_injury Kind body scars recallsPassion currentlyWounded marks testimony healed
  exact ⟨h.1,fun all => h.2 (all _ h.1)⟩

/-- ST Suppl. 90.2, ad 3 Visibility to every observer. -/
theorem the_formal_object_argument_for_ordinary_eyes_applies_to_each_witness_when_the_visible_glory_is_manifested
    (Person Kind : Type)
    (ordinary glorious : Kind)
    (quality : Kind → Nat)
    (capacity sees : Person → Kind → Prop)
    (common : quality glorious = quality ordinary)
    (nativeSight : ∀ p, capacity p ordinary)
    (kindDetermines : ∀ p a b, quality a = quality b → capacity p a → capacity p b)
    (display : ∀ p, capacity p glorious → sees p glorious)
    : ∀ p, sees p glorious := fun p => display p (the_same_visible_quality_can_be_the_object_of_ordinary_sight_despite_its_extraordinary_source Kind ordinary glorious quality (capacity p) common (nativeSight p) (kindDetermines p))

/-- ST Suppl. 90.2, ad 4 Isaiah 26.11 and opposed responses. -/
theorem the_same_visible_splendor_can_be_an_object_of_joy_to_a_friend_and_of_grief_to_an_enemy
    (Person : Type)
    (friend enemy : Person)
    (sees loves resents rejoices grieves : Person → Prop)
    (vision : sees friend ∧ sees enemy)
    (dispositions : loves friend ∧ resents enemy)
    (glad : ∀ p, sees p → loves p → rejoices p)
    (grief : ∀ p, sees p → resents p → grieves p)
    : rejoices friend ∧ grieves enemy := ⟨glad _ vision.1 dispositions.1,grief _ vision.2 dispositions.2⟩

/-- ST Suppl. 90.2, ad 5 Nature and quality as different referents of form. -/
theorem the_same_human_nature_can_be_present_in_trial_and_judgment_while_the_quality_of_weakness_is_absent_at_the_later_act
    (Kind : Type)
    (trial judgment : Kind)
    (nature : Kind → Nat)
    (weak : Kind → Prop)
    (same : nature trial = nature judgment)
    (conditions : weak trial ∧ ¬ weak judgment)
    : ¬ (∀ a b, nature a = nature b → (weak a ↔ weak b)) := fun h => conditions.2 ((h _ _ same).mp conditions.1)

/-- ST Suppl. 90.3, arg. 1 Knowing that and seeing what. -/
theorem knowledge_that_christ_is_god_would_give_joyless_essential_vision_only_if_propositional_knowledge_entailed_that_vision
    (Person : Type)
    (witness : Person)
    (knowsThat seesEssence rejoices : Person → Prop)
    (judgment : knowsThat witness ∧ ¬ rejoices witness)
    (identification : ∀ p, knowsThat p → seesEssence p)
    : ∃ p, seesEssence p ∧ ¬ rejoices p := ⟨witness,identification _ judgment.1,judgment.2⟩

/-- ST Suppl. 90.3, arg. 2 The argument from a hostile will. -/
theorem grief_at_the_mediators_visible_glory_predicts_grief_at_the_essence_only_if_the_two_encounters_share_one_affective_rule
    (humanity divinity : Nat)
    (grief : Nat → Nat)
    (hostile : humanity < divinity)
    (transfer : ∀ a b, a < b → grief a < grief b)
    : grief humanity < grief divinity := transfer _ _ hostile

/-- ST Suppl. 90.3, arg. 3 The intellect can precede affection. -/
theorem an_example_of_understanding_without_joy_disproves_a_universal_rule_but_needs_a_further_premise_to_apply_to_essential_vision
    (Kind : Type)
    (ordinary : Kind)
    (understands rejoices : Kind → Prop)
    (exampleHere : understands ordinary ∧ ¬ rejoices ordinary)
    : ¬ (∀ e, understands e → rejoices e) := fun h => exampleHere.2 (h _ exampleHere.1)

/-- ST Suppl. 90.3, arg. 4 Receiving according to the mode of the recipient. -/
theorem reception_in_a_sorrowful_subject_predicts_continued_sorrow_only_if_the_present_affection_cannot_be_displaced
    (priorSorrow laterSorrow joy : Prop)
    (present : priorSorrow)
    (persistence : priorSorrow → laterSorrow)
    (incompatibility : laterSorrow → ¬ joy)
    : ¬ joy := incompatibility (persistence present)

/-- ST Suppl. 90.3, arg. 5 The same bread and different palates. -/
theorem the_analogy_of_a_diseased_palate_requires_an_intellectual_defect_removing_the_same_kind_of_proportion
    (disordered proportion joy : Prop)
    (condition : disordered)
    (sameEffect : disordered → ¬ proportion)
    (naturalFit : joy → proportion)
    : ¬ joy := fun h => sameEffect condition (naturalFit h)

/-- ST Suppl. 90.3, s. c. 1 John 17.3 and eternal life. -/
theorem the_beautifying_knowledge_named_in_john_entails_joy_under_the_account_of_beatitude
    (Person : Type)
    (essentialVision blessed rejoices : Person → Prop)
    (johnReading : ∀ p, essentialVision p → blessed p)
    (beatitude : ∀ p, blessed p → rejoices p)
    : ¬ (∃ p, essentialVision p ∧ ¬ rejoices p) := fun ⟨p,v,h⟩ => h (beatitude p (johnReading p v))

/-- ST Suppl. 90.3, s. c. 2 A natural desire to know. -/
theorem knowing_truth_itself_gives_the_pleasure_of_truth_under_the_principle_invoked_from_the_metaphysics
    (Kind : Type)
    (god truthItself : Kind)
    (delights : Kind → Prop)
    (identity : god = truthItself)
    (truthDelights : delights truthItself)
    : delights god := identity ▸ truthDelights

/-- ST Suppl. 90.3, s. c. 3 The possible contrary of intellection. -/
theorem the_exclusion_of_intellectual_sorrow_forces_delight_only_under_the_contrarys_dichotomy
    (alwaysDelights canGrieve : Prop)
    (division : ¬ alwaysDelights → canGrieve)
    (intellectual : ¬ canGrieve)
    : alwaysDelights := Classical.byContradiction (fun h => intellectual (division h))

/-- ST Suppl. 90.3, co. A good thing and the ground of its goodness. -/
theorem joyless_direct_vision_would_require_an_admixture_excluded_by_the_texts_account_of_essential_goodness
    (Person Kind : Type)
    (god : Kind)
    (essential admixture : Kind → Prop)
    (sees : Person → Kind → Prop)
    (rejoices : Person → Prop)
    (divineGood : essential god)
    (pure : ∀ x, essential x → ¬ admixture x)
    (impediment : ∀ p x, sees p x → ¬ rejoices p → admixture x)
    : ∀ p, sees p god → rejoices p := fun p vision => Classical.byContradiction (fun h => pure _ divineGood (impediment p god vision h))

/-- ST Suppl. 90.3, co. The earlier premise about essential goodness. -/
theorem the_divine_subject_is_selected_by_the_three_marks_of_essential_goodness_in_the_earlier_metaphysical_account
    (Kind : Type)
    (god object : Kind)
    (subsistent powers ownEnd : Kind → Prop)
    (divineBeing : subsistent god)
    (divinePowers : powers god)
    (final : ownEnd god)
    (created : ∀ x, x ≠ god → ¬ subsistent x)
    (marks : subsistent object ∧ powers object ∧ ownEnd object)
    : object = god := (Aquinas.Prima.essential_goodness_is_unique Kind god subsistent powers ownEnd divineBeing divinePowers final created object).mp marks

/-- ST Suppl. 90.3, ad 1 Knowledge from signs. -/
theorem manifest_indications_can_give_knowledge_of_divinity_without_giving_an_unrepentant_observer_essential_vision
    (Person : Type)
    (witness : Person)
    (humanity essence joy sign knows : Person → Prop)
    (appearance : humanity witness)
    (sorrow : ¬ joy witness)
    (happiness : ∀ p, essence p → joy p)
    (indication : sign witness)
    (recognition : ∀ p, sign p → knows p)
    : knows witness ∧ (∃ p, humanity p ∧ ¬ essence p) := ⟨recognition _ indication,Lombard.the_judges_visible_humanity_need_not_confer_beatific_sight witness humanity essence joy appearance sorrow happiness⟩

/-- ST Suppl. 90.3, ad 2 An effect contrary to one’s will. -/
theorem opposition_to_a_divine_command_is_not_identical_with_opposition_to_goodness_as_such
    (Kind : Type)
    (command goodness : Kind)
    (hated : Kind → Prop)
    (dispositions : hated command ∧ ¬ hated goodness)
    : command ≠ goodness ∧ ¬ (∀ k, hated k) := ⟨fun h => dispositions.2 (h ▸ dispositions.1),fun h => dispositions.2 (h goodness)⟩

/-- ST Suppl. 90.3, ad 3 Knowledge by effects during earthly life. -/
theorem the_ordinary_gap_between_knowing_and_delighting_cannot_refute_delight_in_a_direct_vision_of_essential_goodness
    (Person Kind : Type)
    (p : Person)
    (god : Kind)
    (byEffects rejoices : Person → Prop)
    (essential admixture : Kind → Prop)
    (sees : Person → Kind → Prop)
    (ordinary : byEffects p ∧ ¬ rejoices p)
    (divineGood : essential god)
    (pure : ∀ k, essential k → ¬ admixture k)
    (impediment : ∀ q k, sees q k → ¬ rejoices q → admixture k)
    : byEffects p ∧ ¬ sees p god := ⟨ordinary.1,fun vision => ordinary.2 (joyless_direct_vision_would_require_an_admixture_excluded_by_the_texts_account_of_essential_goodness Person Kind god essential admixture sees rejoices divineGood pure impediment p vision)⟩

/-- ST Suppl. 90.3, ad 4 Sorrow as a passion. -/
theorem a_stronger_contrary_affection_can_displace_present_sorrow_instead_of_leaving_it_as_the_fixed_mode_of_reception
    (sorrow strengthOfVision : Nat)
    (sorrowPersists : Prop)
    (stronger : sorrow < strengthOfVision)
    (persistence : sorrowPersists → strengthOfVision ≤ sorrow)
    : ¬ sorrowPersists := fun h => (Nat.not_le_of_lt stronger) (persistence h)

/-- ST Suppl. 90.3, ad 5 Bodily organ, intellectual image and their objects. -/
theorem a_remaining_natural_orientation_prevents_the_diseased_organ_analogy_from_covering_divine_goodness
    (Kind : Type)
    (palate intellect : Kind)
    (disordered proportion remainsImage : Kind → Prop)
    (palateCase : disordered palate ∧ ¬ proportion palate)
    (spiritual : disordered intellect ∧ remainsImage intellect)
    (imageGround : ∀ f, remainsImage f → proportion f)
    : (∃ f, disordered f ∧ ¬ proportion f) ∧ (∃ f, disordered f ∧ proportion f) := ⟨⟨palate,palateCase⟩,⟨intellect,spiritual.1,imageGround _ spiritual.2⟩⟩

end Aquinas.Supplement
