import Scholasticism.Aquinas.PassionsInChrist
import Scholasticism.Aquinas.VitalPowers
import Scholasticism.Aquinas.TheScopeOfSufferingAndTheMeasureOfSorrow

namespace Aquinas.TheSubjectOfSufferingAndThePowerOfFruition

/-- III.46.7, arg. 1. Taking Aristotle’s intellect as a power without a bodily organ yields an exception to the claim that every power suffers in virtue of its own organ. The scope of this negative is narrower than suffering of the whole soul in essence. -/
theorem a_power_without_an_organ_excludes_an_unrestricted_distribution_of_suffering_through_organs
    {F : Type}
    (intellect : F)
    (hasOrgan suffersThroughOwnOrgan : F → Prop)
    (aristotle : ¬ hasOrgan intellect)
    (mode : ∀ f, suffersThroughOwnOrgan f → hasOrgan f) :
    ¬ (∀ f, suffersThroughOwnOrgan f) := fun all => aristotle (mode _ (all _))

/-- III.46.7, ad 1. The reply refers back to the Prima on intellect and the essence of the soul. I.77.6 shows that powers whose bearers differ are nevertheless rooted in the soul. Under a common-subject affection the intellect can participate even where it has no organ of its own. -/
theorem the_intellect_can_be_affected_through_its_root_although_it_has_no_bodily_organ_of_its_own
    {S F : Type}
    (soul composite : S)
    (intellect : F)
    (bearer : F → S)
    (rooted : F → S → Prop)
    (through : S → S → Prop)
    (affected : S → Prop)
    (affectedThroughRoot hasOwnOrgan : F → Prop)
    (division : ∀ p, bearer p = soul ∨ bearer p = composite)
    (actualSoul : through soul soul)
    (actualBody : through composite soul)
    (rootRule : ∀ p x, through (bearer p) x → rooted p x)
    (pain : affected soul)
    (communication : ∀ p s, rooted p s → affected s → affectedThroughRoot p)
    (intellective : ¬ hasOwnOrgan intellect) :
    (rooted intellect soul ∧ affectedThroughRoot intellect) ∧ ¬ hasOwnOrgan intellect := by
  have roots := Aquinas.Prima.the_essence_of_the_soul_is_the_root_of_both_kinds_of_power S F soul composite bearer rooted through division actualSoul actualBody rootRule
  exact ⟨⟨roots intellect,communication _ _ (roots intellect) pain⟩,intellective⟩

/-- III.46.7, arg. 2. Higher reason regards eternal principles, following Augustine On the Trinity XII. They present no opposition to Christ under this description. If sorrow by a proper object requires opposition, that proper-object sorrow is excluded. -/
theorem an_object_free_from_opposition_cannot_cause_sorrow_in_the_power_contemplating_it_under_that_aspect
    {F O : Type}
    (higher : F)
    (divine : O)
    (opposes causesProperSorrow : F → O → Prop)
    (object : ¬ opposes higher divine)
    (sorrow : ∀ f o, causesProperSorrow f o → opposes f o) :
    ¬ causesProperSorrow higher divine := fun pain => object (sorrow _ _ pain)

/-- III.46.7, ad 2. The reply limits the objection to affection from the proper object. Applying the article’s account to higher reason as one power and a lower distressed power gives a counterexample to equating common-subject suffering with suffering from the proper object. -/
theorem absence_of_sorrow_from_higher_reasons_proper_object_leaves_suffering_through_the_shared_subject
    {F : Type}
    (higher lower : F)
    (inSubject inObject : F → Prop)
    (whole : ∀ f, inSubject f)
    (contemplation : ¬ inObject higher)
    (distress : inObject lower) :
    (inSubject higher ∧ ¬ inObject higher) ∧ ¬ (∀ f, inSubject f → inObject f) := by
  have modes := Aquinas.Tertia.suffering_through_a_common_subject_does_not_imply_each_powers_object_is_painful F higher lower inSubject inObject whole contemplation distress
  exact ⟨⟨modes.1,modes.2.1⟩,fun every => modes.2.1 (every _ modes.1)⟩

/-- III.46.7, arg. 3. The objection appeals to Jerome’s distinction of an initial movement and a completed perturbation. Under a definition requiring lost control of reason, the absence of the latter excludes that kind of complete passion. The further conclusion about the whole subject requires another premise. -/
theorem when_complete_passion_is_defined_by_displacement_of_reason_its_absence_excludes_displacement
    {A : Type}
    (movement : A)
    (complete displacesReason : A → Prop)
    (definitionOfCompletion : ∀ a, complete a → displacesReason a)
    (governed : ¬ displacesReason movement) :
    ¬ complete movement := fun c => governed (definitionOfCompletion _ c)

/-- III.46.7, ad 3. III.15.4 exhibits a sensitive movement with a fitting object, governed origin and an effect leaving judgment free. This yields an actual counterexample to the claim that every felt passion displaces reason. The present reply distinguishes such displacement from suffering through the subject. -/
theorem a_real_sensory_movement_can_leave_reason_free_to_judge_it
    {M : Type}
    (sensitive licit directed dominates : M → Prop)
    (actual : ∃ m, sensitive m)
    (object : ∀ m, sensitive m → licit m)
    (origin : ∀ m, sensitive m → directed m)
    (effect : ∀ m, directed m → ¬ dominates m) :
    (∃ m, sensitive m ∧ directed m ∧ ¬ dominates m) ∧ ¬ (∀ m, sensitive m → dominates m) := by
  obtain ⟨m,h,_,right,free⟩ := Aquinas.PassionsInChrist.a_real_passion_can_remain_subject_to_judgment sensitive licit directed dominates actual object origin effect
  exact ⟨⟨m,h,right,free⟩,fun all => free (all _ h)⟩

/-- III.46.7, arg. 4. The objection appeals to the Topics on the pleasure of contemplation. If speculative sorrow needed an object opposed to truth precisely as contemplated, the assumed absence of that opposite rules it out under this description. -/
theorem the_objects_which_give_speculative_contemplation_its_pleasure_do_not_thereby_supply_a_contrary_sorrow
    {O : Type}
    (opposedToTruth producesSpeculativeGrief : O → Prop)
    (contemplation : ∀ o, ¬ opposedToTruth o)
    (contrary : ∀ o, producesSpeculativeGrief o → opposedToTruth o) :
    ¬ (∃ o, producesSpeculativeGrief o) := fun ⟨o,h⟩ => contemplation o (contrary o h)

/-- III.46.7, ad 4. Truth considered absolutely perfects speculative intellect. An event whose truth is known may nevertheless distress the suffering subject. Distinguishing the two descriptions prevents transferring grief in the subject to truth as the formal object of speculation. -/
theorem what_perfects_the_intellect_as_true_can_be_apprehended_by_the_same_subject_as_an_occasion_of_grief
    {O : Type}
    (event : O)
    (knownTrue perfectsIntellect painfulAsTrue distressesSubject : O → Prop)
    (knowledge : knownTrue event)
    (perfection : ∀ o, knownTrue o → perfectsIntellect o)
    (objectRule : ∀ o, perfectsIntellect o → ¬ painfulAsTrue o)
    (grief : distressesSubject event) :
    (perfectsIntellect event ∧ ¬ painfulAsTrue event) ∧ distressesSubject event := by
  have perfects := perfection _ knowledge
  exact ⟨⟨perfects,objectRule _ perfects⟩,grief⟩

/-- III.46.7, s. c.. Lombard III.15.1 quotes Augustine on Psalm 87:4. The interlinear gloss also names compassion for the perishing people. The Master’s distinction supplies a borne evil which is suffering without vice. Aquinas then treats this scriptural fullness as bearing on the whole soul. The scope here is the sense of evil in the proof. -/
theorem the_gloss_on_the_afflicted_soul_allows_sorrow_of_compassion_without_ascribing_a_vice
    {A : Type}
    (sorrow : A)
    (borne sufferedEvil vice : A → Prop)
    (apparentOnly : Prop)
    (psalm : borne sorrow)
    (grief : sufferedEvil sorrow)
    (integrity : ¬ vice sorrow)
    (appearance : apparentOnly → (∀ s, sufferedEvil s → ¬ borne s)) :
    (∃ s, borne s ∧ sufferedEvil s ∧ ¬ vice s) ∧ ¬ (∀ s, sufferedEvil s → vice s) := by
  have master := Lombard.the_psalms_evils_include_human_sorrows_without_entailing_moral_vices sorrow borne sufferedEvil vice apparentOnly psalm grief integrity appearance
  exact ⟨master.1,master.2.2⟩

/-- III.46.8, arg. 1. The objection combines suffering of the whole soul with opposition of pain and joy. If pain is distributed over every power in the very respect in which joy would occur, no power can be joyful in that respect. The reply examines this last qualification. -/
theorem opposed_affects_cannot_belong_to_the_same_power_in_the_same_respect
    {P R : Type}
    (respect : R)
    (pain joy : P → R → Prop)
    (distribution : ∀ p, pain p respect)
    (opposition : ∀ p r, pain p r → ¬ joy p r) :
    ¬ (∃ p, joy p respect) := fun ⟨p,h⟩ => opposition p respect (distribution p) h

/-- III.46.8, ad 1. In Aquinas’s solution higher reason enjoys in its own act and suffers through its underlying subject. Local incompatibility therefore demonstrates that the two respects differ, even though the bearer is the same. -/
theorem joy_and_pain_ascribed_to_one_power_under_incompatible_predicates_require_distinct_respects
    {P R : Type}
    (higher : P)
    (object root : R)
    (rejoices suffers : P → R → Prop)
    (fruition : rejoices higher object)
    (passion : suffers higher root)
    (opposition : ∀ p r, rejoices p r → ¬ suffers p r) :
    object ≠ root ∧ (∃ p, rejoices p object ∧ suffers p root) := ⟨fun eq => opposition _ _ fruition (eq.symm ▸ passion),⟨higher,fruition,passion⟩⟩

/-- III.46.8, arg. 2. The objection adduces Aristotle on intense sorrow impeding pleasure. If it held across any two powers under all conditions, its application would exclude the asserted simultaneous fruition. Aquinas restricts the transfer rule in reply. -/
theorem a_rule_transferring_the_effect_of_every_intense_sorrow_to_every_pleasure_would_exclude_simultaneous_fruition
    {F : Type}
    (lower higher : F)
    (intenseSorrow fruition : F → Prop)
    (passion : intenseSorrow lower)
    (transfer : ∀ p q, intenseSorrow p → ¬ fruition q) :
    ¬ fruition higher := transfer _ _ passion

/-- III.46.8, ad 2. The reply locates Aristotle’s result in a communication from one power to another. Without the relevant overflow the ordinary route of interference is unavailable. Christ’s lower pain and the exercise of the higher power can thus be considered in their proper acts. -/
theorem an_ordinary_interference_rule_conditioned_on_overflow_does_not_apply_in_its_absence
    {F : Type}
    (lower higher : F)
    (overflow interferesByOverflow : F → F → Prop)
    (painful : F → Prop)
    (passion : painful lower)
    (exceptionRule : ¬ overflow lower higher)
    (route : ∀ f g, interferesByOverflow f g → overflow f g) :
    (painful lower ∧ ¬ interferesByOverflow lower higher) ∧ ¬ (∀ f, painful f → interferesByOverflow f higher) := by
  have free := fun (h : interferesByOverflow lower higher) => exceptionRule (route _ _ h)
  exact ⟨⟨passion,free⟩,fun always => free (always _ passion)⟩

/-- III.46.8, arg. 3. The objection invokes Augustine On Christian Teaching I. Beatific enjoyment presupposes knowing and loving God. A power unable to attain the requisite activity supplies an exception to a distributive ascription of fruition. -/
theorem one_power_incapable_of_the_cognitive_or_loving_act_excludes_fruition_distributed_over_all_powers
    {F : Type}
    (lower : F)
    (reachesGod enjoys : F → Prop)
    (limit : ¬ reachesGod lower)
    (augustine : ∀ p, enjoys p → reachesGod p) :
    ¬ (∀ p, enjoys p) := fun all => limit (augustine _ (all _))

/-- III.46.8, ad 3. The last reply concedes the objection about all powers. Taking fruition of a power belonging to the soul to ground an attribution to the subject still leaves a lower power as a counterexample to the distributive statement. -/
theorem the_subject_can_be_called_blessed_through_a_higher_power_without_every_power_eliciting_fruition
    {S P : Type}
    (soul : S)
    (higher lower : P)
    (ofSoul : P → S → Prop)
    (enjoys : P → Prop)
    (calledBlessed : S → Prop)
    (root : ofSoul higher soul)
    (fruit : enjoys higher)
    (attribution : ∀ p s, ofSoul p s → enjoys p → calledBlessed s)
    (lowerPart : ofSoul lower soul)
    (limit : ¬ enjoys lower) :
    calledBlessed soul ∧ ¬ (∀ p, ofSoul p soul → enjoys p) := ⟨attribution _ _ root fruit,fun all => limit (all _ lowerPart)⟩

/-- III.46.8, s. c.. The counterauthority cites Damascene on the flesh being allowed its proper activity and passivity. Aquinas extends the principle by parity to the blessed soul. Given its proper act is fruition and its operation is allowed in the Passion, that act can occur then. -/
theorem allowing_each_constituent_its_proper_operation_gives_a_reason_for_fruition_during_the_passion
    {P A : Type}
    (higher : P)
    (fruition : A)
    (proper allowed exercised : P → A → Prop)
    (beatitude : proper higher fruition)
    (permission : ∀ p a, proper p a → allowed p a)
    (actRule : ∀ p a, proper p a → allowed p a → exercised p a) :
    allowed higher fruition ∧ exercised higher fruition := by
  have permits := permission _ _ beatitude
  exact ⟨permits,actRule _ _ beatitude permits⟩

end Aquinas.TheSubjectOfSufferingAndThePowerOfFruition
