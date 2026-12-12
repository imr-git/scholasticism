import Batteries.Tactic.Classical
import Aesop
import Scholasticism.Suarez.DM_II_4

namespace Suarez.Accidents

/-- DM LIV.1 §§4–10. One can think about a possible tree and about blindness as though it were a
    positive feature. Only the latter, under that description, is a being of reason in Suárez’s strict
    sense. The possible tree could have real being. The common use of “being” across these cases depends
    on analogy. -/
theorem dm_54_1_objective_being_only {Content : Type u}
    (merelyIntentionalUnderDescription representedAsAnEntity realizableUnderDescription : Content → Prop)
    (fallUnderOneIntrinsicConcept : Content → Content → Prop)
    (y x : Content)
    (merely_intentional_criterion : ∀ z, merelyIntentionalUnderDescription z ↔ representedAsAnEntity z ∧ ¬
        realizableUnderDescription z)
    (possible_object : representedAsAnEntity y ∧ realizableUnderDescription y)
    (common_concept_test : fallUnderOneIntrinsicConcept x y → (realizableUnderDescription y →
        realizableUnderDescription x))
    : ¬ merelyIntentionalUnderDescription y ∧ (merelyIntentionalUnderDescription x → ¬
        fallUnderOneIntrinsicConcept x y) := by
  classical
  aesop

/-- DM LIV.2 §§3–4, 14–18, 22–25. The intellect forms a strict being of reason when it represents
    something as an entity under a description it could not really satisfy. Merely being thought about
    also applies to possible and actual things. Knowing what someone has imagined need not involve
    making the same fiction, as Suárez argues in the case of divine knowledge. -/
theorem dm_54_2_intentional_production {Mind : Type u} {Content : Type v}
    (realizableUnderDescription : Content → Prop)
    (constructsMerelyIntentionalContent representsAsAnEntity : Mind → Content → Prop)
    (isKnownBy : Content → Mind → Prop)
    (knowsCreatureImagines combinesIncompatibleImages picturedAsOne imaginaryFiction : Mind → Content → Prop)
    (y : Content)
    (i g : Mind)
    (x imagined : Content)
    (formation_criterion : ∀ m z, constructsMerelyIntentionalContent m z ↔ representsAsAnEntity m z ∧ ¬
        realizableUnderDescription z)
    (cognition_of_real_content : isKnownBy y i ∧ realizableUnderDescription y)
    (knowledge_without_fabrication : knowsCreatureImagines g x ∧ ¬ representsAsAnEntity g x)
    (incompatible_images : combinesIncompatibleImages i imagined → picturedAsOne i imagined ∧ ¬
        realizableUnderDescription imagined)
    (imagined_unity : picturedAsOne i imagined ∧ ¬ realizableUnderDescription imagined → imaginaryFiction i
        imagined)
    : ((isKnownBy y i ∧ ¬ constructsMerelyIntentionalContent i y) ∧ (knowsCreatureImagines g x ∧ ¬
        constructsMerelyIntentionalContent g x)) ∧ (combinesIncompatibleImages i imagined → imaginaryFiction
        i imagined) := by
  classical
  aesop

/-- DM LIV.3 §§3–9. A mind can project a relation onto things or represent a lack as if it were a
    positive feature. Among lacks, a privation requires a bearer naturally capable of the missing
    feature. Negation in the wider sense requires only that the feature be absent. -/
theorem dm_54_3_three_kinds_of_thought_object {Content : Type u}
    (conceivedAbsence bearerNaturallyCapable privation bareNegation projectedRelation
        merelyIntentionalRelation : Content → Prop)
    (x : Content)
    (privation_condition : conceivedAbsence x ∧ bearerNaturallyCapable x → privation x)
    (bare_absence : conceivedAbsence x ∧ ¬ bearerNaturallyCapable x → bareNegation x)
    (projected_relation : projectedRelation x → merelyIntentionalRelation x)
    (division : conceivedAbsence x ∨ projectedRelation x)
    : privation x ∨ bareNegation x ∨ merelyIntentionalRelation x := by
  classical
  by_cases aptitude : bearerNaturallyCapable x <;> aesop

/-- DM LIV.4 §§2–10. Suárez distinguishes a narrow and a broad reading of his classification. On the
    broad reading even an impossible fiction falls under negation. Imagining empty space as though it
    had dimensions represents an absence in positive terms and supplies no fourth kind. -/
theorem dm_54_4_scope_of_the_division {Content : Type u}
    (merelyIntentionalObject projectedRelation conceivedLack impossibleFiction merelyIntentionalRelation
        privation negation : Content → Prop)
    (x : Content)
    (division_by_content : merelyIntentionalObject x → projectedRelation x ∨ conceivedLack x ∨
        impossibleFiction x)
    (projected_relation : projectedRelation x → merelyIntentionalRelation x)
    (representation_of_absence : conceivedLack x → privation x ∨ negation x)
    (impossible_fiction_case : impossibleFiction x → negation x)
    : merelyIntentionalObject x → merelyIntentionalRelation x ∨ privation x ∨ negation x := by
  classical
  aesop

/-- DM LIV.5 §§3–11, 15–19, 24–27. A stone and a sight-capable animal can both lack sight. Only the
    latter can be blind in the strict sense. A privation requires an actual subject naturally capable of
    the missing feature. Both privation and simple negation can therefore have a basis in how things
    are. -/
theorem dm_54_5_privation_requires_aptitude {Bearer : Type u} {Capacity : Type v}
    (isPrivativelyDeprivedOf lacks naturallyCapableOf : Bearer → Capacity → Prop)
    (stone : Bearer)
    (sight : Capacity)
    (animal : Bearer)
    (privation_criterion : ∀ z w, isPrivativelyDeprivedOf z w ↔ lacks z w ∧ naturallyCapableOf z w)
    (stone_lacks_capacity : lacks stone sight ∧ ¬ naturallyCapableOf stone sight)
    (animal_has_capacity : lacks animal sight ∧ naturallyCapableOf animal sight)
    : isPrivativelyDeprivedOf animal sight ∧ ¬ isPrivativelyDeprivedOf stone sight := by
  classical
  aesop

/-- DM LIV.6 §§1–11. A mind can represent one thing as related to another even when the corresponding
    real relation is absent. The comparison may be invented or partly grounded. A missing counterpart,
    insufficient real distinction or an inadequate ground can each explain the failure. A merely
    conceived converse of a one-way real relation is one case. -/
theorem dm_54_6_defects_of_real_reference {Entity : Type u}
    (counterpartExists : Entity → Prop)
    (objectiveRelation distinctInReality hasSufficientGround merelyIntentionalRelation representedRelation :
        Entity → Entity → Prop)
    (f t : Entity)
    (real_relation_conditions : objectiveRelation f t → counterpartExists t ∧ distinctInReality f t ∧
        hasSufficientGround f t)
    (intentional_relation_criterion : merelyIntentionalRelation f t ↔ representedRelation f t ∧ ¬
        objectiveRelation f t)
    (failure_of_real_ground : representedRelation f t ∧ (¬ counterpartExists t ∨ ¬ distinctInReality f t ∨ ¬
        hasSufficientGround f t))
    : merelyIntentionalRelation f t := by
  classical
  aesop

/-- LIV.1 §§5–6. A thought can be real even when nothing could be the way
    its content represents it as being. -/
def strictBeingOfReason {Topic : Type u} (senses : SensesOfBeing Topic)
    (conceivedAsBeing : Topic → Prop) (x : Topic) : Prop :=
  conceivedAsBeing x ∧ ¬ senses.hasRealEssence x

/-- I.1 §26, II.4 §§11–12 and LIV.1 §§5–6. A possible creature and an
    unrealizable object of thought differ in whether metaphysics directly studies them. -/
theorem possible_and_intentional_objects {Topic : Type u} (senses : SensesOfBeing Topic)
    (conceivedAsBeing direct : Topic → Prop) (scope : Adequate direct senses.hasRealEssence)
    {possible fiction : Topic} (potential : senses.potentialOnly possible)
    (intentional : strictBeingOfReason senses conceivedAsBeing fiction) :
    direct possible ∧ ¬ direct fiction ∧ ¬ strictBeingOfReason senses conceivedAsBeing possible := by
  refine ⟨(scope possible).mp potential.1, ?_, ?_⟩
  · exact fun inScope => intentional.2 ((scope fiction).mpr inScope)
  · exact fun mereThought => mereThought.2 potential.1

/-- LIV.1 §§5–6 and II.4 §§11–12. Under an explicit modal interpretation of real
    essence, one act can present two nonactual contents. Only the realizable content
    falls within the direct scope of metaphysics. A situation is an index of realization. -/
theorem thinking_about_a_content_does_not_entail_possibility
    {Content : Type u} {Situation : Type v} {Act : Type w}
    (senses : SensesOfBeing Content) (direct : Content → Prop)
    (realizes : Situation → Content → Prop) (presentsAsEntity : Act → Content → Prop)
    (actual : Situation) (act : Act) {possible fiction : Content}
    (scope : Adequate direct senses.hasRealEssence)
    (essence : ∀ c, senses.hasRealEssence c ↔ ∃ situation, realizes situation c)
    (actuality : ∀ c, senses.actuallyExists c ↔ realizes actual c)
    (thinksPossible : presentsAsEntity act possible) (thinksFiction : presentsAsEntity act fiction)
    (currentlyAbsent : ¬ realizes actual possible) (couldOccur : ∃ situation, realizes situation possible)
    (unrealizable : ¬ ∃ situation, realizes situation fiction) :
    (presentsAsEntity act possible ∧ presentsAsEntity act fiction) ∧
    (direct possible ∧ ¬ direct fiction) ∧
    (¬ strictBeingOfReason senses (presentsAsEntity act) possible ∧
      strictBeingOfReason senses (presentsAsEntity act) fiction) := by
  have potential : senses.potentialOnly possible :=
    ⟨(essence possible).mpr couldOccur, fun existsNow => currentlyAbsent ((actuality possible).mp existsNow)⟩
  have merelyThought : strictBeingOfReason senses (presentsAsEntity act) fiction :=
    ⟨thinksFiction, fun real => unrealizable ((essence fiction).mp real)⟩
  obtain ⟨inScope, outside, notMerelyThought⟩ :=
    possible_and_intentional_objects senses (presentsAsEntity act) direct scope potential merelyThought
  exact ⟨⟨thinksPossible, thinksFiction⟩, ⟨inScope, outside⟩, notMerelyThought, merelyThought⟩

/-- XLVII.4 §§12–15, XLVII.7–9, and LIV.6 §§1–8. The relation needs a ground
    appropriate to this specific counterpart. Each argument represents an object under
    the aspect relevant to the comparison, as in XLVII.9 §3. -/
structure Comparison (Topic : Type u) where
  present : Topic → Prop
  sufficientFoundation : Topic → Topic → Prop
  conceivedReference : Topic → Topic → Prop

def Comparison.real {Topic : Type u} (c : Comparison Topic) (subject term : Topic) : Prop :=
  c.present subject ∧ c.present term ∧ subject ≠ term ∧ c.sufficientFoundation subject term

def Comparison.ofReason {Topic : Type u} (c : Comparison Topic) (subject term : Topic) : Prop :=
  c.conceivedReference subject term ∧ ¬ c.real subject term

/-- A subject and its counterpart can both exist while a connection a thinker
    draws between them lacks a sufficient ground. -/
theorem comparison_between_existing_extremes {Topic : Type u} (c : Comparison Topic) {s t : Topic}
    (subject : c.present s) (term : c.present t) (distinct : s ≠ t) (thought : c.conceivedReference s t) :
    c.ofReason s t ↔ ¬ c.sufficientFoundation s t := by
  constructor
  · intro relation foundation
    exact relation.2 ⟨subject, term, distinct, foundation⟩
  · intro missing
    exact ⟨thought, fun relation => missing relation.2.2.2⟩

/-- LIV.2 §§15–17. Knowing that sight is absent need not involve representing
    blindness as a positive feature. Such a representation draws on prior knowledge
    of something real. The priority is explanatory. -/
structure IntentionalActs (Act : Type u) (Object : Type v) where
  realUnderAccount : Object → Prop
  presentsAsBeing : Act → Object → Prop
  grasps : Act → Object → Prop
  priorTo : Act → Act → Prop
  likensTo : Act → Object → Object → Prop
  senseAlone : Act → Prop
  appetiteAsSuch : Act → Prop
  borrowing : ∀ a x, presentsAsBeing a x → ¬ realUnderAccount x →
    ∃ earlier model, priorTo earlier a ∧ grasps earlier model ∧
      realUnderAccount model ∧ likensTo a x model
  sense_limit : ∀ a x model, senseAlone a → ¬ realUnderAccount x → ¬ likensTo a x model
  appetite_limit : ∀ a x, appetiteAsSuch a → ¬ realUnderAccount x → ¬ presentsAsBeing a x

namespace IntentionalActs

variable {Act : Type u} {Object : Type v} (c : IntentionalActs Act Object)

def forms (a : Act) (x : Object) : Prop :=
  c.presentsAsBeing a x ∧ ¬ c.realUnderAccount x

/-- Comparison in the broad sense of §16 can borrow a real model. A narrower
    case occurs when a thinker reflects on a previous judgment as a judgment. -/
def comparative (a : Act) (x : Object) : Prop :=
  ∃ earlier model, c.priorTo earlier a ∧ c.grasps earlier model ∧
    c.realUnderAccount model ∧ c.likensTo a x model

theorem formation_requires_comparison {a : Act} {x : Object} (formed : c.forms a x) :
    c.comparative a x ∧ ¬ c.senseAlone a ∧ ¬ c.appetiteAsSuch a := by
  obtain ⟨earlier, model, prior, grasp, real, likens⟩ := c.borrowing a x formed.1 formed.2
  refine ⟨⟨earlier, model, prior, grasp, real, likens⟩, ?_, ?_⟩
  · exact fun sensory => c.sense_limit a x model sensory formed.2 likens
  · exact fun appetitive => c.appetite_limit a x appetitive formed.2 formed.1

/-- LIV.2 §§18, 23–24. An act of imagination can combine incompatible images. God
    can know the resulting fiction by knowing the creature’s imaginative act. -/
theorem imagined_fiction_known_through_its_act
    (combinesIncompatibleImages participatesInReason : Act → Prop) (knowsAct : Act → Act → Prop)
    (imageProduct : Act → Object → Prop) (recombination divine : Act) (x : Object)
    (composition : combinesIncompatibleImages recombination)
    (image : combinesIncompatibleImages recombination → imageProduct recombination x ∧ participatesInReason recombination)
    (impossibleObject : imageProduct recombination x → ¬ c.realUnderAccount x)
    (comprehension : knowsAct divine recombination)
    (knowsContent : knowsAct divine recombination → imageProduct recombination x → c.grasps divine x)
    (directKnowledge : ¬ c.realUnderAccount x → ¬ c.presentsAsBeing divine x) :
    imageProduct recombination x ∧ participatesInReason recombination ∧ c.grasps divine x ∧ ¬ c.forms divine x := by
  obtain ⟨product, rationalPower⟩ := image composition
  refine ⟨product, rationalPower, knowsContent comprehension product, ?_⟩
  exact fun formed => directKnowledge (impossibleObject product) formed.1

end IntentionalActs

end Suarez.Accidents
