import Scholasticism.Lombard.AdorationAndNaturalSonshipArguments
import Scholasticism.Aquinas.AdoptionAndPredestination

namespace Aquinas.AdoptionAndTheNaturalSon

/-- III.23.1 arg. 1 and ad 1. The objection changes the respect in which the recipient must be a stranger. A relation to the creator in natural gifts coexists with lacking a title to glory by nature. -/
theorem a_creator_can_give_an_heir_a_good_outside_the_reach_of_the_heirs_nature {Good Person : Type}
    (heir : Person)
    (natureGift graceGift : Good)
    (fromCreator dueByNature admitted : Person → Good → Prop)
    (creation : fromCreator heir natureGift)
    (naturalTitle : dueByNature heir natureGift)
    (beyond : ¬ dueByNature heir graceGift)
    (gift : admitted heir graceGift) :
    natureGift ≠ graceGift ∧ (fromCreator heir natureGift ∧ admitted heir graceGift) ∧ ¬ (∀ g, admitted heir g → dueByNature heir g) := by
  exact ⟨fun e => beyond (e ▸ naturalTitle), ⟨creation, gift⟩, fun all => beyond (all _ gift)⟩

/-- III.23.1 arg. 2 and ad 2. The natural Son is the exemplar in Romans 8. The adoption of another communicates a likeness while leaving natural sonship in place. -/
theorem communication_of_a_perfection_does_not_require_a_deficiency_in_the_giver {Person : Type}
    (son recipient : Person)
    (natural adopted : Person → Prop)
    (likeSon : Person → Person → Prop)
    (byNature : natural son)
    (byGift : adopted recipient)
    (pattern : ∀ x, adopted x → likeSon x son)
    (participation : ∀ x, adopted x → ¬ natural x) :
    likeSon recipient son ∧ son ≠ recipient ∧ ¬ ((∃ x, adopted x) → ¬ ∃ x, natural x) := by
  exact ⟨pattern _ byGift, fun e => participation _ byGift (e ▸ byNature),
    fun h => h ⟨_, byGift⟩ ⟨_, byNature⟩⟩

/-- III.23.1 arg. 3 and ad 3. Temporal succession is necessary for the bodily inheritance as Aquinas construes it. The spiritual good is possessed whole by several without subtraction or the death of the Father. -/
theorem a_shared_spiritual_inheritance_can_be_received_while_the_giver_lives {Good Person : Type}
    (father first second : Person)
    (gift : Good)
    (enjoysWhole : Person → Good → Prop)
    (alive : Person → Prop)
    (living : alive father)
    (retains : enjoysWhole father gift)
    (firstHeir : enjoysWhole first gift)
    (secondHeir : enjoysWhole second gift)
    (separate : first ≠ second) :
    (∃ x y, x ≠ y ∧ enjoysWhole x gift ∧ enjoysWhole y gift) ∧ ¬ (enjoysWhole first gift → ¬ enjoysWhole father gift) ∧ ¬ (enjoysWhole second gift → ¬ alive father) := by
  exact ⟨⟨first, second, separate, firstHeir, secondHeir⟩, fun h => h firstHeir retains, fun h => h secondHeir living⟩

/-- III.23.1 ad 3. In the alternative gloss on Romans 8, the passing concerns a presence by faith. The beginning of presence by vision leaves the giver living at both times. -/
theorem the_gloss_changes_the_mode_of_presence_when_faith_gives_way_to_vision {Time : Type}
    (before after : Time)
    (lives byFaith byVision : Time → Prop)
    (ever : ∀ t, lives t)
    (faith : byFaith before)
    (sight : byVision after)
    (modes : ∀ t, byVision t → ¬ byFaith t) :
    before ≠ after ∧ ¬ byFaith after ∧ lives after ∧ ¬ (∀ t, ¬ byFaith t → ¬ lives t) := by
  have passed := modes _ sight
  exact ⟨fun e => passed (e ▸ faith), passed, ever _, fun all => all _ passed (ever _)⟩

/-- III.23.1 s.c. and co. Ephesians supplies the existence of those predestined to adoption. The efficacy premise and the earlier result about fitness yield a graced and fit heir. -/
theorem predestination_to_adoption_has_an_heir_when_the_decree_is_effective {Person : Type}
    (ordained graced adopted fit heir : Person → Prop)
    (recipient : Person)
    (ephesians : ordained recipient)
    (efficacy : ∀ x, ordained x → graced x)
    (participation : ∀ x, graced x → adopted x)
    (inheritance : ∀ x, adopted x → heir x)
    (enabling : ∀ x, graced x → fit x) :
    ∃ x, ordained x ∧ adopted x ∧ fit x ∧ heir x := by
  obtain ⟨son, prepared, receives⟩ := Aquinas.AdoptionAndPredestination.grace_makes_the_adopted_recipient_fit_for_the_inheritance recipient graced adopted fit heir (efficacy _ ephesians) participation inheritance enabling
  exact ⟨_, ephesians, son, prepared, receives⟩

/-- III.23.2 arg. 1, s.c., co. and ad 1. The passage from one divine nature to one power and operation supplies the premise missing in the comparison with distinct human parents. -/
theorem a_shared_numerical_nature_can_ground_one_exterior_work_without_transmitting_personal_generation {Effect Nature Person Power : Type}
    (father son spirit : Person)
    (adoption : Effect)
    (nature : Person → Nature)
    (power : Nature → Power)
    (works : Power → Effect → Prop)
    (generates : Person → Prop)
    (one : nature father = nature son)
    (same : nature father = nature spirit)
    (external : works (power (nature father)) adoption)
    (personal : generates father)
    (other : ¬ generates son) :
    (works (power (nature father)) adoption ∧ works (power (nature son)) adoption ∧ works (power (nature spirit)) adoption) ∧ father ≠ son := by
  apply Aquinas.AdoptionAndPredestination.adoption_as_a_created_effect_is_common_to_the_three father son spirit adoption (fun p => works (power (nature p))) generates
  · rw [one]
  · rw [same]
  · exact external
  · exact personal
  · exact other

/-- III.23.2 arg. 2 and ad 2. John 20 gives one Father under two descriptions. The one who begets Christ is also a source of adoption, and a different person can cooperate in adoption without begetting him. -/
theorem sharing_a_father_with_christ_leaves_his_natural_generation_personal {Person : Type}
    (father son spirit disciple : Person)
    (begets adopts : Person → Person → Prop)
    (natural : begets father son)
    (commonFather : adopts father disciple)
    (commonWork : adopts spirit disciple)
    (personal : ¬ begets spirit son) :
    (begets father son ∧ adopts father disciple) ∧ ¬ (∀ p, adopts p disciple → begets p son) ∧ father ≠ spirit := by
  exact ⟨⟨natural, commonFather⟩, fun h => personal (h _ commonWork), fun h => personal (h ▸ natural)⟩

/-- III.23.2 arg. 3 and ad 3. Galatians 4 names the missions. The Father as author, Son as exemplar and Spirit imprinting the likeness are three appropriations of the same external benefit. -/
theorem appropriating_source_exemplar_and_impression_preserves_the_common_effect {Effect Person : Type}
    (father son spirit : Person)
    (benefit : Effect)
    (works author exemplar imprints : Person → Effect → Prop)
    (common : ∀ p, (p = father ∨ p = son ∨ p = spirit) → works p benefit)
    (origin : author father benefit)
    (image : exemplar son benefit)
    (impression : imprints spirit benefit)
    (distinct : father ≠ son) :
    (author father benefit ∧ exemplar son benefit ∧ imprints spirit benefit) ∧ works son benefit ∧ works spirit benefit ∧ ¬ (∀ p, works p benefit → p = father) := by
  exact ⟨⟨origin, image, impression⟩, common _ (Or.inr (Or.inl rfl)), common _ (Or.inr (Or.inr rfl)), fun h => distinct (h _ (common _ (Or.inr (Or.inl rfl)))).symm⟩

/-- III.23.2 co. John 1 calls the benefit a making and James 1 calls it a begetting by the word of truth. The senses of generation can be separated in the same recipient. -/
theorem gracious_regeneration_can_be_called_birth_without_being_natural_generation {Person : Type}
    (word child : Person)
    (naturalSon madeSon regenerated calledBegotten : Person → Prop)
    (creed : naturalSon word)
    (unmade : ¬ madeSon word)
    (john : madeSon child)
    (james : regenerated child)
    (analogy : ∀ x, regenerated x → calledBegotten x)
    (distinction : ∀ x, madeSon x → ¬ naturalSon x) :
    naturalSon word ∧ word ≠ child ∧ calledBegotten child ∧ ¬ naturalSon child ∧ ¬ (∀ x, calledBegotten x → naturalSon x) := by
  have named := analogy _ james
  have apart := distinction _ john
  exact ⟨creed, fun e => unmade (e ▸ john), named, apart, fun h => apart (h _ named)⟩

/-- III.23.3 arg. 1, s.c., co. and ad 1. The building takes the form of the design, the pupil shares intellectual knowledge, and charity adds union. These examples distinguish each successive level. -/
theorem formal_intellectual_and_charitable_likeness_can_be_strictly_nested {Creature : Type}
    (house pupil child : Creature)
    (formal rational charity adopted heir : Creature → Prop)
    (houseForm : formal house)
    (material : ¬ rational house)
    (pupilMind : rational pupil)
    (noUnion : ¬ charity pupil)
    (gift : adopted child)
    (formRule : ∀ x, rational x → formal x)
    (adoption : ∀ x, adopted x ↔ rational x ∧ charity x)
    (inheritance : ∀ x, adopted x → heir x) :
    (formal house ∧ ¬ rational house) ∧ (formal pupil ∧ rational pupil ∧ ¬ adopted pupil) ∧ (formal child ∧ rational child ∧ charity child ∧ heir child) := by
  obtain ⟨_, seen, outside⟩ := Aquinas.AdoptionAndPredestination.the_charity_of_adoption_exceeds_natural_intellectual_likeness adopted charity rational formal pupil adoption formRule pupilMind noUnion
  obtain ⟨mind, love⟩ := (adoption _).mp gift
  exact ⟨⟨houseForm, material⟩, ⟨seen, pupilMind, outside⟩, ⟨formRule _ mind, mind, love, inheritance _ gift⟩⟩

/-- III.23.3 arg. 2 and ad 2. Job’s sons of God are angels. Earlier reception is compatible with later reception by a human. Priority in time therefore fails as a test for exclusive eligibility. -/
theorem priority_in_receiving_adoption_does_not_restrict_adoptive_filiation_to_angels {Creature : Type}
    (angel human : Creature)
    (whenGiven : Creature → Nat)
    (receives : Creature → Prop)
    (first : whenGiven angel < whenGiven human)
    (angelic : receives angel)
    (later : receives human) :
    receives angel ∧ receives human ∧ angel ≠ human ∧ ¬ (∀ x, receives x → x = angel) := by
  have apart : angel ≠ human := fun e => (Nat.lt_irrefl _ (e ▸ first))
  exact ⟨angelic, later, apart, fun h => apart (h _ later).symm⟩

/-- III.23.3 arg. 3 and ad 3. Adoption can belong only to rational creatures without being possessed by every rational creature. The universal predicate is capacity. -/
theorem universal_capacity_of_rational_creatures_and_partial_reception_of_grace_are_consistent {Creature : Type}
    (someHeir another : Creature)
    (rational capable receives : Creature → Prop)
    (scope : ∀ x, rational x ↔ capable x)
    (qualification : ∀ x, receives x → capable x)
    (one : receives someHeir)
    (mind : rational another)
    (lack : ¬ receives another) :
    (∀ x, receives x → rational x) ∧ capable another ∧ someHeir ≠ another ∧ ¬ (∀ x, rational x → receives x) := by
  exact ⟨fun x h => (scope _).mpr (qualification _ h), (scope _).mp mind,
    fun h => lack (h ▸ one), fun h => lack (h _ mind)⟩

/-- III.23.4 arg. 1, s.c., co. and ad 1. Hilary’s language about flesh is read of union. In Ambrose and 1 John the Son is personally a natural son. Distinguish the assumed nature from its bearer. -/
theorem predicating_a_union_of_the_human_nature_does_not_supply_a_second_filial_subject {Nature Person : Type}
    (word man : Person)
    (flesh : Nature)
    (bearer : Nature → Person)
    (united : Nature → Prop)
    (natural participated adopted : Person → Prop)
    (personalUnion : word = man)
    (subject : bearer flesh = man)
    (assumed : united flesh)
    (sonship : natural word)
    (proper : ∀ p, natural p → ¬ participated p)
    (likeness : ∀ p, adopted p → participated p) :
    united flesh ∧ natural (bearer flesh) ∧ ¬ adopted (bearer flesh) ∧ ¬ (∀ n, united n → adopted (bearer n)) := by
  obtain ⟨byNature, noAdoption⟩ := Aquinas.AdoptionAndPredestination.one_natural_son_cannot_be_adopted_under_another_designation word man natural participated adopted personalUnion sonship proper likeness
  have no : ¬ adopted (bearer flesh) := subject ▸ noAdoption
  exact ⟨assumed, subject ▸ byNature, no, fun all => no (all _ assumed)⟩

/-- III.23.4 arg. 2 and ad 2. Augustine identifies the gratuitous initiative.
    An effect distinguishing adoption from union cannot be recovered from the
    common source alone. Lombard III.10 excludes a passage from non-son to
    son in Christ, while grace is present in his humanity. -/
theorem one_gratuitous_principle_can_yield_union_in_christ_and_adoption_in_another
    {Time Gift Cause : Type} (sonAt : Time → Prop) (unionGift baptismalGift : Gift)
    (source : Gift → Cause) (makesAdoptive earnedBefore : Gift → Prop)
    (graceOfUnion habitualGrace : Prop) (alwaysSon : ∀ t, sonAt t)
    (adoptionChange : makesAdoptive unionGift → ∃ t, ¬ sonAt t)
    (union : graceOfUnion) (fullness : habitualGrace) (disciple : makesAdoptive baptismalGift)
    (oneInitiative : source unionGift = source baptismalGift)
    (gratuitous : ¬ earnedBefore unionGift ∧ ¬ earnedBefore baptismalGift) :
    (graceOfUnion ∧ habitualGrace ∧ ¬ makesAdoptive unionGift) ∧
    (makesAdoptive baptismalGift ∧ ¬ earnedBefore unionGift ∧ ¬ earnedBefore baptismalGift) ∧
    ¬ ∃ kindBySource : Cause → Prop, ∀ g, makesAdoptive g ↔ kindBySource (source g) := by
  obtain ⟨grace, excludes, _⟩ :=
    Lombard.perpetual_sonship_excludes_adoption_without_excluding_the_grace_of_union
      sonAt (makesAdoptive unionGift) graceOfUnion alwaysSon adoptionChange union
  refine ⟨⟨grace, fullness, excludes⟩, ⟨disciple, gratuitous⟩, ?_⟩
  rintro ⟨kindBySource, criterion⟩
  have atDisciple := (criterion baptismalGift).mp disciple
  have atUnion : kindBySource (source unionGift) := oneInitiative ▸ atDisciple
  exact excludes ((criterion unionGift).mpr atUnion)

/-- III.23.4 arg. 3 and ad 3. A comparison of dignity does not license inferring a participated personal relation from service attributed by reason of an assumed nature. -/
theorem service_according_to_a_nature_leaves_sonship_predicated_of_the_person {Nature Person : Type}
    (flesh : Nature)
    (bearer : Nature → Person)
    (serves : Nature → Prop)
    (natural participated adopted : Person → Prop)
    (service : serves flesh)
    (son : natural (bearer flesh))
    (proper : ∀ p, natural p → ¬ participated p)
    (likeness : ∀ p, adopted p → participated p) :
    serves flesh ∧ ¬ adopted (bearer flesh) ∧ ¬ (∀ n, serves n → adopted (bearer n)) := by
  have no : ¬ adopted (bearer flesh) := fun h => proper _ son (likeness _ h)
  exact ⟨service, no, fun h => no (h _ service)⟩

/-- III.23.4 co. Aquinas specifies which inference would fail under the rejected two-subject account. A two-element model tests that exact premise. -/
theorem allowing_a_second_subject_removes_the_inference_from_the_words_natural_sonship :
    ∃ (natural adopted : Bool → Prop), natural true ∧ ¬ adopted true ∧ adopted false ∧ (∀ x, natural x → ¬ adopted x) := by
  refine ⟨fun x => x = true, fun x => x = false, rfl, Bool.noConfusion, rfl, ?_⟩
  intro x h
  cases h
  decide

/-- III.23.1 co. The divine wealth and the inheritance have one object of
    fruition. Distinct subjects need not thereby exercise one numerically
    identical act. The premise permitting participation comes from goodness. -/
theorem sharing_the_object_of_fruition_need_not_identify_the_acts_of_enjoyment
    {Person Act Good : Type} (giver recipient : Person) (own shared : Act)
    (subject : Act → Person) (objectOf : Act → Good) (god : Good)
    (admits : Person → Good → Prop) (enjoys : Act → Prop)
    (distinct : giver ≠ recipient) (divineAct : subject own = giver)
    (createdAct : subject shared = recipient) (divineObject : objectOf own = god)
    (gift : admits recipient god) (participation : ∀ g, admits recipient g → objectOf shared = g ∧ enjoys shared)
    (beatitude : enjoys own) :
    (enjoys own ∧ enjoys shared ∧ objectOf own = objectOf shared) ∧ own ≠ shared := by
  obtain ⟨sameGood, fruit⟩ := participation _ gift
  exact ⟨⟨beatitude, fruit, divineObject.trans sameGood.symm⟩, fun eq =>
    distinct (divineAct.symm.trans ((congrArg subject eq).trans createdAct))⟩

end Aquinas.AdoptionAndTheNaturalSon
