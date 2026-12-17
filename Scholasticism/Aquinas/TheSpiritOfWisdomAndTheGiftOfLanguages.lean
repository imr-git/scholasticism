import Scholasticism.Aquinas.MoralHabitCauses
import Scholasticism.Aquinas.WorldGovernance
import Scholasticism.Aquinas.SpeechAcrossLanguages
import Scholasticism.Aquinas.RelevantQualificationsAndStewardshipOfOfficeDisputed

namespace Aquinas.TheSpiritOfWisdomAndTheGiftOfLanguages

/-- I–II.51.4 uses Sirach 15 as a positive witness. The identification
of received wisdom and understanding as habits is a further premise
of the contrary authority. The witness yields an existential conclusion. -/
theorem the_scriptural_gift_of_wisdom_and_understanding_supplies_a_recipient_of_an_infused_habit
    {P G : Type} (bestows infused : P → G → Prop) (habit : G → Prop)
    (person : P) (wisdom understanding : G)
    (text : bestows person wisdom ∧ bestows person understanding)
    (kind : habit wisdom ∧ habit understanding)
    (given : ∀ p g, bestows p g → habit g → infused p g) :
    infused person wisdom ∧ infused person understanding ∧ ∃ p g, habit g ∧ infused p g := by
  have w := given person wisdom text.1 kind.1
  have u := given person understanding text.2 kind.2
  exact ⟨w, u, ⟨person, wisdom, kind.1, w⟩⟩

/-- A good that exceeds natural capacity requires a proportionate
disposition. The conclusion applies to habits disposing to that end.
It supplies a necessary supernatural origin for those habits. -/
theorem a_habit_proportioned_to_supernatural_beatitude_cannot_be_explained_by_ordinary_practice_alone
    {H E : Type} (disposesTo : H → E → Prop) (beyond : E → Prop)
    (exceeds infused byPracticeAlone : H → Prop) (h : H) (endGood : E)
    (orientation : disposesTo h endGood) (highEnd : beyond endGood)
    (proportion : ∀ x e, disposesTo x e → beyond e → exceeds x)
    (origin : ∀ x, exceeds x → infused x) (limit : ∀ x, byPracticeAlone x → ¬ exceeds x) :
    infused h ∧ ¬ byPracticeAlone h := by
  have gift := MoralHabitCauses.supernatural_end_requires_infused_habits
    disposesTo beyond exceeds infused h endGood orientation highEnd proportion origin
  exact ⟨gift, fun p => limit h p (proportion h endGood orientation highEnd)⟩

/-- An effect of a normally teachable kind can occur outside its usual
route. I.105.6 places the event within the order of the first cause. The
distinction between kind and event prevents a collapse of the two reasons
for infusion in this article. -/
theorem a_normally_teachable_kind_of_knowledge_can_be_given_without_its_usual_teaching
    {E K : Type} (kind : E → K) (learnable : K → Prop) (usual given inOrder : E → Prop)
    (lesson gift : E) (shared : kind lesson = kind gift) (teachable : learnable (kind lesson))
    (ordinary : usual lesson) (extraordinary : ¬ usual gift) (direct : given gift)
    (ordering : ∀ e, given e → inOrder e) :
    learnable (kind gift) ∧ inOrder gift ∧ lesson ≠ gift ∧ ¬ (∀ e, learnable (kind e) → usual e) := by
  have fromGod := Prima.an_effect_can_exceed_the_order_of_secondary_causes E gift usual given inOrder
    extraordinary direct ordering
  have naturalKind := shared ▸ teachable
  exact ⟨naturalKind, fromGod.2, fun eq => fromGod.1 (eq ▸ ordinary), fun h => fromGod.1 (h gift naturalKind)⟩

/-- A debt gives a claimant a different title from a gratuitous gift.
The actual distribution in accordance with wisdom need not give all persons
the same particular gift, even with the same divine nature as source. -/
theorem a_gratuitous_gift_to_one_person_does_not_create_a_claim_to_it_in_every_person
    {P G : Type} (gratuitous alreadyOwed settlesDebt : G → Prop) (receives : P → G → Prop)
    (gift : G) (first second : P) (free : gratuitous gift) (offered : receives first gift)
    (different : ¬ receives second gift) (freedom : ∀ g, gratuitous g → ¬ alreadyOwed g)
    (justice : ∀ g, settlesDebt g → alreadyOwed g) :
    ¬ settlesDebt gift ∧ first ≠ second ∧ ¬ (∀ p, receives p gift) := by
  have freeTitle := RelevantQualificationsAndStewardshipOfOfficeDisputed.a_gratuitous_divine_gift_and_an_amount_owed_in_justice_have_different_conditions_of_claim
    gratuitous alreadyOwed settlesDebt gift free freedom justice
  exact ⟨freeTitle.2, fun eq => different (eq ▸ offered), fun h => different (h second)⟩

/-- The objection equates preserving a nature with using only what its
powers can themselves produce. A received perfection can be fitting to
the subject while lying beyond its unaided power of production. -/
theorem preserving_the_recipient_does_not_require_that_its_own_power_produce_every_perfection
    {G : Type} (received fitting naturallyProductive : G → Prop) (gift : G)
    (receive : received gift) (preservation : ∀ g, received g → fitting g) (beyondPower : ¬ naturallyProductive gift) :
    fitting gift ∧ ¬ (∀ g, fitting g → naturallyProductive g) ∧ ¬ (∀ g, received g → naturallyProductive g) := by
  have fits := preservation gift receive
  exact ⟨fits, fun h => beyondPower (h gift fits), fun h => beyondPower (h gift receive)⟩

/-- In the missionary case the effective gift allows communication with
the hearers. Acts 2 reports hearers recognizing their own languages. The
universal commission and its effective provision are independent premises
in II–II.176.1. The proof does not infer every language from a finite list. -/
theorem provision_for_each_hearers_language_can_make_a_universal_teaching_mission_effective
    {N L : Type} (understands speaks : N → L → Prop) (accessible studiedFor : N → Prop) (witness : N)
    (communication : ∀ n, ∃ l, speaks n l ∧ understands n l)
    (accessRule : ∀ n l, speaks n l → understands n l → accessible n) (unstudied : ¬ studiedFor witness) :
    (∀ n, accessible n) ∧ ¬ (∀ n, accessible n → studiedFor n) := by
  have reach := SpeechAcrossLanguages.a_universal_teaching_mission_requires_a_means_of_reaching_each_hearer
    understands speaks accessible communication accessRule
  exact ⟨reach, fun h => unstudied (h witness (reach witness))⟩

/-- Repeated acts from an existing habit can confirm that very habit.
If the prior disposition persists and a subject cannot have two distinct
habits of this same specific kind in the relevant respect, a second token
cannot be introduced by describing the confirmation as another effect. -/
theorem strengthening_one_retained_habit_does_not_generate_a_second_habit_of_the_same_species
    {H K : Type} (species : H → K) (before after : H → Prop) (initial final : H → Nat) (h : H)
    (already : before h) (retention : ∀ x, before x → after x) (stronger : initial h < final h)
    (unique : ∀ x y, after x → after y → species x = species y → x = y) :
    after h ∧ initial h < final h ∧ ¬ ∃ other, after other ∧ species other = species h ∧ other ≠ h := by
  have remains := retention h already
  exact ⟨remains, stronger, fun ⟨x, now, same, different⟩ => different (unique x h now remains same)⟩

/-- Cajetan's geometry example distinguishes the route of acquisition from
the specific content. The same geometrical knowledge in different pupils
is consistent with one learning by study and the other receiving it. -/
theorem geometrical_knowledge_can_have_the_same_specific_kind_under_different_origins :
    ∃ subject : Bool → Bool, ∃ species : Bool → Unit, ∃ byStudy : Bool → Prop,
      subject true ≠ subject false ∧ species true = species false ∧ byStudy true ∧ ¬ byStudy false := by
  exact ⟨id, fun _ => (), fun x => x = true, Bool.noConfusion, rfl, rfl, Bool.noConfusion⟩

end Aquinas.TheSpiritOfWisdomAndTheGiftOfLanguages

