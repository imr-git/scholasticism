import Scholasticism.Aquinas.MoralFruits

namespace Aquinas.TheTwelveFruitsAndTheMeasuresOfTheHarvest

/-- I-II.70.3 arg. 1 and ad 1. Distinct virtues can effect the removal of sin and serve one end of sanctification without collapsing into one kind. -/
theorem one_sanctifying_end_can_be_common_to_distinct_kinds_of_operation
    {A K E : Type} (kind : A → K) (aim : A → E) (virtue removesSin : A → Prop)
    (a b : A) (endGood : E) (works : virtue a ∧ virtue b) (forms : kind a ≠ kind b)
    (heals : ∀ x, virtue x → removesSin x) (common : ∀ x, virtue x → aim x = endGood) :
    (removesSin a ∧ removesSin b) ∧ aim a = aim b ∧
    ¬ (∀ x y, aim x = aim y → kind x = kind y) := by
  have same := (common a works.1).trans (common b works.2).symm
  exact ⟨⟨heals _ works.1, heals _ works.2⟩, same, fun all => forms (all a b same)⟩

/-- I-II.70.3 arg. 2 and ad 2. The parable's yields can vary independently of the species of the act. -/
theorem thirty_sixty_and_a_hundred_can_measure_three_grades_of_one_virtue
    {A K : Type} (kind : A → K) (yieldOf : A → Nat) (married widowed virgin : A)
    (continence : kind married = kind widowed ∧ kind widowed = kind virgin)
    (reading : yieldOf married = 30 ∧ yieldOf widowed = 60 ∧ yieldOf virgin = 100) :
    (kind married = kind virgin ∧ yieldOf married < yieldOf widowed ∧ yieldOf widowed < yieldOf virgin) ∧
    ¬ (∀ x y, kind x = kind y → yieldOf x = yieldOf y) := by
  obtain ⟨hm, hw, hv⟩ := reading
  refine ⟨⟨continence.1.trans continence.2, by omega, by omega⟩, ?_⟩
  intro h
  have bad := h married widowed continence.1
  omega

/-- I-II.70.3 co. The presence of the beloved grounds joy. Undisturbed enjoyment and the settling of desire supply distinct conditions of perfected joy. -/
theorem charity_leads_to_joy_and_peace_requires_two_kinds_of_rest
    {A : Type} (charity present joy externalRest desireRest perfect : A → Prop)
    (h : A) (love : charity h) (abides : ∀ x, charity x → present x)
    (unionJoy : ∀ x, charity x → present x → joy x)
    (peace : ∀ x, perfect x ↔ joy x ∧ externalRest x ∧ desireRest x) :
    joy h ∧ ((externalRest h ∧ desireRest h) ↔ perfect h) ∧
    (¬ desireRest h → ¬ perfect h) := by
  have j := unionJoy h love (abides h love)
  exact ⟨j, ⟨fun rest => (peace h).mpr ⟨j,rest⟩, fun full => ((peace h).mp full).2⟩,
    fun restless full => restless ((peace h).mp full).2.2⟩

/-- I-II.70.3 co., arg. 3 and ad 3. Threat and the absence of a hoped-for good need not displace the delight of remaining inwardly steady. -/
theorem patience_in_adversity_and_long_suffering_in_delay_preserve_another_ground_of_delight
    {A : Type} (threat delay grieving steady joyInSteadiness : A → Prop) (p q : A)
    (patient : threat p ∧ grieving p ∧ steady p) (waiting : delay q ∧ steady q)
    (delight : ∀ x, steady x → joyInSteadiness x) :
    (threat p ∧ joyInSteadiness p) ∧ (delay q ∧ joyInSteadiness q) ∧
    ¬ (∀ x, grieving x → ¬ joyInSteadiness x) := by
  have jp := delight p patient.2.2
  exact ⟨⟨patient.1, jp⟩, ⟨waiting.1, delight q waiting.2⟩, fun all => all p patient.2.1 jp⟩

/-- I-II.70.3 co. Distinguish wanting and doing good, then distinguish restraining anger from the separate requirement of honesty. -/
theorem intending_kindness_doing_it_and_refraining_from_fraud_are_separable : ∃ (wills performs angryInjury fraud : Bool → Prop),
    (∀ x, performs x → wills x) ∧ (wills false ∧ ¬ performs false) ∧
    (¬ angryInjury false ∧ fraud false) ∧ (performs true ∧ ¬ fraud true) := by
  exact ⟨fun _ => True, fun x => x = true, fun _ => False, fun x => x = false,
    fun _ _ => True.intro, ⟨True.intro, by decide⟩, ⟨id, rfl⟩, rfl, by decide⟩

/-- I-II.70.3 co. Fidelity excludes dishonest dealing with the neighbor. Assent orders the intellect to God and so orders what is subject to it. -/
theorem the_two_senses_of_faith_have_distinct_objects_and_a_shared_place_among_the_fruits
    {A : Type} (pledge submits neighbor upward fraud whole : A → Prop) (w b : A)
    (keeping : pledge w) (believing : submits b)
    (horizontal : ∀ x, pledge x → neighbor x) (vertical : ∀ x, submits x → upward x)
    (honesty : ∀ x, pledge x → ¬ fraud x) (order : ∀ x, upward x → whole x) :
    (neighbor w ∧ ¬ fraud w) ∧ (upward b ∧ whole b) := by
  have h := MoralFruits.fidelity_and_faith_order_different_relations
    pledge submits neighbor upward w b keeping believing horizontal vertical
  exact ⟨⟨h.1, honesty w keeping⟩, h.2, order b h.2⟩

/-- I-II.70.3 co. Aquinas's second distinction of continence and chastity concerns the experience of desire and the response to it. -/
theorem resisting_desire_differs_from_its_absence_while_both_can_exclude_yielding
    {A : Type} (desire yields : A → Prop) (continent chaste : A)
    (struggles : desire continent ∧ ¬ yields continent)
    (settled : ¬ desire chaste ∧ ¬ yields chaste) :
    continent ≠ chaste ∧ (¬ yields continent ∧ ¬ yields chaste) ∧
    ¬ (∀ x, ¬ yields x → ¬ desire x) := by
  exact ⟨fun eq => settled.1 (eq ▸ struggles.1), ⟨struggles.2, settled.2⟩,
    fun all => all continent struggles.2 struggles.1⟩

/-- I-II.70.3 arg. 3 and ad 3. Foundational priority is compatible with actual certainty of assent, which supplies a qualified completion and delight. -/
theorem faith_as_a_foundation_can_complete_assent_to_what_is_unseen
    {A : Type} (first certain complete joy : A → Prop) (assent : A)
    (faith : first assent ∧ certain assent) (rest : ∀ x, certain x → complete x ∧ joy x) :
    (first assent ∧ complete assent ∧ joy assent) ∧ ¬ (∀ x, first x → ¬ complete x) := by
  have h := rest assent faith.2
  exact ⟨⟨faith.1,h⟩, fun all => all assent faith.1 h.1⟩

/-- I-II.70.3 s.c. and ad 4. An omitted act of wisdom can exemplify a listed mode. Reduction to a mode preserves illustrative coverage while leaving the enumeration open. -/
theorem coverage_by_a_named_mode_does_not_require_naming_each_act
    {A M : Type} (acts listed : A → Prop) (mode : A → M) (wisdom : A)
    (omits : acts wisdom ∧ ¬ listed wisdom)
    (covers : ∀ x, acts x → ∃ y, listed y ∧ mode x = mode y) :
    (∃ y, listed y ∧ wisdom ≠ y ∧ mode wisdom = mode y) ∧
    ¬ (∀ x, acts x → listed x) := by
  obtain ⟨y, named, eq⟩ := covers wisdom omits.1
  exact ⟨⟨y, named, fun h => omits.2 (h.symm ▸ named), eq⟩, fun all => omits.2 (all wisdom omits.1)⟩

/-- The fruit names follow the Latin spellings of the two witnesses. -/
inductive LatinFruit where
  | caritas | gaudium | pax | patientia | benignitas | bonitas | longanimitas
  | mansuetudo | fides | modestia | continentia | castitas
  deriving DecidableEq

open LatinFruit

def clementineGalatians : List LatinFruit :=
  [caritas, gaudium, pax, patientia, benignitas, bonitas, longanimitas,
   mansuetudo, fides, modestia, continentia, castitas]

def augustineOnGalatians : List LatinFruit :=
  [caritas, gaudium, pax, longanimitas, benignitas, bonitas, fides, mansuetudo, continentia]

/-- I-II.70.3 co. and ad 4. The Latin lists in Galatians and Augustine's exposition differ in size, membership and the order of faith and meekness. -/
theorem augustines_latin_list_and_the_clementine_list_differ_in_membership_and_order :
    clementineGalatians.length = 12 ∧ augustineOnGalatians.length = 9 ∧
    (modestia ∈ clementineGalatians ∧ modestia ∉ augustineOnGalatians) ∧
    (clementineGalatians.get? 7 = some mansuetudo ∧ clementineGalatians.get? 8 = some fides) ∧
    (augustineOnGalatians.get? 6 = some fides ∧ augustineOnGalatians.get? 7 = some mansuetudo) := by decide

end Aquinas.TheTwelveFruitsAndTheMeasuresOfTheHarvest
