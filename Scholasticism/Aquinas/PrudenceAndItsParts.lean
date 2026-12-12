import Scholasticism.Aquinas.PrudenceInAction

namespace Aquinas.PrudenceAndItsParts


/-- Three meanings of a part of a virtue in the unarticulated question 48. -/
inductive PartKind where
  | integral
  | subjective
  | potential
  deriving DecidableEq

/-- Representatives from the eight conditions, the species, and the
associated habits for counsel and judgment. -/
inductive Part where
  | memory | understanding | teachableness | quickDiscovery | reasoning
  | foresight | circumspection | caution
  | personal | household | political | royal | military
  | soundCounsel | ordinaryJudgment | exceptionalJudgment
  deriving DecidableEq

def kind : Part → PartKind
  | .memory | .understanding | .teachableness | .quickDiscovery | .reasoning
  | .foresight | .circumspection | .caution => .integral
  | .personal | .household | .political | .royal | .military => .subjective
  | .soundCounsel | .ordinaryJudgment | .exceptionalJudgment => .potential

/-- II-II.48.1, co. An integral condition, a species of prudence, and an allied habit bear three distinct relations to the principal virtue. -/
theorem each_sense_of_a_part_has_a_different_kind_of_witness :
    ∀ k : PartKind, ∃ p : Part, kind p = k := by
  intro k
  cases k with
  | integral => exact ⟨.memory, rfl⟩
  | subjective => exact ⟨.household, rfl⟩
  | potential => exact ⟨.soundCounsel, rfl⟩

/-- II-II.48.1, arg. 1. The first objection compares Cicero, Macrobius, and Aristotle and needs the supposition that their enumerations are exhaustive at the same level. -/
theorem different_catalogues_raise_a_problem_if_both_claim_the_same_granularity
    {P : Type}
    (inShort inLong : P → Prop)
    (feature : P)
    (listed : inLong feature)
    (omitted : ¬ inShort feature) :
    ¬ (∀ p, inLong p ↔ inShort p) := fun coincidence => omitted ((coincidence feature).mp listed)

/-- II-II.48.1, arg. 2. The inference against counting a science as a part of prudence works if being a science under the description in use excludes being such a part. -/
theorem the_sciences_objection_requires_an_exclusion_rule
    {D : Type}
    (science part : D → Prop)
    (politics : D)
    (knowledge : science politics)
    (exclusion : ∀ d, part d → ¬ science d) :
    ¬ part politics := fun h => exclusion politics h knowledge

/-- II-II.48.1, arg. 3. The parts-do-not-exceed-the-whole objection uses the wider scope of an unrestricted cognitive capacity. -/
theorem an_unrestricted_capacity_can_reach_beyond_prudential_matters
    {T : Type}
    (inCapacity prudentMatter : T → Prop)
    (speculativeCase : T)
    (cognitive : inCapacity speculativeCase)
    (scope : ¬ prudentMatter speculativeCase) :
    ¬ (∀ t, inCapacity t → prudentMatter t) := fun h => scope (h speculativeCase cognitive)

/-- II-II.48.1, arg. 4. The objector requests another part for use by assuming that every practical act requires a separately named corresponding habit. -/
theorem the_objection_about_use_needs_separate_parts_for_separate_acts
    {A H : Type}
    (practical : A → Prop)
    (serves : H → A → Prop)
    (execution : A)
    (act : practical execution)
    (separateProvision : ∀ a, practical a → ∃ h, serves h a) :
    ∃ h, serves h execution := separateProvision execution act

/-- II-II.48.1, arg. 5. The final objection moves from pertinence to prudence to a proposed gap by requiring every pertinent feature to appear independently. -/
theorem the_objection_about_solicitude_assumes_explicit_membership
    {F : Type}
    (pertinent listed : F → Prop)
    (solicitude : F)
    (concern : pertinent solicitude)
    (omission : ¬ listed solicitude) :
    ¬ (∀ f, pertinent f → listed f) := fun h => omission (h solicitude concern)

/-- II-II.48.1, ad 1. Cicero’s foresight includes caution and circumspection, so a one-to-one comparison between the entries of the catalogues fails. -/
theorem one_broad_heading_can_include_two_distinct_conditions
    {F H : Type}
    (heading : F → H)
    (caution circumspection : F)
    (foresight : H)
    (distinct : caution ≠ circumspection)
    (first : heading caution = foresight)
    (second : heading circumspection = foresight) :
    ¬ (∀ x y, heading x = heading y → x = y) := fun h => distinct (h caution circumspection (first.trans second.symm))

/-- II-II.48.1, ad 2. Household and civic governance can be considered as forms of practical direction even though the same terms can name sciences. -/
theorem an_art_of_governing_and_a_science_can_share_a_name
    {D N : Type}
    (nameOf : D → N)
    (directsAction : D → Prop)
    (practice speculativeStudy : D)
    (name : nameOf practice = nameOf speculativeStudy)
    (direction : directsAction practice)
    (asTheory : ¬ directsAction speculativeStudy) :
    practice ≠ speculativeStudy ∧ nameOf practice = nameOf speculativeStudy := ⟨fun h => asTheory (h ▸ direction), name⟩

/-- II-II.48.1, ad 3. The use of memory or reasoning directed to prudential matter can fall inside the field of prudence even when the unrestricted capacity exceeds it. -/
theorem restriction_of_a_general_capacity_restores_the_prudential_scope
    {T : Type}
    (cognitive practical : T → Prop)
    (speculation : T)
    (beyond : cognitive speculation)
    (scope : ¬ practical speculation) :
    (∀ t, cognitive t ∧ practical t → practical t) ∧ ¬ (∀ t, cognitive t → practical t) := ⟨fun _ h => h.2, fun h => scope (h speculation beyond)⟩

/-- II-II.48.1, ad 4. Aquinas answers the demand for another habit by tracing use to an already properly directed command and the obedience of the powers that execute it. -/
theorem execution_can_follow_command_through_the_obedience_of_subordinate_powers
    {A : Type}
    (rightlyCommanded obeyed rightlyUsed : A → Prop)
    (act : A)
    (direction : rightlyCommanded act)
    (powers : ∀ a, rightlyCommanded a → obeyed a)
    (execution : ∀ a, rightlyCommanded a → obeyed a → rightlyUsed a) :
    rightlyUsed act := execution act direction (powers act direction)

/-- II-II.48.1, ad 5. The scope of foresight can cover solicitude through inclusion even when the catalogue has no separately named heading for it. -/
theorem an_included_feature_needs_no_second_heading_to_be_covered
    {F : Type}
    (includedInForesight namedIndependently covered : F → Prop)
    (solicitude : F)
    (inclusion : includedInForesight solicitude)
    (noOwnHeading : ¬ namedIndependently solicitude)
    (catalogue : ∀ f, includedInForesight f → covered f) :
    covered solicitude ∧ ¬ namedIndependently solicitude := ⟨catalogue solicitude inclusion, noOwnHeading⟩

end Aquinas.PrudenceAndItsParts
