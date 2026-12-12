import Scholasticism.Aquinas.MoralSinSpecies

namespace Aquinas.TheThreeOrdersTheBoundedJudgmentAndTheSourcesOfRepair

/-- I-II.72.4 co. and ad 2. Each relevant debt belongs to exactly one of the three differences when the orders are nested. Each of the three is inhabited under the additional examples in the response. -/
theorem three_nested_orders_admit_exclusive_classes_by_the_respect_of_the_debt
    {A : Type} (divine rational social : A → Prop) (worship personal neighbor : A)
    (withinReason : ∀ a, social a → rational a) (withinDivine : ∀ a, rational a → divine a)
    (special : divine worship ∧ ¬ rational worship)
    (privateDuty : rational personal ∧ ¬ social personal) (debt : social neighbor) :
    (∀ a, divine a ↔ (divine a ∧ ¬ rational a) ∨ (rational a ∧ ¬ social a) ∨ social a) ∧
    (∀ a, social a → ¬ (divine a ∧ ¬ rational a)) ∧
    (∃ a, divine a ∧ ¬ rational a) ∧ (∃ a, rational a ∧ ¬ social a) ∧
    (∃ a, social a) := by
  refine ⟨?_, fun a hs h => h.2 (withinReason a hs), ⟨worship,special⟩, ⟨personal,privateDuty⟩, ⟨neighbor,debt⟩⟩
  intro a
  constructor
  · intro h
    by_cases hr : rational a
    · by_cases hs : social a
      · exact Or.inr (Or.inr hs)
      · exact Or.inr (Or.inl ⟨hr, hs⟩)
    · exact Or.inl ⟨h, hr⟩
  · intro h
    exact h.elim And.left (fun rest => rest.elim (fun h => withinDivine a h.1)
      (fun hs => withinDivine a (withinReason a hs)))

/-- I-II.72.5 arg. 1. Deuteronomy joins an assessment according to the offense to an upper limit. A nondecreasing bounded assignment can agree on distinct cases. -/
theorem a_bounded_scale_of_judgment_can_respect_order_without_identifying_all_degrees_of_fault : ∃ measure : Nat → Nat, (∀ n, measure n ≤ 40) ∧
    (∀ n m, n ≤ m → measure n ≤ measure m) ∧ (measure 0 < measure 1) ∧
    ∃ a b, a < b ∧ measure a = measure b := by
  refine ⟨fun n => min n 40, fun n => Nat.min_le_right _ _, ?_, by decide, 40, 41, by decide, by decide⟩
  intro n m h
  change min n 40 ≤ min m 40
  by_cases small : m ≤ 40
  · rw [Nat.min_eq_left small, Nat.min_eq_left (Nat.le_trans h small)]
    exact h
  · rw [Nat.min_eq_right (by omega : 40 ≤ m)]
    exact Nat.min_le_right _ _

/-- I-II.72.5 co. Aquinas contrasts colors in his comparison of crow and swan with the same difference within humankind. A mark of this sort cannot constitute the species in general. -/
theorem a_consequent_mark_can_vary_within_one_species_while_distinguishing_two_other_species
    {A K : Type} (kind : A → K) (mark : A → Bool) (crow swan p q : A)
    (birds : kind crow ≠ kind swan ∧ mark crow ≠ mark swan)
    (people : kind p = kind q ∧ mark p = mark crow ∧ mark q = mark swan) :
    (∃ a b, kind a ≠ kind b ∧ mark a ≠ mark b) ∧
    (∃ a b, kind a = kind b ∧ mark a ≠ mark b) ∧
    ¬ (∀ a b, mark a ≠ mark b → kind a ≠ kind b) := by
  have colors : mark p ≠ mark q := fun eq => birds.2 (people.2.1.symm.trans (eq.trans people.2.2))
  exact ⟨⟨crow,swan,birds⟩, ⟨p,q,people.1,colors⟩, fun all => all p q colors people.1⟩

/-- I-II.72.5 co. Aquinas qualifies irreparability by the nature of the disorder. Repair from a retained principle and the restoration of a principle have different conditions. -/
theorem failure_of_repair_from_a_retained_end_does_not_exclude_a_new_principle_from_without
    {A : Type} (retains internal turnsAway restored : A → Prop) (lesser grave : A)
    (endPreserved : retains lesser) (remedy : ∀ x, retains x → internal x)
    (aversion : turnsAway grave) (loss : ∀ x, turnsAway x → ¬ retains x)
    (needsEnd : ∀ x, internal x → retains x) (gift : restored grave) :
    internal lesser ∧ (¬ internal grave ∧ restored grave) ∧
    ¬ (∀ x, ¬ internal x → ¬ restored x) := by
  have classified := MoralSinSpecies.preserving_the_end_leaves_a_principle_of_repair
    retains internal turnsAway lesser grave endPreserved remedy aversion loss
  have no : ¬ internal grave := fun h => classified.2 (needsEnd _ h)
  exact ⟨classified.1, ⟨no,gift⟩, fun all => all grave no gift⟩

/-- I-II.72.7 arg. 2 and ad 2. Gregory assigns four stages to the heart and four to the outward course. Counting to four supplies no criterion identifying stages of the same rank across these distinct series. -/
theorem equal_numbers_of_stages_can_mark_distinct_progressions_in_gregory
    {S : Type} (inward outward : Fin 4 → S) (hidden publiclyDisclosed : S → Prop)
    (secret : ∀ i, hidden (inward i)) (disclosure : publiclyDisclosed (outward 1))
    (opposed : ∀ s, hidden s → ¬ publiclyDisclosed s) :
    inward 1 ≠ outward 1 ∧ ¬ (∀ i, inward i = outward i) := by
  have apart : inward 1 ≠ outward 1 := fun h => opposed _ (h ▸ secret 1) disclosure
  exact ⟨apart, fun all => apart (all 1)⟩

/-- I-II.72.2 ad 1. A sensory starting point can be common to a bodily enjoyment and to the later enjoyment of praise in apprehension. The object of final delight distinguishes them. -/
theorem an_origin_in_sense_can_be_common_to_faults_whose_pleasures_have_different_ends
    {A : Type} (origin contact : A → Prop) (eating praise : A)
    (both : origin eating ∧ origin praise) (ends : contact eating ∧ ¬ contact praise) :
    (∃ a b, origin a ∧ origin b ∧ contact a ∧ ¬ contact b) ∧
    ¬ (∀ a, origin a → contact a) :=
  ⟨⟨eating, praise, both.1, both.2, ends.1, ends.2⟩, fun all => ends.2 (all praise both.2)⟩

/-- I-II.72.2 ad 4. Aquinas proposes either absorption in the pleasure or a special injury to the body as the gloss on 1 Corinthians 6:18. On either reading another bodily delight can fall outside the expression. -/
theorem the_two_readings_of_wronging_ones_body_each_allow_another_kind_of_bodily_delight
    {A : Type} (carnal absorbed injures : A → Prop) (caseOne food : A)
    (caseIsCarnal : carnal caseOne) (foodIsCarnal : carnal food)
    (firstReading : absorbed caseOne ∧ ¬ absorbed food)
    (secondReading : injures caseOne ∧ ¬ injures food) :
    ∀ gloss : A → Prop, (gloss = absorbed ∨ gloss = injures) →
      (carnal caseOne ∧ gloss caseOne) ∧ (carnal food ∧ ¬ gloss food) ∧
      ¬ (∀ a, carnal a → gloss a) := by
  intro gloss h
  have cases : gloss caseOne ∧ ¬ gloss food := h.elim
    (fun eq => eq.symm ▸ firstReading) (fun eq => eq.symm ▸ secondReading)
  exact ⟨⟨caseIsCarnal, cases.1⟩, ⟨foodIsCarnal, cases.2⟩, fun all => cases.2 (all food foodIsCarnal)⟩

end Aquinas.TheThreeOrdersTheBoundedJudgmentAndTheSourcesOfRepair
