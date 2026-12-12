import Scholasticism.Aquinas.TheTwelveFruitsAndTheMeasuresOfTheHarvest

namespace Aquinas.TheSowersSeedTheMonthlyCropAndTheMeasureOfSpeech

/-- I-II.70.1 co. First John predicates the abiding seed of someone born of God. Calling a human work the Spirit's fruit requires a further premise identifying the principle of this operation. -/
theorem the_image_of_a_seed_does_not_identify_every_human_act_with_its_divine_principle
    {P A : Type} (born seed : P → Prop) (acts inspired : P → A → Prop) (person : P) (work : A)
    (birth : born person) (abides : ∀ p, born p → seed p) (ordinary : acts person work ∧ ¬ inspired person work) :
    seed person ∧ ¬ (∀ p a, seed p → acts p a → inspired p a) := by
  have s := abides person birth
  exact ⟨s, fun all => ordinary.2 (all person work s ordinary.1)⟩

/-- I-II.70.2 s.c. With a common classification, an inhabited species exclusive to one list entails a difference of extension. -/
theorem a_species_present_under_only_one_account_distinguishes_the_classes
    {A K : Type} (species : A → K) (fruit blessed : A → Prop) (k : K)
    (inhabited : ∃ a, fruit a ∧ species a = k)
    (absent : ∀ a, blessed a → species a ≠ k) :
    (∃ a, fruit a ∧ ¬ blessed a) ∧ ¬ (∀ a, fruit a ↔ blessed a) := by
  obtain ⟨a, f, h⟩ := inhabited
  have no : ¬ blessed a := fun b => absent _ b h
  exact ⟨⟨a,f,no⟩, fun all => no ((all a).mp f)⟩

/-- I-II.70.3 co. Revelation's count is compatible with different assignments to months. Interchanging the first two months preserves a bijection but changes the assigned first fruit. -/
theorem a_monthly_harvest_does_not_determine_which_crop_corresponds_to_charity : ∃ (first second : Fin 12 → Fin 12), ((∀ a b, first a = first b → a = b) ∧ (∀ y, ∃ x, first x = y)) ∧ ((∀ a b, second a = second b → a = b) ∧ (∀ y, ∃ x, second x = y)) ∧
    first 0 = 0 ∧ second 0 = 1 := by
  let swap := fun n : Fin 12 => if n = 0 then (1 : Fin 12) else if n = 1 then 0 else n
  have back : ∀ n, swap (swap n) = n := by
    intro n
    by_cases hz : n = 0
    · simp [swap, hz]
    · by_cases hu : n = 1 <;> simp [swap, hz, hu]
  exact ⟨id, swap, ⟨fun _ _ h => h, fun n => ⟨n,rfl⟩⟩,
    ⟨fun a b h => (back a).symm.trans ((congrArg swap h).trans (back b)), fun n => ⟨swap n, back n⟩⟩,
    rfl, by simp [swap]⟩

/-- I-II.70.3 co. In the first reading of continence the additional renunciation can concern a permissible good. Both independently refrain from unlawful use. -/
theorem refraining_from_lawful_goods_goes_beyond_refusing_unlawful_use
    {A : Type} (lawful takesChaste takesContinent : A → Prop) (good : A)
    (permitted : lawful good) (distinction : takesChaste good ∧ ¬ takesContinent good)
    (discipline : ∀ x, ¬ lawful x → ¬ takesChaste x ∧ ¬ takesContinent x) :
    (∃ x, lawful x ∧ takesChaste x ∧ ¬ takesContinent x) ∧
    (∀ x, takesContinent x → lawful x) := by
  refine ⟨⟨good, permitted, distinction⟩, ?_⟩
  exact fun x h => Classical.byContradiction (fun illicit => (discipline x illicit).2 h)

/-- I-II.70.3 co. A counterexample with measured speech and an immoderate deed isolates the force of including deeds in the governing formula. -/
theorem keeping_measure_in_words_and_deeds_requires_each_side_of_modesty
    {A : Type} (said done measured : A → Prop) (act : A)
    (speech : ∀ x, said x → measured x) (deed : done act ∧ ¬ measured act) :
    (∀ x, said x → measured x) ∧ ¬ (∀ x, said x ∨ done x → measured x) := by
  exact ⟨speech, fun all => deed.2 (all act (Or.inr deed.1))⟩

end Aquinas.TheSowersSeedTheMonthlyCropAndTheMeasureOfSpeech
