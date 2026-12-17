import Scholasticism.Aquinas.MoralHatred

namespace Aquinas.TheSelfToWhomOneWishesGood

/-- I-II.29.4 s.c., co., ad 2. Distinguish a good as apprehended in choice
from the harm in the resulting choice. Direct hatred would require wanting
what is apprehended as evil precisely under that aspect. -/
theorem an_act_harmful_to_oneself_can_coexist_with_self_love_and_exclude_direct_self_hatred
    {P G : Type} (p : P) (act : G)
    (seeks goodAsSeen harmful incidental : P → G → Prop)
    (selfLove directHate : P → Prop)
    (choice : seeks p act) (appetite : ∀ x y, seeks x y → goodAsSeen x y)
    (injury : harmful p act) (effect : ∀ x y, seeks x y → harmful x y → incidental x y)
    (benevolence : ∀ x y, seeks x y → goodAsSeen x y → selfLove x)
    (direct : ∀ x, directHate x → ∃ y, seeks x y ∧ ¬ goodAsSeen x y) :
    selfLove p ∧ incidental p act ∧ ¬ directHate p := by
  obtain ⟨seen, consequence⟩ := Aquinas.MoralHatred.apparent_good_and_accidental_self_harm
    seeks goodAsSeen harmful incidental p act choice appetite injury effect
  refine ⟨benevolence p act choice seen, consequence, ?_⟩
  intro h
  obtain ⟨y, wants, contrary⟩ := direct p h
  exact contrary (appetite p y wants)

/-- I-II.29.4 arg. 1, co. Choose what suits the supposed principal aspect of
the person and impairs what Aquinas takes to be principal. Both the error
in self-identification and its practical consequence are exhibited. -/
theorem favoring_the_supposed_principal_part_can_injure_the_actual_principal_part
    {R G : Type} (sensitive rational takenAsSelf principal : R) (g : G)
    (fits injures : G → R → Prop) (identification : takenAsSelf = sensitive)
    (priority : principal = rational) (appeal : fits g sensitive)
    (damage : injures g rational) (contrary : ∀ x r, injures x r → ¬ fits x r) :
    fits g takenAsSelf ∧ injures g principal ∧ takenAsSelf ≠ principal := by
  subst takenAsSelf
  subst principal
  exact ⟨appeal, damage, fun same => contrary g rational damage (same ▸ appeal)⟩

/-- I-II.29.4 arg. 3, ad 3. Someone who is avaricious can be hated by every
other person without hating himself. Take two people, only one avaricious. -/
theorem the_miser_can_be_odious_to_every_other_person_without_hating_himself :
    ∃ (miser : Bool → Prop) (hates : Bool → Bool → Prop),
      miser true ∧ (∃ p, hates p true) ∧
      (∀ p q, miser q → p ≠ q → hates p q) ∧ ¬ hates true true := by
  exact ⟨fun p => p = true, fun p q => p ≠ q ∧ q = true, rfl,
    ⟨false, by decide⟩, fun _ _ mis other => ⟨other, mis⟩, fun h => h.1 rfl⟩

/-- I-II.29.4 ad 3. The patient's love of his own health can explain his
aversion to his illness. The same attribution of hatred to the subject
would be invalid unless the patient and the illness occupied the same role. -/
theorem one_can_love_the_bearer_and_hate_a_condition_of_that_bearer
    {O : Type} (patient illness : O) (loves hates : O → Prop)
    (care : loves patient) (opposition : ∀ x, loves x → ¬ hates x)
    (threatensHealth : O → O → Prop) (disease : threatensHealth illness patient)
    (aversion : ∀ c p, threatensHealth c p → loves p → hates c) :
    hates illness ∧ ¬ hates patient ∧ illness ≠ patient := by
  have dislikes := aversion illness patient disease care
  exact ⟨dislikes, opposition patient care, fun same => opposition patient care (same ▸ dislikes)⟩

end Aquinas.TheSelfToWhomOneWishesGood
