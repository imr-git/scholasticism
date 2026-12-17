import Scholasticism.Aquinas.MoralVice

namespace Aquinas.MoralSinSpecies

/-- I-II.72.1. The intended object specifies the voluntary act while the deficiency as such need not be what the agent intends. -/
theorem the_chosen_object_distinguishes_sins_in_species
    {A O S : Type}
    (objectOf : A → O)
    (species : A → S)
    (x y : A)
    (objects : objectOf x ≠ objectOf y)
    (perSe : ∀ a b, species a = species b → objectOf a = objectOf b) :
    species x ≠ species y := fun h => objects (perSe x y h)

/-- I-II.72.2. The distinction of carnal and spiritual sins follows the delight in which the chosen act finds its completion. -/
theorem bodily_delight_classifies_gluttony
    {A : Type}
    (foodDelight bodilyCompletion carnal : A → Prop)
    (gluttony : A)
    (endSought : foodDelight gluttony)
    (objectClass : ∀ a, foodDelight a → bodilyCompletion a)
    (division : ∀ a, bodilyCompletion a → carnal a) :
    carnal gluttony := division gluttony (objectClass gluttony endSought)

/-- I-II.72.3. Fear can issue in acts with different intended objects, so an efficient motive cannot by itself divide species. -/
theorem one_efficient_motive_can_issue_in_different_kinds
    {A C S : Type}
    (motive : A → C)
    (species : A → S)
    (x y : A)
    (fear : motive x = motive y)
    (differentActs : species x ≠ species y) :
    ¬ (∀ a b, motive a = motive b → species a = species b) := fun h => differentActs (h x y fear)

/-- I-II.72.4. Disorder toward God, oneself or one’s neighbor can enter the specification of the intended object. -/
theorem different_debts_distinguish_disordered_objects
    {A D S : Type}
    (orderViolated : A → D)
    (objectKind : A → S)
    (unbelief injustice : A)
    (debts : orderViolated unbelief ≠ orderViolated injustice)
    (classification : ∀ a b, objectKind a = objectKind b → orderViolated a = orderViolated b) :
    objectKind unbelief ≠ objectKind injustice := fun h => debts (classification unbelief injustice h)

/-- I-II.72.5. Venial disorder preserves the ultimate end as a principle for correction, whereas aversion from that end removes the internal principle. -/
theorem preserving_the_end_leaves_a_principle_of_repair
    {A : Type}
    (retainsEnd reparableByPrinciple turnsAway : A → Prop)
    (venial mortal : A)
    (retained : retainsEnd venial)
    (remedy : ∀ x, retainsEnd x → reparableByPrinciple x)
    (aversion : turnsAway mortal)
    (loss : ∀ x, turnsAway x → ¬ retainsEnd x) :
    reparableByPrinciple venial ∧ ¬ retainsEnd mortal := ⟨remedy venial retained, loss mortal aversion⟩

/-- I-II.72.6. Taking what is undue and withholding what is due can both aim at retaining money. -/
theorem commission_and_omission_can_share_an_end
    {A G : Type}
    (performs : A → Prop)
    (endOf : A → G)
    (taking withholding : A)
    (positive : performs taking)
    (negative : ¬ performs withholding)
    (avarice : endOf taking = endOf withholding) :
    taking ≠ withholding ∧ endOf taking = endOf withholding := ⟨fun h => negative (h ▸ positive), avarice⟩

/-- I-II.72.7. The stages of an angry response share a specific motive when each aims at the same end. -/
theorem one_intended_end_can_order_thought_speech_and_deed
    {A O S : Type}
    (intended : A → O)
    (kind : O → S)
    (thought speech deed : A)
    (first : intended thought = intended speech)
    (second : intended speech = intended deed) :
    kind (intended thought) = kind (intended deed) := congrArg kind (first.trans second)

/-- I-II.72.8. Unrestrained pursuit and aversion can oppose each other under the formal motive of pleasure. -/
theorem excess_and_deficiency_can_have_contrary_objects
    {A M : Type}
    (motive : A → M)
    (opposed : M → M → Prop)
    (excess defect : A)
    (contraries : opposed (motive excess) (motive defect))
    (asymmetry : ∀ x, ¬ opposed x x) :
    motive excess ≠ motive defect := fun h => asymmetry _ (h ▸ contraries)

/-- I-II.72.9. A variation of circumstance can change the species when it supplies a different reason for seeking the object. -/
theorem a_circumstance_can_supply_a_new_motive
    {A M S : Type}
    (motive : A → M)
    (species : A → S)
    (early delicate : A)
    (attractions : motive early ≠ motive delicate)
    (formalDifference : ∀ x y, species x = species y → motive x = motive y) :
    species early ≠ species delicate := fun h => attractions (formalDifference early delicate h)

end Aquinas.MoralSinSpecies
