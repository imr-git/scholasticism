import Scholasticism.Aquinas.Power

namespace Aquinas.Prima

/-- ST I.27.1. The model of an intelligible word. -/
theorem revealed_procession_is_immanent
    (E : Type)
    (word : E)
    (proceeds external immanent : E → Prop)
    (testimony : proceeds word)
    (division : ∀ x, proceeds x → external x ∨ immanent x)
    (divinity : ¬ external word)
    : proceeds word ∧ immanent word := by
  refine ⟨testimony, ?_⟩
  cases division word testimony with
  | inl effect => exact (divinity effect).elim
  | inr inward => exact inward

/-- ST I.27.2. Generation of the Word. -/
theorem the_word_proceeds_by_generation
    (E : Type)
    (word : E)
    (livingFrom likeness sharesNature generation : E → Prop)
    (vital : livingFrom word)
    (intellectual : likeness word)
    (consubstantial : sharesNature word)
    (criterion : ∀ x, livingFrom x → likeness x → sharesNature x → generation x)
    : generation word := criterion word vital intellectual consubstantial

/-- ST I.27.3. The Word and a second procession. -/
theorem two_distinct_processions_from_distinct_termini
    (E F : Type)
    (son spirit : E)
    (verbal loving : F)
    (terminus : F → E)
    (procession : F → Prop)
    (word : procession verbal)
    (love : procession loving)
    (first : terminus verbal = son)
    (second : terminus loving = spirit)
    (another : son ≠ spirit)
    : procession verbal ∧ procession loving ∧ verbal ≠ loving := ⟨word, love, fun same => another (first.symm.trans ((congrArg terminus same).trans second))⟩

/-- ST I.27.4. The mode proper to the procession of love. -/
theorem procession_of_love_is_not_generation
    (E : Type)
    (love : E)
    (asLikeness asInclination generated : E → Prop)
    (will : asInclination love)
    (modes : ∀ x, asInclination x → ¬ asLikeness x)
    (generation : ∀ x, generated x → asLikeness x)
    : ¬ generated love := fun h => modes love will (generation love h)

/-- ST I.27.5. Exhaustion of the immanent operations. -/
theorem only_word_and_love_as_immanent_origins
    (E : Type)
    (word love : E)
    (procession intellectual voluntary : E → Prop)
    (immanence : ∀ p, procession p → intellectual p ∨ voluntary p)
    (intellect : ∀ p, intellectual p → p = word)
    (volition : ∀ p, voluntary p → p = love)
    (distinct : word ≠ love)
    : word ≠ love ∧ (∀ p, procession p → p = word ∨ p = love) := by
  refine ⟨distinct, ?_⟩
  intro p h
  cases immanence p h with
  | inl knowledge => exact Or.inl (intellect p knowledge)
  | inr desire => exact Or.inr (volition p desire)

/-- ST I.28.1. Real mutual relations of origin. -/
theorem real_relations_from_origins_in_the_same_nature
    (E F : Type)
    (source proceeding : E)
    (nature : E → F)
    (proceedsFrom sharesOrder reallyRelated : E → E → Prop)
    (origin : proceedsFrom proceeding source)
    (consubstantial : nature proceeding = nature source)
    (ground : ∀ x y, proceedsFrom x y → nature x = nature y → sharesOrder x y)
    (reciprocity : ∀ x y, sharesOrder x y → reallyRelated x y ∧ reallyRelated y x)
    : reallyRelated proceeding source ∧ reallyRelated source proceeding := reciprocity proceeding source (ground proceeding source origin consubstantial)

/-- ST I.28.2. The reality and the account of relation. -/
theorem one_reality_under_absolute_and_relative_accounts
    (E F G : Type)
    (essence relationTerm : F)
    (reality : F → E)
    (account : F → G)
    (impliesOpposite : G → Prop)
    (simplicity : reality relationTerm = reality essence)
    (relative : impliesOpposite (account relationTerm))
    (absolute : ¬ impliesOpposite (account essence))
    : reality relationTerm = reality essence ∧ account relationTerm ≠ account essence := ⟨simplicity, fun same => absolute (same ▸ relative)⟩

/-- ST I.28.3. Real distinction through relative opposition. -/
theorem opposed_relations_distinguish_without_dividing_essence
    (E F : Type)
    (a b : E)
    (essence : E → F)
    (opposed : E → E → Prop)
    (relations : opposed a b)
    (asymmetric : ∀ x, ¬ opposed x x)
    (unity : essence a = essence b)
    : a ≠ b ∧ essence a = essence b := ⟨fun same => asymmetric b (same ▸ relations), unity⟩

/-- ST I.28.4. Two processions with two relational directions. -/
theorem four_relations_of_two_two_sided_origins
    (E : Type)
    (atSide : Bool → Bool → E)
    (realRelation : E → Prop)
    (occurrence : ∀ p s, realRelation (atSide p s))
    (grounds : ∀ r, realRelation r → ∃ p s, r = atSide p s)
    (different : ∀ p s q t, atSide p s = atSide q t → p = q ∧ s = t)
    : (∀ p s, realRelation (atSide p s)) ∧ (∀ p s q t, atSide p s = atSide q t ↔ p = q ∧ s = t) ∧ (∀ r, realRelation r → r = atSide false false ∨ r = atSide false true ∨ r = atSide true false ∨ r = atSide true true) := by
  refine ⟨occurrence, ?_, ?_⟩
  · intro p s q t
    constructor
    · exact different p s q t
    · rintro ⟨rfl, rfl⟩
      rfl
  · intro r hr
    obtain ⟨p, s, equal⟩ := grounds r hr
    cases p <;> cases s <;> simp_all

end Aquinas.Prima
