import Scholasticism.Lombard.DivineUnity
namespace Lombard

/-- I.5.1 §§2–8. A predicate of the common essence belongs to each person. Making begetting such a predicate would make the Son his own begetter. -/
theorem generation_cannot_be_predicated_of_common_essence {Person : Type}
    (father son : Person)
    (begets : Person → Person → Prop)
    (essential : Prop)
    (birth : begets father son)
    (distribution : essential → ∀ p, begets p son)
    (noSelf : ∀ p, ¬ begets p p) :
    begets father son ∧ ¬ essential := by
  exact ⟨birth, fun h => noSelf son (distribution h son)⟩

/-- I.5.2–3. Hilary distinguishes origin in a subsisting Father from creation out of nothing and division of material. The Father retains the divine nature entire. -/
theorem natural_sonship_preserves_the_source {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (abidesWhole : Person → Prop)
    (naturalSource : Person → Person → Prop)
    (fromNothing materialBirth : Person → Prop)
    (homogeneous : nature son = nature father)
    (remains : abidesWhole father)
    (source : naturalSource father son)
    (origin : ∀ x, fromNothing x → ∀ p, ¬ naturalSource p x)
    (partition : materialBirth son → ¬ abidesWhole father) :
    nature son = nature father ∧ ¬ fromNothing son ∧ ¬ materialBirth son := by
  exact ⟨homogeneous, fun h => origin son h father source, fun h => partition h remains⟩

/-- I.6 §§1–5. Lombard distinguishes willing as a perfection of the Father from a decree preceding the existence of the Son. -/
theorem willing_is_present_without_deliberative_priority {Time : Type}
    (wills existsSon generates : Time → Prop)
    (priorDecree : Prop)
    (alwaysSon : ∀ t, existsSon t)
    (willingFather : ∀ t, generates t → wills t)
    (priority : priorDecree → ∃ t, wills t ∧ ¬ existsSon t) :
    (∀ t, generates t → wills t) ∧ ¬ priorDecree := by
  refine ⟨willingFather, ?_⟩
  intro prior
  obtain ⟨t, _, absent⟩ := priority prior
  exact absent (alwaysSon t)

/-- I.6 §3. The example of evil shows why unity of the divine essence does not license substitution in every description of its objects. -/
theorem knowledge_and_will_have_distinct_object_ranges {Object : Type}
    (evil : Object)
    (knows wills good : Object → Prop)
    (known : knows evil)
    (defective : ¬ good evil)
    (approved : ∀ x, wills x → good x) :
    ∃ x, knows x ∧ ¬ wills x := by
  exact ⟨evil, known, fun h => defective (approved evil h)⟩

/-- I.7.1 §3. The candidate offspring would have to be the Father, the Son himself, or the Spirit. Each choice fails for a distinct reason. -/
theorem son_has_no_possible_offspring_in_the_trinity {Person : Type}
    (father son spirit : Person)
    (mightBeget : Person → Person → Prop)
    (eternalNames : ∀ p, mightBeget son p → p = father ∨ p = son ∨ p = spirit)
    (unbornFather : ∀ p, ¬ mightBeget p father)
    (noSelf : ∀ p, ¬ mightBeget p p)
    (unbornSpirit : ∀ p, ¬ mightBeget p spirit) :
    ¬ ∃ p, mightBeget son p := by
  rintro ⟨p, birth⟩
  rcases eternalNames p birth with same | same | same
  · exact unbornFather son (same ▸ birth)
  · exact noSelf son (same ▸ birth)
  · exact unbornSpirit son (same ▸ birth)

/-- I.7.1 §5 and 2. Power belongs to the common nature. Fatherhood and sonship supply opposed relative notions. -/
theorem same_power_with_distinct_personal_roles {Person Nature Power : Type}
    (father son : Person)
    (nature : Person → Nature)
    (power : Nature → Power)
    (begets : Person → Person → Prop)
    (birth : begets father son)
    (naturalBirth : ∀ p q, begets p q → nature p = nature q)
    (noSelf : ∀ p, ¬ begets p p) :
    power (nature father) = power (nature son) ∧ father ≠ son := by
  have common := naturalBirth father son birth
  refine ⟨congrArg power common, ?_⟩
  intro same
  subst son
  exact noSelf father birth

/-- I.8.1–4, 6–7. A separable accident could be present and absent in the same subject. Immutability excludes this mode of inherence. -/
theorem immutable_being_has_no_separable_accident {Time Quality : Type}
    (has : Time → Quality → Prop)
    (separable : Quality → Prop)
    (stable : ∀ t u q, has t q → has u q)
    (separation : ∀ q, separable q → ∃ t u, has t q ∧ ¬ has u q) :
    ∀ q, ¬ separable q := by
  intro q h
  obtain ⟨t, u, present, absent⟩ := separation q h
  exact absent (stable t u q present)

/-- I.8.5, 8. In the simple being each intrinsic perfection is identical in reality with its possessor. This makes two different essential names co-refer. -/
theorem essential_names_agree_despite_plurality {Name Reality : Type}
    (wisdom life : Name)
    (denotes : Name → Reality)
    (god : Reality)
    (essential : Name → Prop)
    (distinctNames : wisdom ≠ life)
    (wise : essential wisdom)
    (livingBeing : essential life)
    (simplicity : ∀ n, essential n → denotes n = god) :
    wisdom ≠ life ∧ denotes wisdom = denotes life := by
  exact ⟨distinctNames, (simplicity wisdom wise).trans (simplicity life livingBeing).symm⟩

/-- I.9.1–3, 5. The Father is eternally Father. Paternity requires a begotten one, and the Only-begotten is unique. -/
theorem eternal_father_requires_a_coeternal_son {Time Person : Type}
    (son : Person)
    (isFather : Time → Prop)
    (begotten : Time → Person → Prop)
    (eternalFather : ∀ t, isFather t)
    (relative : ∀ t, isFather t → ∃ p, begotten t p)
    (onlyBegotten : ∀ t p, begotten t p → p = son) :
    ∀ t, begotten t son := by
  intro t
  obtain ⟨p, birth⟩ := relative t (eternalFather t)
  exact onlyBegotten t p birth ▸ birth

/-- I.9.4. Hilary objects to an ongoing sense of being born which forever postpones being a Son. Augustine interprets the Psalm’s today as an eternal present. -/
theorem eternal_generation_excludes_an_unfinished_birth {Time : Type}
    (isSon born : Time → Prop)
    (eternal : ∀ t, isSon t)
    (sonship : ∀ t, isSon t → born t) :
    (∀ t, born t) ∧ ¬ (∃ t, ¬ born t) := by
  have completed := fun t => sonship t (eternal t)
  exact ⟨completed, fun ⟨t, unfinished⟩ => unfinished (completed t)⟩

/-- I.10.1–3. Charity names the divine nature and specially the communion of Father and Son. What belongs to both as divine need not be the proper name of both. -/
theorem charity_is_common_and_also_a_personal_name {Person Nature : Type}
    (father spirit : Person)
    (nature : Person → Nature)
    (charity : Nature → Prop)
    (properLove : Person → Prop)
    (common : nature father = nature spirit)
    (isLove : charity (nature spirit))
    (communion : properLove spirit)
    (distinct : father ≠ spirit)
    (proper : ∀ p, properLove p → p = spirit) :
    charity (nature father) ∧ charity (nature spirit) ∧ properLove spirit ∧ ¬ properLove father := by
  have loves : charity (nature father) := common ▸ isLove
  exact ⟨loves, isLove, communion, fun h => distinct (proper father h)⟩

end Lombard
