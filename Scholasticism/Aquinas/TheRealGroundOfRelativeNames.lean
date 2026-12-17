import Scholasticism.Lombard.EssenceAndOriginArguments
import Scholasticism.Aquinas.CountingImmanentOrigins

namespace Aquinas.Prima

/-- ST I. 28.1, arg. 1 The scope of a prohibition in Boethius. -/
theorem a_ban_on_predicating_relations_would_exclude_an_intrinsic_relation_if_it_applied_to_every_mode_of_predication
    (Kind : Type)
    (fatherhood : Kind)
    (relative intrinsic predicable : Kind → Prop)
    (relativeName : relative fatherhood)
    (restriction : ∀ f, relative f → ¬ predicable f)
    (expressibility : ∀ f, intrinsic f → predicable f)
    : ¬ intrinsic fatherhood ∧ ¬ (∃ f, relative f ∧ intrinsic f) := ⟨fun h => restriction _ relativeName (expressibility _ h),fun ⟨f,r,i⟩ => restriction f r (expressibility f i)⟩

/-- ST I. 28.1, arg. 2 The comparison with identity. -/
theorem the_identity_comparison_would_exclude_real_paternity_if_it_identified_the_personal_endpoints
    (Person : Type)
    (father son : Person)
    (paternal : Person → Person → Prop)
    (singleEndpoint : father = son)
    (requiresTwo : ∀ p q, paternal p q → p ≠ q)
    : ¬ paternal father son := fun h => requiresTwo _ _ h singleEndpoint

/-- ST I. 28.1, arg. 3 Two uses of principle. -/
theorem equating_all_origins_on_the_side_of_their_principle_would_carry_the_creature_case_to_generation
    (Kind : Type)
    (creation generation : Kind)
    (fromPrinciple groundedAtSource : Kind → Prop)
    (cases : fromPrinciple creation ∧ fromPrinciple generation)
    (creature : ¬ groundedAtSource creation)
    (transfer : ∀ p q, fromPrinciple p → fromPrinciple q → groundedAtSource p → groundedAtSource q)
    : ¬ groundedAtSource generation := fun g => creature (transfer _ _ cases.2 cases.1 g)

/-- ST I. 28.1, arg. 4 Two consequences of intellectual generation. -/
theorem treating_every_relation_consequent_on_intellection_as_imposed_by_thought_would_exclude_both_personal_relations
    (Kind : Type)
    (fatherhood sonship : Kind)
    (afterIntellect comparisonOnly realRelation : Kind → Prop)
    (origin : afterIntellect fatherhood ∧ afterIntellect sonship)
    (mental : ∀ f, afterIntellect f → comparisonOnly f)
    (division : ∀ f, comparisonOnly f → ¬ realRelation f)
    : ¬ realRelation fatherhood ∧ ¬ realRelation sonship := ⟨division _ (mental _ origin.1),division _ (mental _ origin.2)⟩

/-- ST I. 28.1, s. c. The grounds of the two personal names. -/
theorem real_fatherhood_and_sonship_exclude_an_account_on_which_both_personal_names_are_only_mental
    (Kind : Type)
    (fatherhood sonship : Kind)
    (realGround : Kind → Prop)
    (trulyFather trulySon : Prop)
    (profession : trulyFather ∧ trulySon)
    (paternal : trulyFather → realGround fatherhood)
    (filial : trulySon → realGround sonship)
    : (realGround fatherhood ∧ realGround sonship) ∧ ¬ (∀ f, ¬ realGround f) := ⟨⟨paternal profession.1,filial profession.2⟩,fun h => h fatherhood (paternal profession.1)⟩

/-- ST I. 28.1, co. Natural inclination and comparison by reason. -/
theorem the_heavy_body_and_logical_species_supply_different_grounds_for_a_comparison
    (Kind : Type)
    (weight species : Kind)
    (reference inclination classified : Kind → Prop)
    (physical : reference weight ∧ inclination weight)
    (logical : reference species ∧ classified species)
    (distinction : ∀ x, classified x → ¬ inclination x)
    : (∃ x, reference x ∧ inclination x) ∧ (∃ x, reference x ∧ ¬ inclination x) ∧ weight ≠ species := by
  have n := distinction _ logical.2
  exact ⟨⟨weight,physical⟩,⟨species,logical.1,n⟩,fun e => n (e ▸ physical.2)⟩

/-- ST I. 28.1, co. Consubstantial origin supplies the common order. -/
theorem the_words_origin_and_perfect_expression_supply_the_shared_nature_needed_for_two_real_relations
    (Person Kind : Type)
    (father word : Person)
    (nature expression : Person → Kind)
    (origin order realRelation : Person → Person → Prop)
    (procession : origin word father)
    (content : expression word = nature father)
    (perfection : nature word = expression word)
    (common : ∀ p q, origin p q → nature p = nature q → order p q)
    (reciprocal : ∀ p q, order p q → realRelation p q ∧ realRelation q p)
    : (origin word father ∧ nature word = nature father) ∧ (realRelation word father ∧ realRelation father word) := by
  have h := the_words_perfect_intelligible_origin_excludes_difference_of_nature_without_erasing_the_relation_of_origin Person Kind father word nature expression origin procession content perfection
  exact ⟨h.1,real_relations_from_origins_in_the_same_nature Person Kind father word nature origin order realRelation h.1.1 h.1.2 common reciprocal⟩

/-- ST I. 28.1, ad 1 Reading Boethius through his distinction of predications. -/
theorem a_relative_term_can_be_true_through_reference_to_another_without_describing_a_quality_inhering_in_the_subject
    (Person : Type)
    (father son : Person)
    (towards : Person → Person → Prop)
    (trulyNamed namedAsQuality : Person → Prop)
    (origin : towards father son)
    (truth : ∀ p q, towards p q → trulyNamed p)
    (mode : ¬ namedAsQuality father)
    : (trulyNamed father ∧ ¬ namedAsQuality father) ∧ ¬ (∀ p, trulyNamed p → namedAsQuality p) := ⟨⟨truth _ _ origin,mode⟩,fun r => mode (r _ (truth _ _ origin))⟩

/-- ST I. 28.1, ad 2 The point of the identity comparison. -/
theorem sameness_of_divine_nature_in_boethiuss_analogy_leaves_the_two_endpoints_of_generation_distinct
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (begets : Person → Person → Prop)
    (generation : begets father son)
    (irreflexive : ∀ p, ¬ begets p p)
    (common : nature son = nature father)
    : (∃ p q, begets p q ∧ p ≠ q ∧ nature p = nature q) ∧ ¬ (∀ p q, nature p = nature q → p = q) := by
  have h := Lombard.to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son father son nature begets generation irreflexive common
  exact ⟨⟨father,son,generation,Ne.symm h.2.1,h.1.symm⟩,h.2.2⟩

/-- ST I. 28.1, ad 3 Different orders of origin. -/
theorem the_dependence_of_the_creature_and_the_freedom_of_creation_block_reciprocity_in_one_case
    (Person : Type)
    (god creature : Person)
    (depends ordered realRelation : Person → Person → Prop)
    (dependence : depends creature god)
    (naturalOrder : ∀ p q, depends p q → ordered p q)
    (creaturelyGround : ∀ p q, depends p q → realRelation p q)
    (requiresOrder : ∀ p q, realRelation p q → ordered p q)
    (freedom : ¬ ordered god creature)
    : (ordered creature god ∧ realRelation creature god) ∧ ¬ realRelation god creature ∧ ¬ (∀ p q, realRelation p q → realRelation q p) := by
  have h := creaturelyGround _ _ dependence
  have n : ¬ realRelation god creature := fun r => freedom (requiresOrder _ _ r)
  exact ⟨⟨naturalOrder _ _ dependence,h⟩,n,fun r => n (r _ _ h)⟩

/-- ST I. 28.1, ad 4 A relation among objects and the origin of a conception. -/
theorem the_intellects_real_production_of_a_word_refutes_the_universal_mental_comparison_premise
    (Kind : Type)
    (species word : Kind)
    (followsMind compared produced realOrigin : Kind → Prop)
    (comparison : followsMind species ∧ compared species)
    (conception : followsMind word ∧ produced word)
    (ground : ∀ w, produced w → realOrigin w)
    (mere : ∀ w, compared w → ¬ realOrigin w)
    : (¬ realOrigin species ∧ realOrigin word) ∧ ¬ (∀ w, followsMind w → compared w) := by
  have h := ground _ conception.2
  exact ⟨⟨mere _ comparison.2,h⟩,fun r => mere _ (r _ conception.1) h⟩

end Aquinas.Prima
