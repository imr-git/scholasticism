import Scholasticism.Lombard.PredicationArguments
import Scholasticism.Aquinas.TheRealGroundOfRelativeNames

namespace Aquinas.Prima

/-- ST I. 28.2, arg. 1 Augustine distinguishes two modes of speech. -/
theorem a_difference_of_predication_in_augustine_would_separate_realities_if_each_reality_had_only_one_mode
    (Kind : Type)
    (fatherhood essence : Kind)
    (reality : Kind → Kind)
    (saidRelatively : Kind → Prop)
    (difference : saidRelatively fatherhood ∧ ¬ saidRelatively essence)
    (transfer : ∀ p q, reality p = reality q → saidRelatively p → saidRelatively q)
    : reality fatherhood ≠ reality essence := fun e => difference.2 (transfer _ _ e difference.1)

/-- ST I. 28.2, arg. 2 Something remains when the relative term is set aside. -/
theorem a_second_reality_would_follow_from_the_master_servant_example_if_whatever_is_unexpressed_were_another_thing
    (Kind : Type)
    (absolute relativeTerm : Kind)
    (signified reality : Kind → Kind)
    (differentSenses : signified absolute ≠ signified relativeTerm)
    (bridge : ∀ a b, signified a ≠ signified b → reality a ≠ reality b)
    : absolute ≠ relativeTerm ∧ reality absolute ≠ reality relativeTerm := ⟨fun e => differentSenses (congrArg signified e),bridge _ _ differentSenses⟩

/-- ST I. 28.2, arg. 3 Applying the definition of a relative to subsistent being. -/
theorem the_absolute_would_be_relative_if_identity_of_being_transferred_the_formal_definition_of_relation
    (Kind : Type)
    (relativeTerm essence : Kind)
    (denotes : Kind → Kind)
    (towardsAnother : Kind → Prop)
    (category : towardsAnother relativeTerm)
    (absolute : ¬ towardsAnother essence)
    (exchange : ∀ n m, denotes n = denotes m → towardsAnother n → towardsAnother m)
    : denotes relativeTerm ≠ denotes essence := fun h => absolute (exchange _ _ h category)

/-- ST I. 28.2, s. c. The triple confession in the liturgy. -/
theorem the_worship_attested_in_the_trinity_preface_excludes_treating_personal_property_as_a_creature
    (Kind : Type)
    (property essence : Kind)
    (creature worshipped : Kind → Prop)
    (preface : worshipped property)
    (latria : ∀ x, creature x → ¬ worshipped x)
    (division : ∀ x, x ≠ essence → creature x)
    : ¬ creature property ∧ property = essence := by
  have n : ¬ creature property := fun c => latria _ c preface
  exact ⟨n,Classical.byContradiction (fun d => n (division _ d))⟩

/-- ST I. 28.2, co. The report about Gilbert at Reims. -/
theorem the_french_profession_excludes_an_eternal_property_attending_god_as_an_additional_reality
    (Kind : Type)
    (god : Kind)
    (attends eternal personalProperty : Kind → Prop)
    (profession : ∀ x, eternal x → attends x → x = god)
    (allegations : ∀ x, personalProperty x → eternal x ∧ attends x)
    : (∀ x, personalProperty x → x = god) ∧ ¬ (∃ x, personalProperty x ∧ x ≠ god) := by
  have h : ∀ x, personalProperty x → x = god := fun x p => profession x (allegations x p).1 (allegations x p).2
  exact ⟨h,fun ⟨x,p,n⟩ => n (h x p)⟩

/-- ST I. 28.2, co. Inherence and the reference to another. -/
theorem the_subject_of_a_created_relation_and_its_distinct_correlative_have_different_functions
    (Kind : Type)
    (paternity father child : Kind)
    (bearer terminus : Kind → Kind)
    (inherence : bearer paternity = father)
    (reference : terminus paternity = child)
    (other : father ≠ child)
    : bearer paternity ≠ terminus paternity ∧ ¬ (∀ r, bearer r = terminus r) := by
  have n : bearer paternity ≠ terminus paternity := fun e => other (inherence.symm.trans (e.trans reference))
  exact ⟨n,fun h => n (h _)⟩

/-- ST I. 28.2, co. Transferring the analysis to divine being. -/
theorem simplicity_removes_an_additional_act_of_being_without_removing_the_reference_to_an_opposite
    (Kind : Type)
    (rel essence : Kind)
    (intrinsic : Kind → Prop)
    (reality account : Kind → Kind)
    (mentionsOpposite : Kind → Prop)
    (presence : intrinsic rel)
    (simplicity : ∀ x, intrinsic x → reality x = reality essence)
    (relative : mentionsOpposite (account rel))
    (absolute : ¬ mentionsOpposite (account essence))
    : (reality rel = reality essence ∧ account rel ≠ account essence) ∧ ¬ (∀ n m, reality n = reality m → account n = account m) := by
  have h := one_reality_under_absolute_and_relative_accounts Kind Kind Kind essence rel reality account mentionsOpposite (simplicity _ presence) relative absolute
  exact ⟨h,fun r => h.2 (r _ _ h.1)⟩

/-- ST I. 28.2, ad 1 Augustine’s third possibility. -/
theorem eternal_relative_predication_supplies_a_counterinstance_to_the_inference_from_nonessential_mode_to_accident
    (Kind Person : Type)
    (paternity : Kind)
    (relative accidental absolute : Kind → Prop)
    (present : Kind → Person → Prop)
    (relation : relative paternity)
    (eternal : ∀ t, present paternity t)
    (loss : ∀ p, accidental p → (∃ t, ¬ present p t))
    (mode : ∀ p, relative p → ¬ absolute p)
    : (∃ p, relative p ∧ ¬ accidental p ∧ ¬ absolute p) ∧ ¬ (∀ p, relative p → absolute p ∨ accidental p) := by
  obtain ⟨p,r,n⟩ := Lombard.the_eternal_paternal_relation_refutes_the_claim_that_every_relation_is_an_accident paternity relative accidental present relation eternal loss
  exact ⟨⟨p,r,n,mode _ r⟩,fun d => (d p r).elim (mode _ r) n⟩

/-- ST I. 28.2, ad 1 The two remaining modes of predication. -/
theorem simplifying_all_intrinsic_descriptions_leaves_the_reference_to_another_as_the_second_mode
    (Kind : Type)
    (trueOfGod intrinsic pointsOut : Kind → Prop)
    (being : Kind → Kind)
    (god : Kind)
    (classification : ∀ x, trueOfGod x → intrinsic x ∨ pointsOut x)
    (simplicity : ∀ x, intrinsic x → being x = god)
    : ∀ x, trueOfGod x → being x = god ∨ pointsOut x := by
  intro x h
  exact (classification x h).elim (fun i => Or.inl (simplicity x i)) Or.inr

/-- ST I. 28.2, ad 2 What is left unexpressed in the relative name. -/
theorem an_additional_perfection_unexpressed_by_a_relative_name_need_not_introduce_an_additional_referent
    (Kind : Type)
    (relativeName absoluteName perfection : Kind)
    (denotes : Kind → Kind)
    (signifies : Kind → Kind → Prop)
    (oneBeing : denotes relativeName = denotes absoluteName)
    (additional : signifies absoluteName perfection)
    (partialName : ¬ signifies relativeName perfection)
    : relativeName ≠ absoluteName ∧ ¬ (∀ n m, denotes n = denotes m → (∀ f, signifies m f → signifies n f)) := ⟨fun e => partialName (e ▸ additional),fun r => partialName (r _ _ oneBeing _ additional)⟩

/-- ST I. 28.2, ad 3 The example of wisdom. -/
theorem the_limit_of_a_name_cannot_be_imputed_to_the_perfection_of_its_referent
    (Kind : Type)
    (wisdom : Kind)
    (namesSubstance definesNature signifiesSubsistence : Kind → Prop)
    (subjectSubsists : Kind → Prop)
    (reference : namesSubstance wisdom)
    (limitation : ¬ definesNature wisdom)
    (doesSubsist : subjectSubsists wisdom)
    (partialName : ¬ signifiesSubsistence wisdom)
    : ¬ (∀ n, namesSubstance n → definesNature n) ∧ ¬ (∀ n, subjectSubsists n → signifiesSubsistence n) := ⟨imperfect_signification_can_reach_the_divine_subject_without_a_definition_of_its_nature Kind wisdom namesSubstance definesNature reference limitation,fun r => partialName (r _ doesSubsist)⟩

end Aquinas.Prima
