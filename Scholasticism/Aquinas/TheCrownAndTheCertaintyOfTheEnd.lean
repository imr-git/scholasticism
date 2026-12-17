import Scholasticism.Aquinas.GraceMeritAndTheOrderOfEffects

namespace Aquinas.Prima

/-- ST I. 23.6, arg. 1 The warning to Philadelphia. -/
theorem a_change_of_holder_refutes_infallible_assignment_only_if_the_formers_present_title_was_an_infallible_assignment
    (Person Kind : Type)
    (former later : Person)
    (crown : Kind)
    (title allotted keeps : Person → Kind → Prop)
    (claim : title former crown)
    (change : ¬ keeps former crown ∧ keeps later crown)
    (identification : ∀ x c, title x c → allotted x c)
    : ¬ (∀ x c, allotted x c → keeps x c) ∧ former ≠ later := ⟨fun r => change.1 (r _ _ (identification _ _ claim)),fun same => change.1 (same ▸ change.2)⟩

/-- ST I. 23.6, arg. 2 A possibility with two conditions. -/
theorem the_objection_about_peter_requires_one_possible_history_containing_both_election_and_final_loss
    (Kind : Type)
    (elected finalFault saved : Kind → Prop)
    (joint : ∃ w, elected w ∧ finalFault w)
    (loss : ∀ w, finalFault w → ¬ saved w)
    : ¬ (∀ w, elected w → saved w) := by
  obtain ⟨w,e,f⟩ := joint
  exact fun all => loss _ f (all _ e)

/-- ST I. 23.6, arg. 3 Can a former possibility be exercised now?. -/
theorem retaining_a_power_of_alternative_choice_excludes_certainty_only_if_it_licenses_reversal_within_the_actual_decree
    (Person Kind : Type)
    (actual other : Person)
    (now : Kind)
    (chosen : Person → Kind → Prop)
    (alternative : ¬ chosen other now)
    (transfer : ∀ w, ¬ chosen w now → (∃ t, ¬ chosen actual t))
    : ¬ (∀ t, chosen actual t) := by
  obtain ⟨t,absent⟩ := transfer _ alternative
  exact fun all => absent (all t)

/-- ST I. 23.6, s. c. The grammar of Augustine’s definition. -/
theorem certainty_of_prepared_liberation_excludes_an_ineffective_preparation_for_the_person_it_pertains_to
    (Person Kind : Type)
    (prepared effective : Kind → Person → Prop)
    (liberated : Person → Prop)
    (gifts : ∀ b p, prepared b p → effective b p)
    (causal : ∀ b p, effective b p → liberated p)
    : ¬ (∃ p b, prepared b p ∧ ¬ liberated p) := fun ⟨p,b,h,n⟩ => n (causal _ _ (gifts _ _ h))

/-- ST I. 23.6, co. Certain providence with a free proximate cause. -/
theorem a_person_can_reach_the_end_infallibly_by_a_means_that_the_person_freely_executes
    (Person Kind : Type)
    (person : Person)
    (predestined attains : Person → Prop)
    (meansOf : Person → Kind)
    (prescribed free : Person → Kind → Prop)
    (plan : predestined person)
    (effective : ∀ x, predestined x → attains x)
    (order : ∀ x, predestined x → prescribed x (meansOf x))
    (liberty : ∀ x f, prescribed x f → free x f)
    : attains person ∧ ¬ (∀ f, ¬ free person f) := by
  have h := infallible_order_and_free_execution Person Kind predestined attains meansOf prescribed free effective order liberty person plan
  obtain ⟨f,hf⟩ := h.2
  exact ⟨h.1,fun none => none f hf⟩

/-- ST I. 23.6, ad 1 Two ways in which a crown can belong to someone. -/
theorem the_defeasibility_of_present_merit_does_not_exhibit_a_lost_infallible_allotment
    (Kind : Type)
    (person : Kind)
    (presentMerit allotted retained losesByFault : Kind → Prop)
    (claim : presentMerit person)
    (fault : losesByFault person)
    (removal : ∀ x, losesByFault x → ¬ retained x)
    (fixedAllotment : ∀ x, allotted x → retained x)
    : ¬ allotted person ∧ ¬ (∀ x, presentMerit x → allotted x) := by
  have n : ¬ allotted person := fun a => removal _ fault (fixedAllotment _ a)
  exact ⟨n,fun all => n (all _ claim)⟩

/-- ST I. 23.6, ad 1 Substitution and the good of another. -/
theorem a_substitute_can_rejoice_in_the_former_holders_good_work_without_becoming_its_agent
    (Person Kind : Type)
    (former successor : Person)
    (work : Kind)
    (author : Kind → Person)
    (good : Kind → Prop)
    (rejoices : Person → Kind → Prop)
    (origin : author work = former)
    (distinct : former ≠ successor)
    (merit : good work)
    (commonJoy : ∀ x, good x → rejoices successor x)
    : rejoices successor work ∧ author work ≠ successor ∧ ¬ (∀ x, rejoices successor x → author x = successor) := by
  have j := commonJoy _ merit
  have n : author work ≠ successor := fun h => distinct (origin.symm.trans h)
  exact ⟨j,n,fun r => n (r _ j)⟩

/-- ST I. 23.6, ad 2 The divided and composite suppositions. -/
theorem a_possible_loss_of_the_end_can_be_located_outside_the_order_in_which_peter_is_elect
    (Kind : Type)
    (actual : Kind)
    (elect saved lost : Kind → Prop)
    (chosen : elect actual)
    (secures : ∀ w, elect w → saved w)
    (other : ∃ w, ¬ saved w)
    (incompatibility : ∀ w, saved w → ¬ lost w)
    : (∃ w, ¬ saved w ∧ ¬ elect w) ∧ ¬ lost actual ∧ ¬ (∃ w, elect w ∧ lost w) := by
  have h := Lombard.the_foreknowledge_distinction_separates_alternative_loss_from_loss_while_elect actual elect saved lost chosen secures other incompatibility
  exact ⟨h.1,h.2,fun ⟨w,e,l⟩ => incompatibility _ (secures _ e) l⟩

/-- ST I. 23.6, ad 3 No retrospective cancellation. -/
theorem immutability_excludes_a_later_revocation_in_the_same_order_without_removing_a_distinct_possible_order
    (Person Kind : Type)
    (actual alternative : Person)
    (now : Kind)
    (chosen : Person → Kind → Prop)
    (decree : chosen actual now)
    (stable : ∀ w t v, chosen w t → chosen w v)
    (alternativeDecree : ¬ chosen alternative now)
    : ¬ (∃ t, ¬ chosen actual t) ∧ ¬ (∀ w, chosen w now) ∧ actual ≠ alternative := by
  have h := given_an_immutable_choice_a_work_remains_willed_throughout_its_order_even_if_another_order_omits_it Person Kind actual alternative now chosen decree stable alternativeDecree
  exact ⟨fun ⟨t,n⟩ => n (h.1 t),h.2,fun same => alternativeDecree (same ▸ decree)⟩

end Aquinas.Prima
