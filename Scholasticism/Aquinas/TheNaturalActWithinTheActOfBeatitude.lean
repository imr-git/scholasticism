import Scholasticism.Aquinas.TheBuildersDesignTheRecipientsCapacityAndTheDegreesOfGlory

namespace Aquinas.Prima

/-- ST I. 62.7, arg. 1 Which partial thing passes away?. -/
theorem the_pauline_passing_away_of_the_partial_removes_natural_knowledge_and_love_only_if_both_belong_to_the_opposed_partial_mode
    (Kind : Type)
    (knowing loving : Kind)
    (inPart remains : Kind → Prop)
    (interpretation : inPart knowing ∧ inPart loving)
    (exclusion : ∀ k, inPart k → ¬ remains k)
    : ¬ remains knowing ∧ ¬ remains loving := by
  exact ⟨exclusion _ interpretation.1,exclusion _ interpretation.2⟩

/-- ST I. 62.7, arg. 2 Sufficiency and the alleged superfluity. -/
theorem the_sufficiency_of_one_operation_renders_a_second_superfluous_only_if_the_first_can_exist_independently_of_the_second
    (Kind : Type)
    (vision naturalAct : Kind)
    (sufficientAct : Kind → Prop)
    (independent superfluousAlongside : Kind → Kind → Prop)
    (full : sufficientAct vision)
    (independentCase : independent vision naturalAct)
    (redundancy : ∀ a b, sufficientAct a → independent a b → superfluousAlongside b a)
    : superfluousAlongside naturalAct vision ∧ (sufficientAct vision ∧ independent vision naturalAct) := by
  exact ⟨redundancy _ _ full independentCase,full,independentCase⟩

/-- ST I. 62.7, arg. 3 The two endpoints of a line. -/
theorem perpetual_beatific_activity_excludes_a_simultaneous_natural_act_only_on_an_unqualified_single_act_rule_for_its_power
    (Kind Person : Type)
    (naturalAct vision : Kind)
    (active : Kind → Person → Prop)
    (different : naturalAct ≠ vision)
    (continual : ∀ t, active vision t)
    (single : ∀ t a b, active a t → active b t → a = b)
    : ∀ t, ¬ active naturalAct t := by
  intro t h
  exact different (single _ _ _ h (continual t))

/-- ST I. 62.7, s. c. The continuance of a nature and its operation. -/
theorem the_nature_perfected_in_glory_still_supplies_the_principle_of_its_own_knowledge_and_love
    (Person Kind : Type)
    (angel : Person)
    (knowing loving : Kind)
    (natureRemains perfected : Person → Prop)
    (proper retained : Person → Kind → Prop)
    (glory : perfected angel)
    (subject : ∀ x, perfected x → natureRemains x)
    (acts : proper angel knowing ∧ proper angel loving)
    (persistence : ∀ x a, natureRemains x → proper x a → retained x a)
    : natureRemains angel ∧ (retained angel knowing ∧ retained angel loving) := by
  have p := subject _ glory
  exact ⟨p,persistence _ _ p acts.1,persistence _ _ p acts.2⟩

/-- ST I. 62.7, co. How an added perfection presupposes the first principle. -/
theorem preserving_the_natural_principle_as_a_condition_of_glory_carries_its_proper_operations_into_the_perfected_state
    (Person Kind : Type)
    (angel : Person)
    (knowledge love : Kind)
    (glorious endures : Person → Prop)
    (naturalAct retained : Person → Kind → Prop)
    (happy : glorious angel)
    (foundation : ∀ x, glorious x → endures x)
    (acts : naturalAct angel knowledge ∧ naturalAct angel love)
    (actingSubject : ∀ x f, naturalAct x f → endures x)
    (propagation : ∀ x f, endures x → naturalAct x f → retained x f)
    : endures angel ∧ (retained angel knowledge ∧ retained angel love) := by
  have rule : ∀ x f, naturalAct x f → retained x f := fun x f n => propagation _ _ (actingSubject _ _ n) n
  have h := natural_acts_preserved_in_beatitude Person Kind angel knowledge love naturalAct retained acts rule
  exact ⟨foundation _ happy,h⟩

/-- ST I. 62.7, ad 1 Power and privation at the arrival of a form. -/
theorem the_removal_of_a_privation_is_compatible_with_the_persistence_of_the_power_that_receives_the_form
    (Person : Type)
    (recipient : Person)
    (hasForm hasPower deprived : Person → Prop)
    (formed : hasForm recipient)
    (subject : ∀ x, hasForm x → hasPower x)
    (opposition : ∀ x, deprived x → ¬ hasForm x)
    : (hasPower recipient ∧ ¬ deprived recipient) ∧ ¬ (∀ x, hasForm x → ¬ hasPower x) := by
  have p := subject _ formed
  exact ⟨⟨p,fun d => opposition _ d formed⟩,fun f => f _ formed p⟩

/-- ST I. 62.7, ad 1 The same object through unequal media. -/
theorem a_demonstrative_ground_can_coexist_with_a_probable_ground_although_vision_removes_the_character_of_belief_in_an_unseen_object
    (Person Kind : Type)
    (god : Person)
    (demonstration probability : Kind)
    (sees believesAsUnseen : Person → Prop)
    (grounds : Kind → Person → Prop)
    (strength : Kind → Nat)
    (vision : sees god)
    (unseen : ∀ x, believesAsUnseen x → ¬ sees x)
    (media : grounds demonstration god ∧ grounds probability god)
    (order : strength probability < strength demonstration)
    : (¬ believesAsUnseen god ∧ grounds probability god) ∧ ¬ (∀ x y p, strength x < strength y → grounds y p → ¬ grounds x p) := by
  have h := vision_displaces_faith_under_the_description_of_what_is_unseen_while_two_grounds_for_the_same_conclusion_can_survive_together Person Kind god demonstration probability sees believesAsUnseen grounds strength vision unseen media order
  exact ⟨⟨h.1,media.2⟩,h.2⟩

/-- ST I. 62.7, ad 2 What must exist for a sufficient good to exist?. -/
theorem the_sufficiency_of_created_beatitude_for_fulfilment_does_not_make_it_a_perfection_that_subsists_by_itself
    (Kind : Type)
    (created divine : Kind)
    (sufficient inheres subsists : Kind → Prop)
    (humanGood : sufficient created ∧ inheres created)
    (god : subsists divine)
    (dependence : ∀ g, inheres g → ¬ subsists g)
    : (sufficient created ∧ ¬ subsists created) ∧ created ≠ divine ∧ ¬ (∀ g, sufficient g → subsists g) := by
  have n := dependence _ humanGood.2
  exact ⟨⟨humanGood.1,n⟩,fun e => n (e ▸ god),fun f => n (f _ humanGood.1)⟩

/-- ST I. 62.7, ad 3 Which acts the single-act rule excludes. -/
theorem the_restriction_on_simultaneous_acts_of_one_faculty_allows_natural_and_glorious_acts_related_by_an_order_to_one_end
    (Kind : Type)
    (naturalAct gloriousAct : Kind)
    (ordered incompatible : Kind → Kind → Prop)
    (toward : ordered naturalAct gloriousAct)
    (rule : ∀ a b, incompatible a b → ¬ ordered a b ∧ ¬ ordered b a)
    : ¬ incompatible naturalAct gloriousAct ∧ ¬ (∀ a b, ordered a b → incompatible a b) := by
  have n : ¬ incompatible naturalAct gloriousAct := fun h => (rule _ _ h).1 toward
  exact ⟨n,fun f => n (f _ _ toward)⟩

end Aquinas.Prima
