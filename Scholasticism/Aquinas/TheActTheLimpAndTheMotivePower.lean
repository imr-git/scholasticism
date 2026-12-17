import Scholasticism.Aquinas.TheWatchmanAndTheOriginOfDisorder

namespace Aquinas.TheActTheLimpAndTheMotivePower

/-- I-II.79.2, arg. 1. The objection combines the saying in Augustine with a universal about things derived from God. The inference depends on a shared sense of thing in its two premises. -/
theorem the_denial_that_a_sinful_act_is_a_thing_yields_an_exclusion_from_divine_causality_only_with_the_same_sense_of_thing
    {K : Type}
    (act : K)
    (thing caused : K → Prop)
    (denial : ¬ thing act)
    (origin : ∀ x, caused x → thing x) :
    ¬ caused act := fun h => denial (origin _ h)

/-- I-II.79.2, ad 1. Aquinas restricts the thing in the objection to substance. Augustine’s own analogy distinguishes an actual limp from its subject and from the persisting defect that manifests during walking. -/
theorem a_limp_can_be_an_actual_movement_while_the_damaged_foot_and_its_defect_can_remain_when_the_movement_ceases
    {T : Type}
    (moving resting : T)
    (footPresent damaged walking limping : T → Prop)
    (states : (footPresent moving ∧ damaged moving ∧ walking moving) ∧ (footPresent resting ∧ damaged resting ∧ ¬ walking resting))
    (exercise : ∀ t, limping t ↔ walking t ∧ damaged t) :
    (limping moving ∧ ¬ limping resting) ∧ (footPresent resting ∧ damaged resting) ∧ ¬ (∀ t, damaged t → limping t) := by
  have l := (exercise _).2 ⟨states.1.2.2,states.1.2.1⟩
  have n := fun h => states.2.2.2 ((exercise _).1 h).1
  exact ⟨⟨l,n⟩,⟨states.2.1,states.2.2.1⟩,fun all => n (all _ states.2.2.1)⟩

/-- I-II.79.2, arg. 2. The objection makes the human case a rule for any agent. Dionysius’s premise concerns the intention of evil as such. It does not independently settle whether the defect is attributable to the agent. -/
theorem the_human_case_would_exclude_divine_causation_of_the_act_if_causation_of_the_act_were_sufficient_for_authorship_of_its_fault
    {C : Type}
    (god human : C)
    (causesAct causesFault : C → Prop)
    (humanCase : causesAct human ∧ causesFault human)
    (articleOne : ¬ causesFault god)
    (analogy : (causesAct human ∧ causesFault human) → ∀ c, causesAct c → causesFault c) :
    ¬ causesAct god := fun h => articleOne (analogy humanCase _ h)

/-- I-II.79.2, ad 2. Aquinas explains human responsibility by failure to subordinate the act to the due rule. Fault can be attributed to the human agent despite its not being the goal principally intended. -/
theorem the_creator_and_the_created_agent_can_both_stand_in_a_causal_relation_to_the_act_while_only_one_fails_to_follow_the_due_order
    {C : Type}
    (god human : C)
    (causesAct failsRule causesFault principallyIntendsDefect : C → Prop)
    (causes : causesAct god ∧ causesAct human)
    (scopes : ¬ failsRule god ∧ failsRule human)
    (imputation : ∀ c, causesFault c ↔ causesAct c ∧ failsRule c)
    (intention : ¬ principallyIntendsDefect human) :
    (causesFault human ∧ ¬ causesFault god) ∧ (¬ principallyIntendsDefect human ∧ ¬ (∀ c, causesAct c → causesFault c)) := by
  have h := (imputation _).2 ⟨causes.2,scopes.2⟩
  have n := fun f => scopes.1 ((imputation god).1 f).2
  exact ⟨⟨h,n⟩,intention,fun all => n (all _ causes.1)⟩

/-- I-II.79.2, arg. 3. If every cause of the act caused its specific character under the description of culpable defect, excluding authorship of the defect would exclude authorship of the act. -/
theorem the_objector_moves_from_a_bad_species_of_act_to_divine_authorship_of_its_fault_by_treating_the_defect_as_the_specific_difference
    {A : Type}
    (act : A)
    (badBySpecies causesAct causesDefect : A → Prop)
    (object : badBySpecies act)
    (transfer : ∀ a, causesAct a → badBySpecies a → causesDefect a)
    (denied : ¬ causesDefect act) :
    ¬ causesAct act := fun h => denied (transfer _ h object)

/-- I-II.79.2, ad 3. Aquinas recalls I–II.72.1. The object that bears the connected privation specifies the act. A privation accompanying both objects does not alone supply their specific difference. -/
theorem a_shared_privation_does_not_determine_a_single_species_when_the_acts_differ_in_their_specifying_objects
    {A O S : Type}
    (x y : A)
    (obj : A → O)
    (species : A → S)
    (privation : A → Prop)
    (faults : privation x ∧ privation y)
    (objects : obj x ≠ obj y)
    (specifies : ∀ a b, species a = species b → obj a = obj b) :
    (privation x ∧ privation y ∧ species x ≠ species y) ∧ ¬ (∀ a b, privation a → privation b → species a = species b) := by
  have diff := Aquinas.MoralSinSpecies.the_chosen_object_distinguishes_sins_in_species obj species x y objects specifies
  exact ⟨⟨faults.1,faults.2,diff⟩,fun all => diff (all _ _ faults.1 faults.2)⟩

/-- I-II.79.2, s. c.. Augustine’s Trinitarian argument speaks expressly of bodily forms and motions under divine will. The Summa applies the causal principle to a movement of free choice. -/
theorem the_application_of_augustines_account_of_motion_to_a_free_act_requires_the_scope_of_the_causal_claim_to_extend_to_voluntary_motion
    {M : Type}
    (choice : M)
    (bodily freeMotion motion fromDivineWill : M → Prop)
    (voluntary : freeMotion choice)
    (extension : ∀ x, freeMotion x → motion x)
    (augustine : ∀ x, bodily x → fromDivineWill x)
    (general : (∀ x, bodily x → fromDivineWill x) → ∀ x, motion x → fromDivineWill x) :
    freeMotion choice ∧ fromDivineWill choice := ⟨voluntary,general augustine _ (extension _ voluntary)⟩

/-- I-II.79.2, co.. Being and action depend on a first source. To assign the defect in an act one needs an account of the imperfect secondary cause. The analogy separates the two explanatory questions in the same step. -/
theorem one_limping_step_can_derive_its_movement_from_a_power_without_its_unevenness_deriving_from_that_power
    {C K : Type}
    (first creature : C)
    (motion flaw : K)
    (explains : C → K → Prop)
    (existsAsAct goodAsBeing orderly culpable : K → Prop)
    (movement : explains first motion)
    (damaged : explains creature flaw ∧ ¬ explains first flaw)
    (occurs : existsAsAct motion)
    (being : ∀ a, existsAsAct a → goodAsBeing a)
    (sin : culpable motion)
    (defect : ∀ a, culpable a → ¬ orderly a) :
    ((explains first motion ∧ explains creature flaw) ∧ ¬ explains first flaw) ∧ (motion ≠ flaw ∧ goodAsBeing motion ∧ ¬ orderly motion) := by
  have l := Aquinas.Prima.the_motive_power_and_the_condition_of_a_leg_explain_different_aspects_of_the_same_limping_step C K first creature motion flaw explains movement damaged
  have good := Lombard.the_reality_of_a_disordered_act_does_not_make_its_disorder_good motion existsAsAct goodAsBeing orderly culpable occurs being sin defect
  exact ⟨⟨⟨movement,damaged.1⟩,damaged.2⟩,l.1.1,good.1⟩

end Aquinas.TheActTheLimpAndTheMotivePower
