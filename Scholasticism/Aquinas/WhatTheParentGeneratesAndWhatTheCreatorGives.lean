import Scholasticism.Lombard.RibAndImmortalityArguments
import Scholasticism.Aquinas.TheGenerationOfTheAnimalAndThePowerOfItsInstrument

namespace Aquinas.Prima

/-- ST I. 118.2, arg. 1 Sixty-six souls in Genesis. -/
theorem counting_jacobs_descendants_under_the_name_souls_need_not_ascribe_their_intellective_principles_to_him
    (Human : Type)
    (child : Human)
    (counted descended intellectualOriginInJacob : Human → Prop)
    (member : counted child)
    (genealogy : ∀ x, counted x → descended x)
    (origin : ¬ intellectualOriginInJacob child)
    : (counted child ∧ descended child) ∧ ¬ (∀ x, counted x → intellectualOriginInJacob x) := by
  exact ⟨⟨member,genealogy _ member⟩,fun all => origin (all _ member)⟩

/-- ST I. 118.2, arg. 2 An animal before a human being. -/
theorem a_sensory_operation_at_an_earlier_stage_does_not_fix_the_origin_of_the_intellectual_principle_present_at_completion
    (Form : Type)
    (early finalForm : Form)
    (senses thinks : Form → Prop)
    (earlyStage : senses early ∧ ¬ thinks early)
    (lateStage : senses finalForm ∧ thinks finalForm)
    : (senses early ∧ senses finalForm ∧ early ≠ finalForm) ∧ ¬ (∀ f g, senses f → senses g → f = g) := by
  have n : early ≠ finalForm := fun eq => earlyStage.2 (eq ▸ lateStage.2)
  exact ⟨⟨earlyStage.1,lateStage.1,n⟩,fun all => n (all _ _ earlyStage.1 lateStage.1)⟩

/-- ST I. 118.2, arg. 3 One effect and an ordered plurality of agents. -/
theorem the_unity_of_the_living_product_does_not_require_that_independent_and_instrumental_causes_supply_the_same_form
    (Agent Product : Type)
    (lower higher : Agent)
    (child : Product)
    (prepares confers : Agent → Product → Prop)
    (body : prepares lower child)
    (form : confers higher child)
    (subordinate : ¬ confers lower child)
    : (∃ x y, prepares x child ∧ confers y child ∧ x ≠ y) ∧ ¬ (∀ a p, prepares a p → confers a p) := by
  exact ⟨⟨lower,higher,body,form,fun eq => subordinate (eq ▸ form)⟩,fun all => subordinate (all _ _ body)⟩

/-- ST I. 118.2, arg. 4 Likeness in species. -/
theorem a_parents_having_a_child_of_the_same_species_does_not_settle_which_agent_creates_the_childs_intellective_soul
    (Human Kind : Type)
    (parent offspring : Human)
    (species : Human → Kind)
    (generates createsSoul : Human → Human → Prop)
    (kin : generates parent offspring)
    (likeness : ∀ p c, generates p c → species p = species c)
    (higherCause : ¬ createsSoul parent offspring)
    : (generates parent offspring ∧ species parent = species offspring) ∧ ¬ (∀ p c, generates p c → createsSoul p c) := by
  exact ⟨⟨kin,likeness _ _ kin⟩,fun all => higherCause (all _ _ kin)⟩

/-- ST I. 118.2, arg. 5 The goodness of a child’s creation. -/
theorem the_objection_about_an_unlawful_union_requires_that_creating_a_child_entail_endorsement_of_the_parents_fault
    (Deed : Type)
    (givingLife wrongAct : Deed)
    (causes approves : Deed → Prop)
    (origin : causes givingLife)
    (goodness : ¬ approves wrongAct)
    : ¬ (causes givingLife → approves wrongAct) ∧ (causes givingLife ∧ ¬ approves wrongAct) := by
  exact ⟨fun transfer => goodness (transfer origin),⟨origin,goodness⟩⟩

/-- ST I. 118.2, s. c. The two origins distinguished in Gennadius. -/
theorem gennadiuss_denial_of_seminal_propagation_of_the_rational_soul_is_compatible_with_the_bodys_derivation_from_the_parents
    (Human : Type)
    (child : Human)
    (bodily inheritedSoul immediate : Human → Prop)
    (descent : bodily child)
    (creation : immediate child)
    (fresh : ∀ p, immediate p → ¬ inheritedSoul p)
    : (bodily child ∧ ¬ inheritedSoul child) ∧ ¬ (∀ p, bodily p → inheritedSoul p) := by
  exact ⟨⟨descent,fresh _ creation⟩,Lombard.derivation_of_the_body_does_not_entail_derivation_of_the_soul child bodily inheritedSoul immediate descent creation fresh⟩

/-- ST I. 118.2, co. The limit of a bodily productive power. -/
theorem an_immaterial_operation_blocks_seminal_production_and_the_subsistence_premise_specifies_the_mode_of_origin
    (Principle : Type)
    (soul : Principle)
    (subsists immaterial seminal created : Principle → Prop)
    (operation : subsists soul)
    (mode : ∀ x, subsists x → immaterial x)
    (limit : ∀ x, seminal x → ¬ immaterial x)
    (origin : ∀ x, subsists x → seminal x ∨ created x)
    : (immaterial soul ∧ ¬ seminal soul ∧ created soul) ∧ ¬ (∀ x, subsists x → seminal x) := by
  have n := the_subsistent_intellectual_soul_exceeds_the_power_of_bodily_generation Principle soul subsists immaterial seminal operation mode limit
  exact ⟨⟨mode _ operation,n,(origin _ operation).resolve_left n⟩,fun all => n (all _ operation)⟩

/-- ST I. 118.2, ad 1 The part named for the whole. -/
theorem synecdoche_can_count_the_whole_person_by_a_part_name_without_assigning_every_part_the_origin_predicated_of_the_person
    (Referent : Type)
    (person soul : Referent)
    (genealogical namedSoul : Referent → Prop)
    (usage : namedSoul person ∧ namedSoul soul)
    (whole : genealogical person)
    (part : ¬ genealogical soul)
    : (person ≠ soul ∧ namedSoul person ∧ genealogical person) ∧ ¬ (∀ x, namedSoul x → genealogical x) := by
  exact ⟨⟨fun eq => part (eq ▸ whole),usage.1,whole⟩,fun all => part (all _ usage.2)⟩

/-- ST I. 118.2, ad 2 Whose operations are they?. -/
theorem an_immanent_operation_requires_a_principle_in_its_living_subject_but_does_not_establish_three_simultaneous_souls
    (Stage Form : Type)
    (first last : Stage)
    (lower higher : Form)
    (principle : Stage → Form)
    (operates : Stage → Prop)
    (life : operates first ∧ operates last)
    (earlier : principle first = lower)
    (later : principle last = higher)
    (different : lower ≠ higher)
    : (operates first ∧ operates last ∧ first ≠ last) ∧ ¬ (∃ t, principle t = lower ∧ principle t = higher) := by
  exact ⟨⟨life.1,life.2,fun eq => different (earlier.symm.trans ((congrArg principle eq).trans later))⟩,fun ⟨t,h,k⟩ => different (h.symm.trans k)⟩

/-- ST I. 118.2, ad 2 The first objection to a single improving form. -/
theorem a_single_numerical_form_cannot_first_be_of_one_substantial_species_and_then_of_another_if_its_species_is_invariant
    (Form Species : Type)
    (early late : Form)
    (kind : Form → Species)
    (speciesDifference : kind early ≠ kind late)
    : early ≠ late ∧ ¬ (early = late ∧ kind early ≠ kind late) := by
  exact ⟨fun eq => speciesDifference (congrArg kind eq),fun h => h.2 (congrArg kind h.1)⟩

/-- ST I. 118.2, ad 2 The second and third objections. -/
theorem continuous_improvement_of_an_already_actual_subject_satisfies_the_alteration_account_and_excludes_substantial_generation_on_the_stated_criteria
    (Change : Type)
    (growth : Change)
    (gradual sameActual alters losesForm substantial : Change → Prop)
    (stages : gradual growth ∧ sameActual growth)
    (alteration : ∀ x, gradual x → sameActual x → alters x)
    (retained : ¬ losesForm growth)
    (condition : ∀ x, substantial x → losesForm x)
    : (alters growth ∧ ¬ substantial growth) ∧ ¬ (∀ x, alters x → substantial x) := by
  have h := alteration _ stages.1 stages.2
  have n : ¬ substantial growth := fun s => retained (condition _ s)
  exact ⟨⟨h,n⟩,fun all => n (all _ h)⟩

/-- ST I. 118.2, ad 2 The fourth objection and the proposed succession. -/
theorem a_later_subsisting_intellective_form_and_a_prior_nonsubsistent_form_cannot_be_identical_or_both_remain_as_one_form
    (Form : Type)
    (early last : Form)
    (subsists lasts feeds senses thinks : Form → Prop)
    (original : ¬ subsists early)
    (complete : subsists last ∧ feeds last ∧ senses last ∧ thinks last)
    (later : lasts last)
    (unity : ∀ x y, lasts x → lasts y → x = y)
    : (early ≠ last ∧ ¬ lasts early) ∧ (feeds last ∧ senses last ∧ thinks last) := by
  have n : early ≠ last := fun e => original (e ▸ complete.1)
  exact ⟨⟨n,fun h => n (unity _ _ h later)⟩,complete.2⟩

/-- ST I. 118.2, ad 2 The nonsubsistent horn. -/
theorem an_added_perfection_that_depends_entirely_on_a_perishing_subject_cannot_account_for_the_survival_of_the_intellect
    (Time : Type)
    (later : Time)
    (subject intellect : Time → Prop)
    (corruption : ¬ subject later)
    (survival : intellect later)
    : (intellect later ∧ ¬ subject later) ∧ ¬ (∀ t, intellect t → subject t) := by
  exact ⟨⟨survival,corruption⟩,fun dependence => corruption (dependence _ survival)⟩

/-- ST I. 118.2, ad 3 Ordered agents. -/
theorem higher_and_subordinate_causes_can_converge_on_one_product_while_reaching_its_form_and_its_material_disposition_by_different_acts
    (Agent Product : Type)
    (lower higher : Agent)
    (child : Product)
    (serves : Agent → Agent → Prop)
    (disposes confers : Agent → Product → Prop)
    (order : serves lower higher)
    (body : disposes lower child)
    (soul : confers higher child)
    (limit : ¬ confers lower child)
    : (∃ a b, serves a b ∧ disposes a child ∧ confers b child) ∧ lower ≠ higher := by
  exact ⟨⟨lower,higher,order,body,soul⟩,fun eq => limit (eq ▸ soul)⟩

/-- ST I. 118.2, ad 4 Like generates like. -/
theorem the_generation_of_a_child_in_the_parents_species_can_be_explained_through_preparation_for_the_form_of_that_species
    (Human : Type)
    (parent child : Human)
    (prepares : Human → Human → Prop)
    (receives human : Human → Prop)
    (work : prepares parent child)
    (completion : receives child)
    (specification : ∀ p c, human p → prepares p c → receives c → human c)
    (starting : human parent)
    : human child ∧ (∃ p, human p ∧ prepares p child) := by
  exact ⟨specification _ _ starting work completion,⟨parent,starting,work⟩⟩

/-- ST I. 118.2, ad 5 The child’s formation and the parents’ act. -/
theorem creating_the_childs_nature_and_withholding_approval_from_the_parents_fault_give_two_separate_objects_of_judgment
    (Human Work : Type)
    (parent child : Human)
    (wrong givingLife : Work)
    (responsible : Human → Work → Prop)
    (authors approves : Work → Prop)
    (blame : Human → Prop)
    (acts : responsible parent wrong)
    (innocent : ¬ responsible child wrong)
    (criterion : ∀ p, blame p ↔ responsible p wrong)
    (creation : authors givingLife)
    (difference : ¬ approves givingLife)
    : (blame parent ∧ ¬ blame child) ∧ (authors givingLife ∧ ¬ approves givingLife) ∧ ¬ (∀ a, authors a → approves a) := by
  have h := Lombard.divine_formation_of_the_child_and_the_fault_attributed_to_the_parents_action_have_distinct_objects parent child wrong givingLife responsible authors approves blame acts innocent criterion creation difference
  exact ⟨⟨h.1.1,h.1.2.1⟩,h.2⟩

end Aquinas.Prima
