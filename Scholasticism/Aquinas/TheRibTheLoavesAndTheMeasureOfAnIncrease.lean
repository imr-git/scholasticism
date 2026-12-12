import Scholasticism.Aquinas.ACommonHumanRootKinshipAndTheFourReasonsForTheFirstUnion

namespace Aquinas.Prima

/-- ST I. 92.3, arg. 1 Augustine’s example of the metal sheet. -/
theorem a_fixed_amount_spread_into_a_wider_sheet_does_not_exemplify_growth_in_every_dimension
    (width thickness : Nat)
    (w : 0 < width)
    (h : 0 < thickness)
    : (width + width) * thickness = width * (thickness + thickness) ∧ width < width + width ∧ thickness < thickness + thickness := by
  have area : (width + width) * thickness = width * (thickness + thickness) := by simp only [Nat.add_mul,Nat.mul_add]
  exact ⟨area,by omega,by omega⟩

/-- ST I. 92.3, arg. 1 The two proposed ways of gaining size. -/
theorem excluding_both_addition_and_the_required_rarefaction_closes_the_two_physical_options_named_in_the_objection
    (Material : Type)
    (rib exterior : Material)
    (added expanded formed : Prop)
    (more : Material → Material → Prop)
    (principal : Material → Prop)
    (source : principal rib)
    (majority : added → more exterior rib)
    (rule : ∀ x y, more x y → ¬ principal y)
    (options : formed → added ∨ expanded)
    (density : ¬ expanded)
    : ¬ added ∧ ¬ formed := by
  have no := Lombard.an_external_majority_of_material_would_displace_the_rib_as_principal_source rib exterior added more principal source majority rule
  exact ⟨no,fun h => (options h).elim no density⟩

/-- ST I. 92.3, arg. 2 What it means for a part to belong to perfection. -/
theorem a_part_serving_a_further_work_need_not_be_expendable_before_that_work_or_required_after_it
    (Part : Type)
    (rib : Part)
    (forProduction essentialToIndividual idle : Part → Prop)
    (office : forProduction rib)
    (limit : ¬ essentialToIndividual rib)
    (useful : ∀ p, forProduction p → ¬ idle p)
    : (¬ idle rib ∧ ¬ essentialToIndividual rib) ∧ ¬ (∀ p, ¬ idle p → essentialToIndividual p) := by
  have usefulRib := useful _ office
  exact ⟨⟨usefulRib,limit⟩,fun every => limit (every _ usefulRib)⟩

/-- ST I. 92.3, arg. 3 The hidden condition in the argument from pain. -/
theorem the_absence_of_pain_before_sin_excludes_the_removal_only_if_the_removal_entails_pain_under_those_conditions
    (Event : Type)
    (removal : Event)
    (occurred inInnocence painful : Event → Prop)
    (time : inInnocence removal)
    (integrity : ∀ e, inInnocence e → ¬ painful e)
    : (occurred removal → painful removal) → ¬ occurred removal := by
  intro necessity actual
  exact integrity _ time (necessity actual)

/-- ST I. 92.3, s. c. What the Lord builds in Genesis. -/
theorem the_rib_named_in_genesis_can_be_the_material_of_the_work_without_being_its_efficient_agent
    (Source Work : Type)
    (god rib : Source)
    (formation : Work)
    (makes supplies : Source → Work → Prop)
    (text : makes god formation ∧ supplies rib formation)
    (source : ¬ makes rib formation)
    : god ≠ rib ∧ ¬ (∀ x w, supplies x w → makes x w) := by
  exact ⟨fun eq => source (eq ▸ text.1),fun law => source (law _ _ text.2)⟩

/-- ST I. 92.3, co. The sign of a companion. -/
theorem excluding_head_and_feet_under_the_two_rejected_relations_leaves_the_side_as_the_sign_of_companionship
    (Part : Type)
    (head foot side selected : Part)
    (dominates servesAsSlave : Part → Prop)
    (possibilities : selected = head ∨ selected = foot ∨ selected = side)
    (h : dominates head)
    (f : servesAsSlave foot)
    (intent : ¬ dominates selected ∧ ¬ servesAsSlave selected)
    : selected = side ∧ selected ≠ head ∧ selected ≠ foot := by
  have picked := Lombard.the_side_is_the_fitting_sign_when_rule_and_servitude_are_both_excluded head foot side selected dominates servesAsSlave possibilities h f intent
  exact ⟨picked,fun eq => intent.1 (eq.symm ▸ h),fun eq => intent.2 (eq.symm ▸ f)⟩

/-- ST I. 92.3, co. The side of Christ in John. -/
theorem the_two_signs_named_at_the_one_opened_side_can_share_a_source_while_having_distinct_sacramental_effects
    (Source Sign Effect : Type)
    (side : Source)
    (blood water : Sign)
    (redemption cleansing : Effect)
    (flows : Sign → Source)
    (means : Sign → Effect)
    (institutes : Source → Sign → Prop)
    (origin : flows blood = side ∧ flows water = side)
    (gifts : means blood = redemption ∧ means water = cleansing)
    (distinct : redemption ≠ cleansing)
    (institution : institutes side blood ∧ institutes side water)
    : (flows blood = flows water ∧ blood ≠ water) ∧ (means blood ≠ means water ∧ institutes side blood ∧ institutes side water) := by
  have joint := Lombard.the_opened_side_signifies_the_church_through_two_distinct_sacramental_effects side blood water redemption cleansing flows means institutes origin gifts distinct institution
  exact ⟨⟨joint.1,joint.2.1⟩,fun eq => distinct (gifts.1.symm.trans (eq.trans gifts.2)),institution⟩

/-- ST I. 92.3, ad 1 The claimed third option. -/
theorem the_hypothesis_of_more_dimensions_in_unchanged_material_satisfies_the_very_definition_of_rarefaction
    (Process : Type)
    (growth : Process)
    (moreSize constantMatter rarefied added : Process → Prop)
    (size : moreSize growth)
    (alternatives : ∀ p, ¬ added p → constantMatter p)
    (meaning : ∀ p, constantMatter p → moreSize p → rarefied p)
    (ordinaryDensity : ¬ rarefied growth)
    : ¬ (¬ added growth ∧ moreSize growth) ∧ added growth := by
  have no := fun unchanged => ordinaryDensity (meaning _ (alternatives _ unchanged) size)
  exact ⟨fun pair => no pair.1,Classical.byContradiction no⟩

/-- ST I. 92.3, ad 1 Where Aquinas departs from the Master. -/
theorem the_material_to_which_more_is_added_can_name_the_result_even_when_its_quantity_is_smaller
    (Portion : Type)
    (initial extra : Portion)
    (amount : Portion → Nat)
    (starting named : Portion → Prop)
    (start : starting initial ∧ ¬ starting extra)
    (relative : amount initial < amount extra)
    (naming : ∀ p, named p ↔ starting p)
    : (named initial ∧ ¬ named extra) ∧ ¬ (∀ x y, amount x < amount y → ¬ named x) := by
  have title := (naming _).mpr start.1
  exact ⟨⟨title,fun yes => start.2 ((naming _).mp yes)⟩,fun law => law _ _ relative title⟩

/-- ST I. 92.3, ad 2 The individual and the principle of the species. -/
theorem the_loss_of_something_needed_for_generation_can_leave_every_requirement_for_individual_integrity_satisfied
    (Part : Type)
    (rib : Part)
    (retained essential generative : Part → Prop)
    (withdrawn : ¬ retained rib)
    (source : generative rib)
    (intact : ∀ p, essential p → retained p)
    : (generative rib ∧ ¬ essential rib) ∧ ¬ (∃ p, essential p ∧ ¬ retained p) := by
  exact ⟨⟨source,fun required => withdrawn (intact _ required)⟩,fun ⟨p,required,missing⟩ => missing (intact _ required)⟩

/-- ST I. 92.3, ad 3 The reply carried over to the third objection. -/
theorem the_painless_example_of_a_generative_separation_blocks_the_claim_that_separation_as_such_always_hurts
    (Event : Type)
    (seed removal : Event)
    (separation painless canBePainless : Event → Prop)
    (analogy : separation seed ∧ painless seed)
    (nature : ∀ e, painless e → canBePainless e)
    (power : canBePainless seed → canBePainless removal)
    : ¬ (∀ e, separation e → ¬ painless e) ∧ canBePainless removal := by
  exact ⟨fun every => every _ analogy.1 analogy.2,power (nature _ analogy.2)⟩

end Aquinas.Prima
