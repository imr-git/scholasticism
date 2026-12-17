import Scholasticism.Aquinas.Paradise
import Scholasticism.Aquinas.LossOfProtectionAndTheTwoTimesOfRestoration

namespace Aquinas.MaterialCorruptibilityAndTheGoodConservedByNature

/-- I-II.85.6, arg. 1. The argument appeals to the Aristotelian distinction of the corruptible and the incorruptible in genus and to human membership among animals. -/
theorem the_inference_from_membership_in_the_same_animal_genus_depends_on_corruptibility_being_common_at_that_level
    {B G : Type}
    (human animal : B)
    (genus : B → G)
    (corruptible : B → Prop)
    (common : genus human = genus animal)
    (exampleBody : corruptible animal)
    (genusRule : ∀ x y, genus x = genus y → corruptible y → corruptible x) :
    corruptible human := genusRule _ _ common exampleBody

/-- I-II.85.6, arg. 2. The objector infers corruptibility from the composition of the body out of contraries. This material premise differs from the sustaining action of a higher cause. -/
theorem a_human_body_containing_mutually_opposed_material_principles_has_an_internal_basis_of_dissolution_on_the_physical_premise
    {B : Type}
    (body : B)
    (contraryParts internalPrinciple corruptible : B → Prop)
    (composition : contraryParts body)
    (conflict : ∀ b, contraryParts b → internalPrinciple b)
    (dissolution : ∀ b, internalPrinciple b → corruptible b) :
    internalPrinciple body ∧ corruptible body := by
  have i := conflict _ composition
  exact ⟨i,dissolution _ i⟩

/-- I-II.85.6, arg. 3. In the inherited physiology heat expends moisture while preserving life. The consequence of corruption requires an eventual deficit and is reconstructed only on these historical assumptions. -/
theorem the_historical_heat_and_moisture_account_needs_the_further_premise_that_the_material_loss_cannot_always_be_repaired
    {B : Type}
    (body : B)
    (heatActive expenditure eventualDeficit corruptible : B → Prop)
    (life : heatActive body)
    (consumption : ∀ b, heatActive b → expenditure b)
    (limit : ∀ b, expenditure b → eventualDeficit b)
    (corruption : ∀ b, eventualDeficit b → corruptible b) :
    expenditure body ∧ corruptible body := by
  have e := consumption _ life
  exact ⟨e,corruption _ (limit _ e)⟩

/-- I-II.85.6, s. c. 1. Wisdom 1:13 denies that God made death and rejoices in destruction. The counterargument takes natural to mean made in the person by God. This is the sense investigated in the reply. -/
theorem the_wisdom_text_excludes_death_as_a_good_positively_intended_for_the_creature_under_the_proposed_sense_of_natural
    {G : Type}
    (death : G)
    (madeAsGood naturalInThisSense : G → Prop)
    (wisdom : ¬ madeAsGood death)
    (making : ∀ g, naturalInThisSense g → madeAsGood g) :
    ¬ naturalInThisSense death := fun n => wisdom (making _ n)

/-- I-II.85.6, s. c. 2. The second counterargument restricts natural to what befits the individual. The penal aspect of mortality is then relevant to that description. -/
theorem a_penalty_can_be_contrary_to_the_individuals_good_even_when_the_material_basis_of_corruption_is_present
    {C : Type}
    (death : C)
    (penalty harmful fitting : C → Prop)
    (penal : penalty death)
    (deprivation : ∀ c, penalty c → harmful c)
    (individual : ∀ c, harmful c → ¬ fitting c) :
    harmful death ∧ ¬ fitting death := by
  have h := deprivation _ penal
  exact ⟨h,individual _ h⟩

/-- I-II.85.6, s. c. 3. The third counterargument compares the rational soul and everlasting beatitude with the body. Its inference requires the body to follow the form in every respect relevant to permanence. -/
theorem the_argument_from_an_incorruptible_form_to_an_incorruptible_body_needs_unqualified_conformity_of_matter_to_form
    {F B : Type}
    (soul : F)
    (body : B)
    (enduringForm : F → Prop)
    (enduringBody : B → Prop)
    (proportioned : B → F → Prop)
    (rational : enduringForm soul)
    (human : proportioned body soul)
    (transport : ∀ b f, proportioned b f → enduringForm f → enduringBody b) :
    enduringBody body := transport _ _ human rational

/-- I-II.85.6, co.. The earlier Prima supplies the model of bodily preservation conditional on an endowment. Particular nature seeks conservation, while the material constitution leaves dissolution possible. Aquinas attributes the original protection to God. -/
theorem the_body_can_be_preserved_under_its_original_endowment_while_its_constituents_remain_corruptible_and_its_form_directs_it_to_life
    {P : Type}
    (adam : P)
    (obedient endowed preserved dissoluble seeksLife : P → Prop)
    (order : obedient adam)
    (gift : endowed adam)
    (matter : dissoluble adam)
    (protection : ∀ p, obedient p → endowed p → preserved p)
    (particular : seeksLife adam) :
    ((preserved adam ∧ dissoluble adam) ∧ seeksLife adam) ∧ ¬ (∀ p, preserved p → ¬ dissoluble p) := by
  have r := Aquinas.Prima.conditional_preservation_differs_from_intrinsic_indissolubility P adam obedient endowed preserved dissoluble order gift matter protection
  exact ⟨⟨r,particular⟩,fun all => all _ r.1 r.2⟩

end Aquinas.MaterialCorruptibilityAndTheGoodConservedByNature
