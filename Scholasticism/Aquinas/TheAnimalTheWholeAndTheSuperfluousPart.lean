import Scholasticism.Aquinas.MoralSorrowCauses
import Scholasticism.Aquinas.UndividedBeingAndNumber
import Scholasticism.Aquinas.MoralDelightCauses

namespace Aquinas.TheAnimalTheWholeAndTheSuperfluousPart

/-- The relevant unity is the cohesion on which the whole's existence
under this form depends. Dissolution can remove the whole as such
even when something material survives that dissolution. -/
theorem the_loss_of_constitutive_unity_can_destroy_the_whole_without_annihilating_every_part
    {T : Type} (before after : T) (united whole materialRemains : T → Prop)
    (form : ∀ t, whole t ↔ united t) (intact : united before) (dissolved : ¬ united after)
    (parts : materialRemains after) :
    (whole before ∧ ¬ whole after ∧ materialRemains after) ∧ ¬ (∀ t, materialRemains t → whole t) := by
  have change := Prima.dissolution_of_the_unity_of_a_composite_ends_the_being_of_the_whole_in_that_form
    T before after united whole form intact dissolved
  exact ⟨⟨change.1,change.2,parts⟩,fun all => change.2 (all after parts)⟩

/-- It is unity required for a thing's perfection that the argument
makes desirable. Its apprehended loss can hurt even though an
incidental addition fails to be desired in the same manner. -/
theorem appetite_for_constitutive_unity_explains_pain_at_its_loss_without_making_every_union_desirable
    {G : Type} (due incidental : G) (joins essential perfects desired lossPainful : G → Prop)
    (principle : essential due) (mereAddition : joins incidental ∧ ¬ desired incidental)
    (constitutes : ∀ g, essential g → perfects g) (seeks : ∀ g, perfects g → desired g)
    (feltLoss : ∀ g, desired g → lossPainful g) :
    (desired due ∧ lossPainful due) ∧ ¬ (∀ g, joins g → desired g) := by
  have grief := MoralSorrowCauses.loss_of_unity_as_cause_of_sorrow essential perfects desired lossPainful
    due principle constitutes seeks feltLoss
  exact ⟨⟨seeks due (constitutes due principle),grief⟩,fun all => mereAddition.2 (all incidental mereAddition.1)⟩

/-- Augustine infers an inclination of the animal from the living
soul's resistance to felt division. The mere occurrence of division
in something insensible would not give the same sign. -/
theorem an_animals_felt_resistance_to_division_supplies_a_sign_absent_from_mere_divisibility
    {B : Type} (living inert : B) (division feels resists seeksCohesion : B → Prop)
    (wound : division living ∧ feels living) (cut : division inert ∧ ¬ feels inert)
    (reaction : ∀ b, division b → feels b → resists b)
    (sign : ∀ b, resists b → seeksCohesion b) :
    (resists living ∧ seeksCohesion living) ∧ ¬ (∀ b, division b → feels b) := by
  have response := reaction living wound.1 wound.2
  exact ⟨⟨response,sign living response⟩,fun all => cut.2 (all inert cut.1)⟩

/-- A meal can replenish a bodily lack. Pleasant knowing or sensing
need not replenish such a lack, and another intake after satiety may
overshoot the organism's due measure. -/
theorem nourishment_does_not_make_all_pleasure_repletion_or_every_repletion_pleasant
    {A : Type} (meal learning extra : A) (fills pleasant fromDeficiency : A → Prop)
    (nourished : fills meal ∧ pleasant meal) (knowing : pleasant learning ∧ ¬ fromDeficiency learning)
    (sated : fills extra ∧ ¬ pleasant extra) :
    (∃ a, fills a ∧ pleasant a) ∧ ¬ (∀ a, pleasant a → fromDeficiency a) ∧
      ¬ (∀ a, fills a → pleasant a) :=
  ⟨⟨meal,nourished⟩,fun all => knowing.2 (all learning knowing.1),fun all => sated.2 (all extra sated.1)⟩

/-- Ad 2 gives two ways a separation may please. Removal of what is
excessive restores the due measure. A separation may also be attended
by a union between a sense and its sensible object. -/
theorem removing_a_surplus_and_sensing_a_separation_give_two_reasons_for_finding_it_welcome
    {P G : Type} (p : P) (surplus perceived : G) (excess restores welcomes : P → G → Prop)
    (separates joinsToSense : G → Prop) (first : separates surplus ∧ excess p surplus)
    (order : ∀ x y, excess x y → restores x y) (good : ∀ x y, restores x y → welcomes x y)
    (second : separates perceived ∧ joinsToSense perceived) (sense : ∀ g, joinsToSense g → welcomes p g) :
    (welcomes p surplus ∧ welcomes p perceived) ∧ ¬ (∀ g, separates g → ¬ welcomes p g) := by
  have relieved := MoralDelightCauses.change_can_restore_due_measure excess restores welcomes p surplus first.2 order good
  exact ⟨⟨relieved,sense perceived second.2⟩,fun all => all surplus first.1 relieved⟩

/-- Ad 3. The object removed is harmful because it damages a due unity.
Removal sought for the sake of that unity cannot on that account hold
explanatory priority over the unity for whose sake it is sought. -/
theorem seeking_separation_from_a_corrupting_thing_can_depend_on_love_of_the_unity_preserved
    {A : Type} (union removal : A) (protects forSake priority : A → A → Prop)
    (protect : protects removal union) (motive : ∀ x y, protects x y → forSake x y)
    (order : ∀ x y, forSake x y → priority y x) (asymmetric : ∀ x y, priority x y → ¬ priority y x) :
    (protects removal union ∧ priority union removal) ∧ ¬ priority removal union := by
  obtain ⟨rank,noReverse⟩ := MoralSorrow.pursuit_of_good_prior_to_avoidance
    forSake priority union removal (motive removal union protect) order asymmetric
  exact ⟨⟨protect,rank⟩,noReverse⟩

/-- Apply the account of frustrated appetite to a whole whose good
consists in the union of its constitutive parts. The identification of
that union as perfective is the metaphysical premise in the respondeo. -/
theorem thwarting_the_unity_in_which_a_wholes_good_consists_can_grieve_the_living_subject
    {P G E : Type} (p : P) (unity : G) (injury : E)
    (constitutive good wants : P → G → Prop) (damages prevents : E → G → Prop)
    (repugnant grieves : P → E → Prop) (whole : constitutive p unity)
    (perfection : ∀ a g, constitutive a g → good a g) (appetite : ∀ a g, good a g → wants a g)
    (wound : damages injury unity) (division : ∀ e g, damages e g → prevents e g)
    (opposition : ∀ a g e, wants a g → prevents e g → repugnant a e)
    (felt : ∀ a e, repugnant a e → grieves a e) :
    wants p unity ∧ grieves p injury := by
  have inclination := appetite p unity (perfection p unity whole)
  have pain := MoralSorrowCauses.thwarted_desire_can_cause_sorrow wants prevents repugnant grieves
    p unity injury inclination (division injury unity wound) opposition felt
  exact ⟨inclination,pain⟩


end Aquinas.TheAnimalTheWholeAndTheSuperfluousPart
