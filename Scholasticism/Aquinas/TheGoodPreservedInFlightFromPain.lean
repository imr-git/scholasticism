import Scholasticism.Aquinas.MoralSorrow
import Scholasticism.Aquinas.Evil
import Scholasticism.Aquinas.TheBelovedPresentAndAbsent

namespace Aquinas.TheGoodPreservedInFlightFromPain

/-- I-II.35.6, first reason. A privation removes a due good and still
requires some good in its subject. This puts a bound on what can be
repugnant, while complete accord with a good is possible. -/
theorem a_loss_can_leave_a_real_good_in_its_subject_while_a_fitting_good_can_agree_in_every_respect
    {E F : Type} (lacks retains : E → F → Prop) (due root : F) (privation : E → Prop)
    (intact injured : E) (whole : ∀ f, retains intact f) (damage : privation injured)
    (opposite : ∀ x, privation x → lacks x due) (subject : ∀ x, privation x → retains x root)
    (exclusion : ∀ x f, lacks x f → ¬ retains x f) :
    (∃ x, ∀ f, retains x f) ∧ (¬ retains injured due ∧ retains injured root) ∧
      ¬ (∃ x, privation x ∧ ∀ f, ¬ retains x f) := by
  have remaining := Prima.the_underlying_good_persists_while_privation_remains E F lacks retains
    due root privation opposite subject exclusion
  exact ⟨⟨intact,whole⟩,remaining injured damage,fun ⟨x,h,allLost⟩ => allLost root (remaining x h).2⟩

/-- Second reason. The end for which evil is avoided gives a priority
in the order of explanation. To infer greater intrinsic inclination
one must add the comparison between what is sought through itself and
what is sought for the sake of another. -/
theorem avoidance_for_the_sake_of_a_good_yields_a_priority_inclination_only_with_the_comparative_premise
    {A : Type} (forSakeOf prior : A → A → Prop) (natural : A → Nat)
    (pursuit flight : A) (privation : forSakeOf flight pursuit)
    (order : ∀ x y, forSakeOf x y → prior y x) (asymmetry : ∀ x y, prior x y → ¬ prior y x)
    (comparison : ∀ x y, prior x y → natural y < natural x) :
    natural flight < natural pursuit ∧ ¬ prior flight pursuit := by
  obtain ⟨first,notReverse⟩ := MoralSorrow.pursuit_of_good_prior_to_avoidance
    forSakeOf prior pursuit flight privation order asymmetry
  exact ⟨comparison pursuit flight first,notReverse⟩

/-- Common conduct in a situation threatening the good of life can
reverse the order of actual choices for every animal in that situation
without reversing the order of the two inclinations in themselves. -/
theorem even_universal_flight_from_threats_to_life_does_not_establish_an_unqualified_ranking :
    ∃ (observed : Bool → Bool → Nat) (intrinsic : Bool → Nat),
      (∀ animal, observed animal false < observed animal true) ∧ intrinsic true < intrinsic false ∧
        ¬ (∀ x y, (∀ animal, observed animal x < observed animal y) → intrinsic x < intrinsic y) := by
  refine ⟨fun _ flight => if flight then 2 else 1, fun flight => if flight then 1 else 2, ?_⟩
  exact ⟨fun _ => by change (1 : Nat) < 2; decide,by decide,fun h => (by decide : ¬ ((2 : Nat) < 1)) (h false true (fun _ => by change (1 : Nat) < 2; decide))⟩

/-- Augustine's independent comparison in De Trinitate X concerns the
manifestation of love by need. A change in how promptly love is felt
can occur without reversing an order of origin. -/
theorem need_can_make_love_more_manifest_without_making_lack_the_origin_of_love :
    ∃ (recognized originates : Bool → Nat) (loves manifest : Bool → Prop),
      (∀ state, loves state) ∧ (∀ state, manifest state ↔ recognized state ≤ recognized true) ∧
      manifest true ∧ ¬ manifest false ∧ originates false < originates true := by
  obtain ⟨seen,begins,early,origin,_⟩ := TheBelovedPresentAndAbsent.a_faculty_can_be_named_from_the_more_obvious_effect_of_love
  refine ⟨seen,begins,fun _ => True,fun s => seen s ≤ seen true,fun _ => trivial,fun _ => Iff.rfl,?_⟩
  exact ⟨Nat.le_refl _,Nat.not_le_of_lt early,origin⟩

/-- An injury threatens bodily integrity or life, goods more loved
than this meal. A preference rule comparing the goods at stake explains
foregoing the meal. The conclusion concerns these unequal objects. -/
theorem a_threat_to_life_can_outweigh_food_without_making_every_hurt_worse_than_every_pleasure
    {G : Type} (rank : G → Nat) (life meal lesser : G) (forgo : G → G → Prop)
    (mostLoved : rank meal < rank life) (small : rank lesser < rank meal)
    (choice : ∀ threat offered, forgo threat offered ↔ rank offered < rank threat) :
    forgo life meal ∧ ¬ forgo lesser meal ∧ ¬ (∀ threat, forgo threat meal) := by
  have keep : ¬ forgo lesser meal := fun h => Nat.lt_asymm small ((choice lesser meal).mp h)
  exact ⟨(choice life meal).mpr mostLoved,keep,fun all => keep (all lesser)⟩

/-- The third accidental comparison concerns the extent of the effect.
One grief can impede every enjoyment of the subject, including an
enjoyment other than the one now being weighed against it. -/
theorem one_grief_can_hinder_more_than_the_single_delight_weighed_against_it
    {A : Type} (joy accepts flight : A → Prop) (impedes : A → A → Prop)
    (s first second : A) (two : joy first ∧ joy second) (different : first ≠ second)
    (refusal : flight s) (rest : ∀ a, joy a → accepts a)
    (subject : ∀ a b, flight a → accepts b → impedes a b) :
    (∀ a, joy a → impedes s a) ∧ (impedes s first ∧ impedes s second) ∧
      ¬ (∀ a, impedes s a → a = first) := by
  have general := fun a h => subject s a refusal (rest a h)
  exact ⟨general,⟨general first two.1,general second two.2⟩,
    fun only => different (only second (general second two.2)).symm⟩

/-- Arg. 2 and ad 2. The two comparative profiles Aquinas attributes
to natural and forced motions cannot be the same. Applying the report
about water to appetite would require their identification. -/
theorem intensification_at_the_goal_and_intensification_at_the_start_are_different_profiles
    (intrinsic imposed : Bool → Nat) (towardEnd : intrinsic false < intrinsic true)
    (resistance : imposed true < imposed false) :
    intrinsic ≠ imposed ∧ ¬ (∀ f : Bool → Nat, imposed true < imposed false → f true < f false) := by
  exact ⟨fun same => Nat.lt_asymm towardEnd (same ▸ resistance),
    fun all => Nat.lt_asymm towardEnd (all intrinsic resistance)⟩

/-- Ad 3. Fortitude is compared with temperance at a danger of death.
Within temperance itself the object of praise can be refusing tactile
gratification more than bearing its contrary pain. -/
theorem praise_for_facing_death_and_praise_within_temperance_answer_different_comparisons
    {A : Type} (praise : A → Nat) (standsAtDeath resistsTouch enduresDiscomfort : A)
    (honor : praise resistsTouch < praise standsAtDeath)
    (temperance : praise enduresDiscomfort < praise resistsTouch) :
    praise enduresDiscomfort < praise standsAtDeath ∧
    ¬ (∀ a, a = standsAtDeath ∨ a = enduresDiscomfort → praise resistsTouch < praise a) := by
  exact ⟨Nat.lt_trans temperance honor,fun all => Nat.lt_asymm temperance (all enduresDiscomfort (Or.inr rfl))⟩

/-- The first argument compares possibility of complete accord with the
partial character of every privation. Its inference about inclination
requires a rule taking that modal difference into account. -/
theorem complete_accord_on_the_side_of_good_can_ground_the_first_comparison_of_inclinations
    {E F : Type} (lacks retains : E → F → Prop) (due root : F) (privation : E → Prop)
    (intact injured : E) (whole : ∀ f, retains intact f) (damage : privation injured)
    (opposite : ∀ x, privation x → lacks x due) (subject : ∀ x, privation x → retains x root)
    (exclusion : ∀ x f, lacks x f → ¬ retains x f) (pursuit flight : Nat)
    (comparison : (∃ x, ∀ f, retains x f) → (¬ ∃ x, privation x ∧ ∀ f, ¬ retains x f) →
      flight < pursuit) : flight < pursuit := by
  have limits := a_loss_can_leave_a_real_good_in_its_subject_while_a_fitting_good_can_agree_in_every_respect
    lacks retains due root privation intact injured whole damage opposite subject exclusion
  exact comparison limits.1 limits.2.2

/-- Sensation receives the contrary from without, while appetite tends
from the soul toward an object. Greater sensible prominence of the
injury can therefore coincide with the opposite appetitive priority. -/
theorem sharper_sensation_of_a_hurt_is_consistent_with_intrinsically_stronger_pursuit_of_a_good
    {G : Type} (hurt good : G) (sensible inclination : G → Nat)
    (felt : sensible good < sensible hurt) (aim : inclination hurt < inclination good) :
    (sensible good < sensible hurt ∧ inclination hurt < inclination good) ∧
      ¬ (∀ x y, sensible x < sensible y → inclination x < inclination y) :=
  ⟨⟨felt,aim⟩,fun same => Nat.lt_asymm aim (same good hurt felt)⟩


end Aquinas.TheGoodPreservedInFlightFromPain
