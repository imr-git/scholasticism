import Scholasticism.Aquinas.MoralConditions
import Scholasticism.Aquinas.ApprehensionAndFruition

namespace Aquinas.DelightAndItsObject

/-- I-II.4.1 arg. 1 and ad 1. Receiving the whole reward can entail a
    state of the recipient without another item being paid as reward. -/
theorem payment_of_one_entire_reward_can_entail_repose_without_a_second_payment {P G : Type}
    (p : P) (vision : G) (awarded : P → G → Prop) (rests delights : P → Prop)
    (paid : awarded p vision) (whole : ∀ g, awarded p g → g = vision)
    (settled : ∀ x, awarded x vision → rests x) (joy : ∀ x, rests x → delights x) :
    delights p ∧ ¬ ∃ g, awarded p g ∧ g ≠ vision :=
  ⟨joy _ (settled _ paid), fun ⟨g, given, other⟩ => other (whole g given)⟩

/-- I-II.4.1 arg. 2 and ad 2. The objector needs a good still lacking
    to infer insufficiency. Vision itself supplies the ground of joy. -/
theorem vision_entails_its_joy_and_excludes_a_lack_of_that_joy {P : Type}
    (p : P) (sees rests rejoices lacksJoy : P → Prop) (vision : sees p)
    (good : ∀ x, sees x → rests x) (delight : ∀ x, rests x → rejoices x)
    (lack : ∀ x, lacksJoy x → ¬ rejoices x) :
    rejoices p ∧ ¬ lacksJoy p := by
  have joy := delight p (good p vision)
  exact ⟨joy, fun h => lack p h joy⟩

/-- I-II.4.1 arg. 3 and ad 3. Enjoying the very activity sustains it.
    A distracting enjoyment provides a witness to a different effect. -/
theorem pleasure_proper_to_an_operation_and_a_distracting_pleasure_have_distinct_effects
    {J A : Type} (proper foreignJoy : J) (act : A)
    (enjoysIn drawsAway sustains hinders : J → A → Prop)
    (attentive perseveres : J → A → Prop)
    (own : enjoysIn proper act) (competes : drawsAway foreignJoy act)
    (practice : ∀ j a, enjoysIn j a → attentive j a ∧ perseveres j a)
    (strength : ∀ j a, attentive j a → perseveres j a → sustains j a)
    (distraction : ∀ j a, drawsAway j a → hinders j a)
    (incompatible : ∀ j a, sustains j a → ¬ hinders j a) :
    sustains proper act ∧ hinders foreignJoy act ∧ proper ≠ foreignJoy ∧
      ¬ (∀ j, hinders j act) := by
  obtain ⟨attention, persistence⟩ := practice _ _ own
  have stable := strength _ _ attention persistence
  have unobstructed := incompatible _ _ stable
  have impeded := distraction _ _ competes
  exact ⟨stable, impeded, fun e => unobstructed (e ▸ impeded), fun all => unobstructed (all proper)⟩

/-- I-II.4.1 ad 3. The second impediment concerns what the judgment is
    about. Distraction is not needed to explain this disparity. -/
theorem contrariety_to_practical_reason_can_affect_prudent_estimation_more_than_speculation
    {J : Type} (j : J) (sensual opposesReason : J → Prop)
    (practicalLoss speculativeLoss : J → Nat) (pleasure : sensual j) (contrary : opposesReason j)
    (conflict : ∀ x, sensual x → opposesReason x → speculativeLoss x < practicalLoss x) :
    practicalLoss j ≠ speculativeLoss j ∧ ¬ (∀ x, practicalLoss x ≤ speculativeLoss x) := by
  have more := conflict _ pleasure contrary
  exact ⟨(Nat.ne_of_lt more).symm, fun all => Nat.not_le_of_gt more (all j)⟩

/-- I-II.4.1 s.c. Augustine specifies the object of joy. Merely taking
    pleasure in something cannot supply that specification. -/
theorem augustines_joy_in_truth_requires_an_intentional_object {P G : Type}
    (p : P) (happy : P → Prop) (rejoices : P → G → Prop) (truth : G → Prop)
    (augustine : ∀ x, happy x → ∃ g, truth g ∧ rejoices x g)
    (withoutTruth : ∀ g, rejoices p g → ¬ truth g) :
    ¬ happy p := by
  intro h
  obtain ⟨g, trueGood, joy⟩ := augustine p h
  exact withoutTruth g joy trueGood

/-- I-II.4.1 co. A consequence may be indispensable although it does
    not prepare or cause the vision. The reverse exclusion uses the
    asymmetry of the stipulated explanatory relation. -/
theorem necessary_accompaniment_can_follow_the_operation_which_explains_it {P A : Type}
    (p : P) (vision joy : A) (happy possesses rests delights : P → Prop)
    (attains : ∀ x, happy x → possesses x) (supreme : ∀ x, possesses x → rests x)
    (settled : ∀ x, rests x → delights x) (h : happy p)
    (explains : A → A → Prop) (cause : explains vision joy)
    (strict : ∀ a b, explains a b → ¬ explains b a) :
    delights p ∧ (∀ x, ¬ delights x → ¬ happy x) ∧ ¬ explains joy vision ∧ vision ≠ joy := by
  have follows := Aquinas.MoralConditions.delight_accompanies_happiness
    happy possesses rests delights
  have reverse := strict _ _ cause
  have priority : ¬ explains joy vision ∧ vision ≠ joy :=
    ⟨reverse, fun eq => reverse (eq ▸ cause)⟩
  exact ⟨follows p attains supreme settled h,
    fun x noJoy blessed => noJoy (follows x attains supreme settled blessed), priority⟩

/-- I-II.4.2 arg. 1 and ad 1. An excellence which follows the already
    specified act differs from what constitutes it in its species. -/
theorem a_consequent_perfection_of_an_operation_need_not_constitute_its_species {A : Type}
    (act grace : A) (perfects follows constitutes : A → A → Prop)
    (ornament : perfects grace act) (consequent : follows grace act)
    (constitutive : ∀ x y, constitutes x y → ¬ follows x y) :
    perfects grace act ∧ ¬ constitutes grace act ∧ ¬ (∀ x y, perfects x y → constitutes x y) := by
  have distinct := fun c => constitutive _ _ c consequent
  exact ⟨ornament, distinct, fun all => distinct (all _ _ ornament)⟩

/-- I-II.4.2 arg. 2 and ad 2. The agent's incentive and the reason
    for instituting that incentive can order the same pair oppositely. -/
theorem an_animals_incentive_and_the_institution_of_that_incentive_have_different_ends
    {A : Type} (act pleasure : A) (pursuedFor institutedFor : A → A → Prop)
    (incentive : pursuedFor act pleasure) (preservation : institutedFor pleasure act)
    (order : ∀ x y, institutedFor x y → ¬ institutedFor y x) :
    pursuedFor act pleasure ∧ institutedFor pleasure act ∧
    ¬ (∀ x y, pursuedFor x y → institutedFor x y) :=
  ⟨incentive, preservation, fun transfer => order _ _ preservation (transfer _ _ incentive)⟩

/-- I-II.4.2 arg. 3. Even a one-to-one correspondence between pairs
    need not preserve their order of excellence. -/
theorem the_rank_of_charity_over_faith_requires_a_rank_preserving_correspondence :
    ∃ (corresponds : Bool → Bool) (higher : Bool → Bool → Prop),
      (∀ x y, corresponds x = corresponds y → x = y) ∧ higher true false ∧ ¬ higher (corresponds true) (corresponds false) := by
  refine ⟨Bool.not, fun x y => x = true ∧ y = false, ?_, ⟨rfl, rfl⟩, ?_⟩
  · intro x y h
    cases x <;> cases y <;> simp_all
  · simp

/-- I-II.4.2 s.c. and co. The causal maxim is a further premise about
    excellence; explanatory asymmetry by itself yields only direction. -/
theorem the_causal_maxim_places_vision_above_the_repose_it_explains {A : Type}
    (vision joy : A) (explains better : A → A → Prop) (cause : explains vision joy)
    (strict : ∀ x y, explains x y → ¬ explains y x)
    (maxim : ∀ x y, explains x y → better x y) :
    better vision joy ∧ ¬ explains joy vision ∧ vision ≠ joy :=
  ⟨maxim _ _ cause, Aquinas.MoralConditions.vision_explains_repose explains vision joy cause strict⟩

/-- I-II.4.2 co. The earlier argument concerning the first object of
    will rules out the proposal to seek the good ultimately for repose. -/
theorem repose_as_an_elicited_act_cannot_replace_the_good_as_first_object {G : Type}
    (good rest : G) (elicited : G → Prop) (objectPrior : G → G → Prop)
    (needsObject : ∀ a, elicited a → ∃ x, objectPrior x a)
    (first : ¬ ∃ x, objectPrior x good) (willAct : elicited rest) :
    rest ≠ good ∧ ∃ x, objectPrior x rest := by
  have notAct := Aquinas.ApprehensionAndFruition.the_first_object_of_a_power_cannot_be_its_elicited_act_under_the_order_of_objects
    good elicited objectPrior needsObject first
  exact ⟨fun e => notAct (e ▸ willAct), needsObject rest willAct⟩

/-- I-II.4.2 ad 3. The good loved is made present through vision.
    Love's subsequent joy requires attainment of that same good. -/
theorem charity_rejoices_in_the_same_beloved_good_that_vision_makes_present {P G : Type}
    (p : P) (g : G) (loves sees present rejoices : P → G → Prop)
    (love : loves p g) (vision : sees p g) (attainment : ∀ x a, sees x a → present x a)
    (fruition : ∀ x a, loves x a → present x a → rejoices x a)
    (presupposes : ∀ x a, rejoices x a → present x a) :
    present p g ∧ rejoices p g ∧ (∀ x a, ¬ present x a → ¬ rejoices x a) := by
  have attained := attainment _ _ vision
  exact ⟨attained, fruition _ _ love attained, fun x a absent joy => absent (presupposes _ _ joy)⟩

/-- I-II.4.1 co. All states in this example agree about the joint
    presence of two things. Their explanatory orders can still differ. -/
theorem cooccurrence_in_every_state_cannot_select_the_explanatory_direction :
    ∃ (occurs : Bool → Bool → Prop) (first second : Bool → Bool → Prop),
      (∀ s, occurs s true ↔ occurs s false) ∧ occurs true true ∧ ¬ occurs false true ∧
      first true false ∧ ¬ first false true ∧ second false true ∧ ¬ second true false := by
  refine ⟨fun s _ => s = true, fun x y => x = true ∧ y = false,
    fun x y => x = false ∧ y = true, ?_⟩
  simp

/-- I-II.4.2 ad 2. A case outside the sensible presentation shows why
    an account of a particular attraction does not exhaust good in common. -/
theorem a_good_apprehended_without_a_pleasant_sensible_presentation_separates_two_criteria
    {G : Type} (g : G) (good pleasantAsSensed intellectuallyEligible sensiblyEligible : G → Prop)
    (worth : good g) (presentation : ¬ pleasantAsSensed g)
    (intellect : ∀ x, good x → intellectuallyEligible x)
    (sense : ∀ x, sensiblyEligible x → pleasantAsSensed x) :
    intellectuallyEligible g ∧ ¬ sensiblyEligible g ∧
      ¬ (∀ x, intellectuallyEligible x → sensiblyEligible x) := by
  have rational := intellect _ worth
  have other := fun h => presentation (sense _ h)
  exact ⟨rational, other, fun transfer => other (transfer _ rational)⟩

end Aquinas.DelightAndItsObject
