import Scholasticism.Aquinas.MoralBeatitudes

namespace Aquinas.TheChildCalledHappyAndTheHearersOnThePlain

/-- I-II.69.1 arg. 1 and ad 1. A single blessed act can be attributed to habits in the two readings while remaining distinct from each habit which elicits it. -/
theorem attributing_an_act_to_a_gift_or_virtue_does_not_identify_the_act_with_its_principle
    {X : Type} (act habit : X → Prop) (issues : X → X → Prop) (work gift virtue : X)
    (performed : act work) (principles : habit gift ∧ habit virtue)
    (readings : issues work gift ∧ issues work virtue) (distinct : ∀ x, act x → ¬ habit x) :
    (issues work gift ∧ work ≠ gift) ∧ (issues work virtue ∧ work ≠ virtue) := by
  have limit := distinct work performed
  exact ⟨⟨readings.1, fun eq => limit (eq.symm ▸ principles.1)⟩,
    ⟨readings.2, fun eq => limit (eq.symm ▸ principles.2)⟩⟩

/-- I-II.69.1 arg. 2 and ad 2. Completeness of rational or divine principles of rectification does not place the right act among the habits. -/
theorem two_rules_can_exhaust_rectifying_habits_without_exhausting_what_is_rightly_done : ∃ (habit reason divine right : Nat → Prop),
    (∀ x, habit x ↔ reason x ∨ divine x) ∧ reason 0 ∧ divine 1 ∧
    right 2 ∧ ¬ habit 2 ∧ ¬ (∀ x, right x → reason x ∨ divine x) := by
  refine ⟨fun x => x = 0 ∨ x = 1, fun x => x = 0, fun x => x = 1, fun x => x = 2,
    fun _ => Iff.rfl, rfl, rfl, rfl, by decide, ?_⟩
  exact fun all => (by decide : ¬ ((2 : Nat) = 0 ∨ 2 = 1)) (all 2 rfl)

/-- I-II.69.1 s.c. A named beatitude outside the two kinds of habit suffices to disprove classification of every beatitude as one of those habits. -/
theorem poverty_mourning_or_peace_suffices_to_refute_identification_of_the_whole_list_with_habits
    {X : Type} (named virtue gift : X → Prop) (peace : X)
    (included : named peace) (outside : ¬ virtue peace ∧ ¬ gift peace) :
    ¬ (∀ b, named b → virtue b ∨ gift b) ∧ ∃ b, named b ∧ ¬ (virtue b ∨ gift b) := by
  have excludes : ¬ (virtue peace ∨ gift peace) := fun h => h.elim outside.1 outside.2
  exact ⟨fun all => excludes (all peace included), peace, included, excludes⟩

/-- I-II.69.1 co. A fitting operation approaches the end, thereby warrants hope and admits the anticipatory predicate blessed. The same result admits the explicit exclusion of present enjoyment. -/
theorem an_act_may_ground_hope_of_happiness_while_enjoyment_of_its_end_is_still_to_come
    {A : Type} (operation advances groundsHope calledBlessed enjoys : A → Prop)
    (a : A) (acts : operation a ∧ advances a) (fitting : ∀ x, advances x → groundsHope x)
    (speech : ∀ x, groundsHope x → calledBlessed x) (unseen : ¬ enjoys a) :
    (calledBlessed a ∧ ¬ enjoys a) ∧ ¬ (∀ x, calledBlessed x → enjoys x) := by
  have result := MoralBeatitudes.beatitudes_are_acts_approaching_the_end
    operation advances groundsHope calledBlessed a acts fitting speech
  exact ⟨⟨result.2, unseen⟩, fun all => unseen (all a result.2)⟩

/-- I-II.69.1 co. Aristotle’s child is called happy in view of what others hope for the child. That description leaves open whether the child already exercises the activity by which an adult advances. -/
theorem hoping_for_a_child_is_compatible_with_the_child_not_yet_performing_the_act : ∃ (hopesFor : Bool → Bool → Prop) (acts : Bool → Prop),
    hopesFor true false ∧ ¬ acts false ∧ ¬ (∀ p child, hopesFor p child → acts child) :=
  ⟨fun observer child => observer = true ∧ child = false, fun p => p = true,
    ⟨rfl, rfl⟩, Bool.noConfusion, fun h => Bool.noConfusion (h true false ⟨rfl,rfl⟩)⟩

/-- I-II.69.1 ad 1. The crowd on the plain and the direct address to disciples can both be present on Luke’s evidence. Assigning different audiences a pedagogical significance does not require excluding disciples from Luke. -/
theorem luke_can_address_disciples_in_the_presence_of_a_crowd
    {P : Type} (present addressed disciple : P → Prop) (hearer bystander : P)
    (direct : addressed hearer ∧ disciple hearer) (heard : ∀ p, addressed p → present p)
    (crowd : present bystander ∧ ¬ disciple bystander) :
    (∃ p, present p ∧ disciple p) ∧ (∃ p, present p ∧ ¬ disciple p) ∧
    ¬ (∀ p, addressed p → ¬ disciple p) :=
  ⟨⟨hearer, heard _ direct.1, direct.2⟩, ⟨bystander, crowd⟩, fun h => h hearer direct.1 direct.2⟩

/-- I-II.69.1 arg. 3 and ad 3. Meekness names an act of the habit in Matthew. The material range of the gifts includes the corresponding virtue’s object, without making one of these habits the act. -/
theorem meekness_can_name_the_act_and_both_habits_can_concern_its_matter
    {A H M : Type} (actOf : A → H → Prop) (matter : A → M) (concerns : H → M → Prop)
    (a : A) (virtue gift : H) (elicited : actOf a virtue)
    (scope : ∀ x h, actOf x h → concerns h (matter x))
    (sharedScope : ∀ obj, concerns virtue obj → concerns gift obj) :
    concerns virtue (matter a) ∧ concerns gift (matter a) :=
  ⟨scope a virtue elicited, sharedScope _ (scope a virtue elicited)⟩

/-- I-II.69.1 co., applying I-II.68.2. To the extent that an act is ordered to inheriting the supernatural end, it presupposes divine leading and receptivity. Ordinary moral habit alone need not satisfy the condition. -/
theorem acts_directed_toward_eternal_happiness_presuppose_the_readiness_for_divine_leading
    {P : Type} (inherits led receptive rational : P → Prop) (p learner : P)
    (heir : inherits p) (direction : ∀ x, inherits x → led x)
    (response : ∀ x, led x → receptive x) (moral : rational learner) (limit : ¬ receptive learner) :
    receptive p ∧ (rational learner ∧ ¬ inherits learner) ∧ ¬ (∀ x, rational x → inherits x) := by
  have requires := fun x hx => MoralGifts.divine_leading_requires_receptivity_to_the_spirit
    inherits led receptive x hx direction response
  have out : ¬ inherits learner := fun hx => limit (requires learner hx)
  exact ⟨requires p heir, ⟨moral, out⟩, fun all => out (all learner moral)⟩

end Aquinas.TheChildCalledHappyAndTheHearersOnThePlain
