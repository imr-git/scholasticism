import Scholasticism.Aquinas.MoralLoveEffects

namespace Aquinas.WhomPaulHoldsInHisHeart

/-- I-II.28.2 arg. 1, ad 1. In the example of genus and species the
directions of inclusion reverse when we pass from instances to the marks
in the definition. False/true distinguish two instances and two marks. -/
theorem the_species_lies_within_the_genus_in_instances_and_contains_its_defining_mark :
    ∃ genus species genusMark speciesMark : Bool → Prop,
      (∀ x, species x → genus x) ∧ ¬ (∀ x, genus x → species x) ∧
      (∀ m, genusMark m → speciesMark m) ∧ ¬ (∀ m, speciesMark m → genusMark m) := by
  refine ⟨fun _ => True, fun x => x = true, fun m => m = false, fun _ => True,
    fun _ _ => trivial, ?_, fun _ _ => trivial, ?_⟩
  · exact fun all => Bool.noConfusion (all false trivial)
  · exact fun all => Bool.noConfusion (all true trivial)

/-- I-II.28.2 co., ad 2. The known interior feature is the object of
appetitive concern through antecedent apprehension. Seeking that feature
need neither separate it from its bearer nor be an act of division. -/
theorem inquiry_into_a_friends_concern_can_inform_affection_while_the_friend_stays_whole
    {P G : Type} (lover friend : P) (g : G) (knows cares : P → G → Prop)
    (soughtIn : P → P → G → Prop) (presentIn : P → G → Prop)
    (whole : P → Prop) (inquiry : soughtIn lover friend g) (actual : presentIn friend g)
    (attained : ∀ p q a, soughtIn p q a → presentIn q a → knows p a)
    (interested : ∀ a, knows lover a → presentIn friend a → cares lover a)
    (intact : whole friend) :
    (knows lover g ∧ cares lover g) ∧ ¬ (cares lover g → ¬ whole friend) := by
  have known := attained lover friend g inquiry actual
  have concern := interested g known actual
  exact ⟨⟨known, concern⟩, fun divides => divides concern intact⟩

/-- I-II.28.2 co., arg. 3, ad 3. A friend can carry another in his
mind and enter the other's concerns without an answering act by that person.
The two descriptions here are stipulated for the indicated love, and
the counterexample does not deny that friends may also reciprocate. -/
theorem carrying_another_in_ones_heart_and_entering_his_concerns_do_not_entail_requital :
    ∃ loves inHeart entersConcern : Bool → Bool → Prop,
      (∀ a b, loves a b → inHeart b a ∧ entersConcern a b) ∧
      (inHeart true false ∧ entersConcern false true) ∧
      loves false true ∧ ¬ loves true false := by
  let loves : Bool → Bool → Prop := fun a b => a = false ∧ b = true
  exact ⟨loves, fun b a => loves a b, loves, fun _ _ h => ⟨h, h⟩,
    ⟨⟨rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl⟩, fun h => Bool.noConfusion h.1⟩

/-- I-II.28.2 co. Apply the earlier account of friendship twice when
the additional premise of requital is available. Each friend's good can
then give the other a distinct object of concern. -/
theorem requited_friendship_makes_each_friends_good_an_object_of_the_others_concern
    {P G : Type} (first second : P) (g h : G) (friend anotherSelf : P → P → Prop)
    (possesses cares : P → G → Prop) (there : friend first second) (back : friend second first)
    (theirs : possesses second g) (ours : possesses first h)
    (asSelf : ∀ x y, friend x y → anotherSelf x y)
    (interest : ∀ x y z, anotherSelf x y → possesses y z → cares x z) :
    cares first g ∧ cares second h :=
  ⟨Aquinas.MoralLoveEffects.friend_goods_are_treated_as_ones_own friend anotherSelf possesses cares
    first second g there theirs asSelf interest,
   Aquinas.MoralLoveEffects.friend_goods_are_treated_as_ones_own friend anotherSelf possesses cares
    second first h back ours asSelf interest⟩

/-- I-II.28.2 s.c. The Johannine instance licenses instantiation for
charity. Extension to every kind of love uses the stated common reason.
Two kinds suffice to show that the extension does not follow from the
particular scriptural assertion without a premise relating the kinds. -/
theorem the_johannine_instance_requires_a_shared_reason_to_extend_to_every_kind_of_love :
    (∃ indwells : Bool → Prop, indwells true ∧ ¬ (∀ kind, indwells kind)) ∧
    (∀ (love rooted seeksIntimate : Bool → Prop),
      (∀ k, love k → rooted k) → (∀ k, rooted k → love k → seeksIntimate k) →
      ∀ k, love k → rooted k ∧ seeksIntimate k) := by
  constructor
  · exact ⟨fun kind => kind = true, rfl, fun all => Bool.noConfusion (all false)⟩
  · intro love rooted seeksIntimate affection motion kind act
    have impressed := affection kind act
    exact ⟨impressed, motion kind impressed act⟩


end Aquinas.WhomPaulHoldsInHisHeart
