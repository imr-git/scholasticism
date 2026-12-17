import Scholasticism.Aquinas.MoralFearCauses
import Scholasticism.Aquinas.MoralHope
import Scholasticism.Lombard.CardinalVirtuesAndFearArguments

namespace Aquinas.WhatMakesALossFearful

/-- The thing present and its goodness can be held fixed. A changed
disposition can still alter how fitting it appears to the person.
This is the illustration from delight preceding the application to fear. -/
theorem a_single_present_good_can_delight_one_subject_and_leave_another_unmoved
    {P G : Type} (one other : P) (g : G) (good : G → Prop)
    (joined fitting appears enjoys : P → G → Prop)
    (present_ : joined one g ∧ joined other g) (worth : good g)
    (different : fitting one g ∧ appears one g ∧ ¬ fitting other g)
    (description : ∀ p x, enjoys p x ↔ good x ∧ joined p x ∧ fitting p x ∧ appears p x) :
    (enjoys one g ∧ ¬ enjoys other g) ∧ one ≠ other ∧ ¬ (∀ p x, good x → joined p x → enjoys p x) := by
  have delight := (description one g).2 ⟨worth,present_.1,different.1,different.2.1⟩
  have absent := fun h : enjoys other g => different.2.2 ((description other g).1 h).2.2.1
  exact ⟨⟨delight,absent⟩,fun eq => absent (eq ▸ delight),fun all => absent (all other g worth present_.2)⟩

/-- The thing able to inflict the harm and the lover disposed by
attachment have different causal roles. Even when the latter is a
necessary subject of fear, it need not produce the feared privation. -/
theorem love_can_dispose_the_subject_to_fear_an_impending_loss_without_producing_the_loss
    {P G E : Type} (p source : P) (g : G) (e : E)
    (loves : P → G → Prop) (deprives : E → G → Prop) (appears fears canInflict : P → E → Prop)
    (impending : E → Prop) (love : loves p g) (privation : deprives e g) (approach : impending e)
    (disposition : ∀ x y z, loves x y → deprives z y → appears x z)
    (threat : ∀ x z, appears x z → impending z → fears x z)
    (agency : canInflict source e ∧ ¬ canInflict p e) :
    (fears p e ∧ loves p g ∧ ¬ canInflict p e) ∧ canInflict source e ∧ source ≠ p := by
  have reaction := MoralFearCauses.love_disposes_agent_to_fear_loss loves deprives appears fears impending
    p g e love privation approach disposition threat
  exact ⟨⟨reaction,love,agency.2⟩,agency.1,fun eq => agency.2 (eq ▸ agency.1)⟩

/-- The two Augustinian alternatives include a good the subject already
has and a desired good whose attainment can be frustrated. Neither
entails that simply loving a good produces an actual fear of its loss. -/
theorem a_loved_good_underlies_each_feared_loss_while_a_secure_attachment_can_remain_without_fear
    {P G E : Type} (p : P) (secure : G) (loves held hoped : P → G → Prop) (fears : P → E → Prop)
    (removes frustrates : E → G → Prop)
    (object : ∀ x e, fears x e → ∃ g, loves x g ∧ ((held x g ∧ removes e g) ∨ (hoped x g ∧ frustrates e g)))
    (dear : loves p secure) (safe : ∀ e, ¬ removes e secure ∧ ¬ frustrates e secure) :
    (∀ x e, fears x e → ∃ g, loves x g ∧ (removes e g ∨ frustrates e g)) ∧
    ¬ (∀ x g, loves x g → ∃ e, fears x e ∧ (removes e g ∨ frustrates e g)) := by
  constructor
  · intro x e fear
    obtain ⟨g,beloved,h|h⟩ := object x e fear
    · exact ⟨g,beloved,Or.inl h.2⟩
    · exact ⟨g,beloved,Or.inr h.2⟩
  · intro converse
    obtain ⟨e,_,removed|frustrated⟩ := converse p secure dear
    · exact (safe e).1 removed
    · exact (safe e).2 frustrated

/-- The first reply gives a possible sequence. Obedience motivated by
fear can lead to hope, which can lead to love for the one whose help
is expected. The premises describe that course, without making it
inevitable whenever there is fear. -/
theorem fear_of_punishment_can_introduce_love_for_the_helper_through_obedience_and_hope
    {P G : Type} (p god : P) (g : G) (fearsPenalty keepsCommands : P → Prop)
    (hopesFor lovesGood : P → G → Prop) (relies lovesHelper : P → P → Prop) (expectsAid : P → P → G → Prop)
    (fear : fearsPenalty p) (obeys : fearsPenalty p → keepsCommands p)
    (begins : keepsCommands p → hopesFor p g) (trust : expectsAid p god g)
    (attachment : ∀ x y, hopesFor x y → lovesGood x y)
    (through : ∀ x z y, hopesFor x y → expectsAid x z y → relies x z) (love : ∀ x z, relies x z → lovesHelper x z) :
    keepsCommands p ∧ hopesFor p g ∧ lovesGood p g ∧ lovesHelper p god := by
  have kept := obeys fear
  have hope := begins kept
  have both := MoralHope.loved_good_and_trusted_helper hopesFor lovesGood relies lovesHelper expectsAid
    p god g hope trust attachment through love
  exact ⟨kept,hope,both⟩

/-- Expecting a harm from someone can prompt hatred of that person;
afterward the same person can come to be loved as a source of help.
The threatened good had been valued at the beginning. -/
theorem later_love_for_a_person_previous_fear_and_prior_love_for_the_endangered_good_can_coexist
    {P G : Type} (source : P) (g : G) (valuedAt : Nat → G → Prop)
    (dreads hates hopesFrom lovesAt : Nat → P → Prop) (early late : Nat)
    (order : early < late) (prior : valuedAt early g) (loss : dreads early source)
    (first : ∀ t s, dreads t s → hates t s) (benefit : hopesFrom late source)
    (later : ∀ t s, hopesFrom t s → lovesAt t s) :
    valuedAt early g ∧ (dreads early source ∧ hates early source) ∧ lovesAt late source ∧ early ≠ late := by
  exact ⟨prior,⟨loss,first early source loss⟩,later late source benefit,Nat.ne_of_lt order⟩

/-- Augustine's sewing example allows the introductory fear to have
ceased when charity is present, while a different, chaste fear remains. -/
theorem the_departure_of_preparatory_fear_need_not_end_the_chaste_fear_of_losing_the_beloved_good :
    ∃ preparatory charity chaste : Bool → Prop,
      (preparatory false ∧ ¬ charity false) ∧ (¬ preparatory true ∧ charity true ∧ chaste true) ∧
      ¬ (∀ t, charity t → ¬ chaste t) := by
  refine ⟨fun t => t = false,fun t => t = true,fun t => t = true,⟨rfl,by decide⟩,⟨by decide,rfl,rfl⟩,?_⟩
  exact fun all => all true rfl rfl

/-- The Leonine heading points to the exposition of Psalm 18. There
Aquinas connects holy fear with holy love. Lombard III.34 c.5 uses
the objects of the two fears to reconcile the Psalm with First John. -/
theorem the_holy_fear_sustained_by_love_can_endure_after_the_introductory_fear_has_ceased
    {P F : Type} (lover : P) (penal holy : F) (persists : P → F → Prop)
    (concernsPenalty seeksCommunion fromHolyLove : F → Prop)
    (penalty : concernsPenalty penal) (communion : seeksCommunion holy)
    (perfected : ¬ persists lover penal) (psalm : persists lover holy) (root : fromHolyLove holy) :
    (concernsPenalty penal ∧ ¬ persists lover penal) ∧
    (fromHolyLove holy ∧ seeksCommunion holy ∧ persists lover holy) ∧
    penal ≠ holy ∧ ¬ (∀ f, fromHolyLove f → ¬ persists lover f) := by
  have distinction := Lombard.the_fear_of_punishment_excluded_by_perfect_charity_and_the_chaste_fear_praised_by_the_psalm_have_different_objects
    lover penal holy persists concernsPenalty seeksCommunion penalty communion perfected psalm
  exact ⟨distinction.1,⟨root,distinction.2.1⟩,distinction.2.2,fun all => all holy root distinction.2.1.2⟩

end Aquinas.WhatMakesALossFearful
