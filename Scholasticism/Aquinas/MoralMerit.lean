import Scholasticism.Aquinas.MoralJustification

namespace Aquinas.MoralMerit

/-- I-II.114.1. A free work can count as deserving its assigned reward within the order God has established between action and end. -/
theorem merit_before_god_presupposes_divine_ordination
    {A R : Type}
    (freeWork : A → Prop)
    (assigned merit : A → R → Prop)
    (a : A)
    (r : R)
    (agency : freeWork a)
    (divineOrder : assigned a r)
    (justice : ∀ x y, freeWork x → assigned x y → merit x y) :
    merit a r := justice a r agency divineOrder

/-- I-II.114.2. The earlier principle that an act must be proportioned to its merited end applies to the claim of merit before God. -/
theorem a_merely_natural_act_cannot_merit_eternal_life
    {A : Type}
    (merelyNatural proportionateToGlory meritsGlory : A → Prop)
    (act : A)
    (nature : merelyNatural act)
    (proportion : ∀ x, merelyNatural x → ¬ proportionateToGlory x)
    (merit : ∀ x, meritsGlory x → proportionateToGlory x) :
    ¬ meritsGlory act := Aquinas.MoralNeedForGrace.natural_acts_alone_do_not_merit_a_supernatural_end merelyNatural proportionateToGlory meritsGlory act nature proportion merit

/-- I-II.114.3. Grace makes a person a child by adoption, and Romans 8 supplies the premise connecting that status with inheritance. -/
theorem adoption_supplies_a_title_to_the_inheritance
    {A : Type}
    (grace adopted heir : A → Prop)
    (a : A)
    (gift : grace a)
    (participation : ∀ x, grace x → adopted x)
    (inheritance : ∀ x, adopted x → heir x) :
    heir a := inheritance a (participation a gift)

/-- I-II.114.4. An act of another virtue can enter the order of merit through the direction of charity toward the last end. -/
theorem charity_orders_acts_of_other_virtues_to_the_merited_end
    {A : Type}
    (commandedByCharity directedToGlory meritorious : A → Prop)
    (act : A)
    (direction : commandedByCharity act)
    (endOfLove : ∀ x, commandedByCharity x → directedToGlory x)
    (grace : ∀ x, commandedByCharity x → directedToGlory x → meritorious x) :
    meritorious act := grace act direction (endOfLove act direction)

/-- I-II.114.5. Any merit of grace presupposes an earlier grace, which is incompatible with the gift’s being the very first. -/
theorem first_grace_cannot_be_the_reward_of_an_earlier_graced_work
    {G : Type}
    (first merited hasEarlierGrace : G → Prop)
    (g : G)
    (beginning : first g)
    (priority : ∀ x, first x → ¬ hasEarlierGrace x)
    (principle : ∀ x, merited x → hasEarlierGrace x) :
    ¬ merited g := fun h => priority g beginning (principle g h)

/-- I-II.114.6. Friendship can make intercession for another fitting while a creature’s ordinary merit supplies no strict title to that other person’s first grace. -/
theorem a_friends_intercession_gives_congruity_without_an_enforceable_claim
    {A : Type}
    (praysAsFriend fitting entitledToOthersFirstGrace hasStrictTitle : A → Prop)
    (a : A)
    (prayer : praysAsFriend a)
    (friendship : ∀ x, praysAsFriend x → fitting x)
    (limitation : ¬ hasStrictTitle a)
    (entitlement : ∀ x, entitledToOthersFirstGrace x → hasStrictTitle x) :
    fitting a ∧ ¬ entitledToOthersFirstGrace a := ⟨friendship a prayer, fun h => limitation (entitlement a h)⟩

/-- I-II.114.7. An earlier work does not merit restoration after a future fall which removes its prior order toward the end. -/
theorem a_later_fall_interrupts_the_order_on_which_an_earlier_merit_depended
    {A : Type}
    (interrupted continuingMotion meritsRestoration : A → Prop)
    (a : A)
    (fall : interrupted a)
    (breakInOrder : ∀ x, interrupted x → ¬ continuingMotion x)
    (merit : ∀ x, meritsRestoration x → continuingMotion x) :
    ¬ meritsRestoration a := fun h => breakInOrder a fall (merit a h)

/-- I-II.114.8. The motion of grace reaches intermediate progress as well as the final end, bringing growth within its meritorious order. -/
theorem growth_in_grace_belongs_to_progress_toward_glory
    {G : Type}
    (progress withinMotion meritable : G → Prop)
    (growth : G)
    (increase : progress growth)
    (movement : ∀ x, progress x → withinMotion x)
    (merit : ∀ x, withinMotion x → meritable x) :
    meritable growth := merit growth (movement growth increase)

/-- I-II.114.9. The continuing protection by which an agent perseveres on the way is a principle of the meriting movement and therefore falls outside its reward under that description. -/
theorem perseverance_as_preserving_motion_is_a_principle_of_merit
    {G : Type}
    (sustainingPrinciple terminusOfMerit earned : G → Prop)
    (perseverance : G)
    (divineProtection : sustainingPrinciple perseverance)
    (order : ∀ x, sustainingPrinciple x → ¬ terminusOfMerit x)
    (reward : ∀ x, earned x → terminusOfMerit x) :
    ¬ earned perseverance := fun h => order perseverance divineProtection (reward perseverance h)

/-- I-II.114.10. A temporal good can count as a reward in relation to a particular divine ordering while lacking the character of the unqualified supernatural reward. -/
theorem temporal_goods_can_be_rewards_under_a_qualified_end
    {G : Type}
    (servesParticularEnd qualifiedReward ultimateReward temporal : G → Prop)
    (g : G)
    (finiteGood : temporal g)
    (order : servesParticularEnd g)
    (recompense : ∀ x, servesParticularEnd x → qualifiedReward x)
    (finalEnd : ∀ x, temporal x → ¬ ultimateReward x) :
    qualifiedReward g ∧ ¬ ultimateReward g := ⟨recompense g order, finalEnd g finiteGood⟩

end Aquinas.MoralMerit
