import Scholasticism.Aquinas.SacrificeAndSigns
import Scholasticism.Aquinas.TertiaRedemption
import Scholasticism.Aquinas.TheDistinctAgentsAndEpistemicConditionsInTheAccounts

namespace Aquinas.HowMeritSatisfactionAndSacrificeArePredicated

/-- III.48.1, arg. 1. The objector begins with passivity as an effect whose origin is outside the patient. If the act under consideration has no inner principle and merit requires one, the conclusion follows. This leaves the interior assent to what one undergoes to be examined. -/
theorem absence_of_an_interior_principle_would_preclude_meriting_what_is_undergone
    {E : Type}
    (passion : E)
    (hasInteriorOrigin merits : E → Prop)
    (passivity : ¬ hasInteriorOrigin passion)
    (principle : ∀ e, merits e → hasInteriorOrigin e) :
    ¬ merits passion := fun h => passivity (principle _ h)

/-- III.48.1, ad 1. Aquinas distinguishes the passion as undergone from willingly enduring it. The cause from without can supply one description and the agent’s will the other. Thus external origin in the former respect fails to exclude the latter internal principle. -/
theorem an_externally_originating_suffering_can_be_endured_by_an_act_originating_within
    {E : Type}
    (passion : E)
    (receivedFromWithout willinglyAccepted innerEndurance : E → Prop)
    (event : receivedFromWithout passion)
    (will : willinglyAccepted passion)
    (principle : ∀ e, willinglyAccepted e → innerEndurance e) :
    (receivedFromWithout passion ∧ innerEndurance passion) ∧ ¬ (∀ e, receivedFromWithout e → ¬ innerEndurance e) := by
  have own := principle _ will
  exact ⟨⟨event,own⟩,fun only => only _ event own⟩

/-- III.48.1, arg. 2. Suppose a benefit is already merited from conception and that an earlier ground rules out any later ground for the same benefit. Then the Passion cannot merit it again. The distinctive issue is this exclusivity, already disputed in III.34.3. -/
theorem the_objection_about_prior_merit_requires_a_prohibition_on_two_grounds_of_the_same_benefit
    {T G : Type}
    (first later : T)
    (salvation : G)
    (merits : T → G → Prop)
    (early : merits first salvation)
    (priority : first ≠ later)
    (uniqueness : ∀ a b g, merits a g → merits b g → a = b) :
    ¬ merits later salvation := fun h => priority (uniqueness _ _ _ early h)

/-- III.48.1, ad 2. Aquinas agrees that salvation had been merited from conception. A hindrance on the recipients’ side can delay their possession of its effect. The Passion’s role in removing it makes that later act intelligible alongside the earlier title. -/
theorem an_earlier_merit_and_a_later_removal_of_an_obstacle_can_both_enter_one_benefit
    {T : Type}
    (first later : T)
    (merited blocked received : T → Prop)
    (title : merited first)
    (barrier : blocked first)
    (possession : ∀ t, received t → ¬ blocked t)
    (laterTitle : merited later)
    (clear : ¬ blocked later)
    (realization : ∀ t, merited t → ¬ blocked t → received t) :
    (merited first ∧ ¬ received first) ∧ received later := ⟨⟨title,fun h => possession _ h barrier⟩,realization _ laterTitle clear⟩

/-- III.48.1, arg. 3. The objection treats charity as the root of merit and its intensity as unchanged. Equal intensity would imply equal effects under a rule by which all meritorious effects depend solely on that intensity. The reply questions degree as the sole determining factor. -/
theorem unchanged_charity_would_preclude_every_new_effect_if_degree_alone_determined_the_range_of_effects
    {T G : Type}
    (first later : T)
    (charity : T → Nat)
    (obtains : T → G → Prop)
    (fullness : charity first = charity later)
    (soleMeasure : ∀ a b g, charity a = charity b → (obtains a g ↔ obtains b g)) :
    ∀ g, obtains later g → obtains first g := fun g h => (soleMeasure _ _ g fullness).mpr h

/-- III.48.1, ad 3. III.34.3 distinguishes grounds of the same reward under constant charity. The present reply distinguishes a further effect through the kind of work. With both premises the number of grounds can increase, and an effect peculiar to the Passion still does not imply growth in charity. -/
theorem the_effect_of_a_later_kind_of_work_can_differ_without_an_increase_of_charity
    {T G : Type}
    (first passion : T)
    (reward fruit : G)
    (acts charity : T → Nat)
    (grounds brings : T → G → Prop)
    (increase : acts first < acts passion)
    (fullness : charity first = charity passion)
    (early : grounds first reward)
    (later : grounds passion reward)
    (newFruit : brings passion fruit ∧ ¬ brings first fruit) :
    (∃ a b, a ≠ b ∧ grounds a reward ∧ grounds b reward) ∧ (brings passion fruit ∧ ¬ brings first fruit) ∧ charity first = charity passion := by
  have earlier := Aquinas.DegreesOfMeritItsSeveralGroundsAndTheFirstVision.one_reward_can_have_distinct_meritorious_grounds_without_an_increase_in_the_charity_of_the_agent first passion reward acts charity grounds increase fullness early later
  exact ⟨earlier.1,newFruit,fullness⟩

/-- III.48.1, s. c.. Aquinas cites Augustine on the Philippians text. The words occur in Tractate 104.3 on John 17, where Augustine invokes Philippians 2. Taking the merit of humility to extend to the faithful in whom Christ is glorified gives a member as a beneficiary. Lombard III.18 likewise distinguishes the goods of the head and of the members. -/
theorem augustines_merit_of_humility_can_be_referred_to_the_glory_of_the_head_and_also_to_his_members
    {P G : Type}
    (christ member : P)
    (glory salvation : G)
    (obtains : P → G → Prop)
    (humility : obtains christ glory)
    (participation : obtains member salvation)
    (goods : glory ≠ salvation) :
    (∃ p q x y, obtains p x ∧ obtains q y ∧ x ≠ y) ∧ ¬ (∀ p q x y, obtains p x → obtains q y → x = y) := Lombard.the_merit_of_the_passion_can_have_both_the_mediators_exaltation_and_his_members_release_as_its_effects christ member glory salvation obtains humility participation goods

/-- III.48.2, arg. 1. The objection proposes a rule familiar from contrition and confession, namely that the person performing the act must be the offender. Applied to satisfaction it would exclude Christ under 1 Peter 2. Whether this transfer is warranted is the point of the reply. -/
theorem extending_the_same_agent_requirement_from_contrition_to_satisfaction_would_exclude_satisfaction_by_the_sinless
    {P : Type}
    (christ : P)
    (sins satisfies : P → Prop)
    (peter : ¬ sins christ)
    (samePerson : ∀ p, satisfies p → sins p) :
    ¬ satisfies christ := fun h => peter (samePerson _ h)

/-- III.48.2, ad 1. Aquinas treats the head and its members as one mystical person for the external act of satisfaction. Contrition and confession remain personally elicited. One can distinguish the one who supplies the satisfaction from the beneficiary without denying their union. -/
theorem the_acts_of_the_head_can_benefit_members_without_making_the_head_the_offender
    {P : Type}
    (head member : P)
    (united satisfiesFor : P → P → Prop)
    (consentsToOwnFault : P → Prop)
    (union : united head member)
    (satisfaction : ∀ p q, united p q → satisfiesFor p q)
    (parties : head ≠ member)
    (innocence : ¬ consentsToOwnFault head) :
    (satisfiesFor head member ∧ ¬ consentsToOwnFault head) ∧ ¬ (∀ p q, satisfiesFor p q → p = q) := by
  have offered := satisfaction _ _ union
  exact ⟨⟨offered,innocence⟩,fun same => parties (same _ _ offered)⟩

/-- III.48.2, arg. 2. The objection moves from wrongdoing committed during the Passion to incapacity for satisfaction. An act identified only as the graver offense cannot under that same description compensate for it. The reply separates the acts and moral subjects. -/
theorem a_greater_offense_could_not_be_satisfaction_if_the_act_of_offense_and_the_offering_were_the_same_in_respect
    {E : Type}
    (action : E)
    (graverOffense compensates : E → Prop)
    (malice : graverOffense action)
    (opposition : ∀ e, graverOffense e → ¬ compensates e) :
    ¬ compensates action := opposition _ malice

/-- III.48.2, ad 2. The reply compares the charity of Christ with the wrong of those who acted against him. Applying the article’s numerical analogy to a gift which exceeds even the stated total places a constituent offense within the order of sufficiency. This is an illustration of ordered adequacy, not a measurement of moral value. -/
theorem the_surplus_of_the_offering_over_the_offense_includes_the_offense_of_those_involved
    (offering allOffenses oneOffense : Nat)
    (surplus : allOffenses < offering)
    (part : oneOffense ≤ allOffenses) :
    oneOffense ≤ offering ∧ offering ≠ allOffenses := by
  have total := Aquinas.Tertia.an_offering_in_excess_of_the_debt_is_at_least_sufficient_for_satisfaction offering allOffenses surplus
  exact ⟨Nat.le_trans part total.1,total.2⟩

/-- III.48.2, arg. 3. First Peter 4 places the suffering in the flesh. The objector compares the rank of flesh with that of the soul in which sin occurs. If rank of the nature alone determined adequacy the lower rank would exclude satisfaction. The reply adds the dignity of the assuming person. -/
theorem ranking_soul_above_flesh_would_settle_satisfaction_only_if_the_natural_rank_alone_measured_the_gift
    {N : Type}
    (flesh soul : N)
    (lower : N → N → Prop)
    (adequate : N → Prop)
    (comparison : lower flesh soul)
    (criterion : ∀ a b, lower a b → ¬ adequate a) :
    ¬ adequate flesh := criterion _ _ comparison

/-- III.48.2, ad 3. The reply treats the dignity of Christ’s flesh as derived from the identity of the assuming person. Being flesh and belonging to the divine person can be simultaneous predicates, so a restriction assigning only creaturely dignity on the basis of the material description fails. -/
theorem what_is_predicated_as_gods_flesh_has_a_personal_reference_even_where_the_suffering_is_human
    {N : Type}
    (flesh : N)
    (human belongsToWord hasPersonalDignity : N → Prop)
    (nature : human flesh)
    (union : belongsToWord flesh)
    (attribution : ∀ n, belongsToWord n → hasPersonalDignity n) :
    (human flesh ∧ hasPersonalDignity flesh) ∧ ¬ (∀ n, human n → ¬ hasPersonalDignity n) := by
  have dignity := attribution _ union
  exact ⟨⟨nature,dignity⟩,fun only => only _ nature dignity⟩

/-- III.48.2, s. c.. Psalm 68:5 in the Vulgate is read in Christ’s voice. If discharging a debt supplies satisfaction, the joint assertion of repayment and innocence gives an instance of satisfaction without original taking. -/
theorem the_psalms_speaker_may_make_restitution_for_something_he_did_not_take
    {P : Type}
    (speaker : P)
    (took repaid satisfied : P → Prop)
    (psalm : ¬ took speaker ∧ repaid speaker)
    (payment : ∀ p, repaid p → satisfied p) :
    (satisfied speaker ∧ ¬ took speaker) ∧ ¬ (∀ p, satisfied p → took p) := by
  have settled := payment _ psalm.2
  exact ⟨⟨settled,psalm.1⟩,fun all => psalm.1 (all _ settled)⟩

/-- III.48.3, arg. 1. The objection identifies the absence of human offerings among legitimate sacrifices and the explicit rejection of the condemned offerings in the Psalm. Inferring the impossibility of Christ’s voluntary self-offering requires the rule that fulfillment repeats every material feature of its type. -/
theorem the_prohibition_of_a_feature_of_earlier_offerings_challenges_antitype_identity_only_if_every_feature_must_match
    {F : Type}
    (humanFlesh : F)
    (presentInType presentInFulfillment : F → Prop)
    (early : ¬ presentInType humanFlesh)
    (transfer : ∀ f, presentInFulfillment f → presentInType f) :
    ¬ presentInFulfillment humanFlesh := fun h => early (transfer _ h)

/-- III.48.3, ad 1. Aquinas draws on Augustine On the Trinity IV.14. Flesh, mortality, sinlessness, and the self-gift of the offerer are differently relevant. Animal and human offerings can share the generic feature of flesh without sharing human nature. The distinction concerns the personal voluntary offering under discussion. -/
theorem animal_flesh_can_figure_the_offering_under_a_shared_feature_while_the_fulfillment_exceeds_it_in_another
    {F : Type}
    (flesh humanNature : F)
    (figure fulfillment : F → Prop)
    (typeData : figure flesh ∧ ¬ figure humanNature)
    (actual : fulfillment flesh ∧ fulfillment humanNature) :
    (∃ f, figure f ∧ fulfillment f) ∧ ¬ (∀ f, fulfillment f → figure f) := ⟨⟨flesh,typeData.1,actual.1⟩,fun all => typeData.2 (all _ actual.2)⟩

/-- III.48.3, arg. 2. The objection calls the Passion the reality signified by earlier rites. To conclude that it cannot signify under Augustine’s sacramental description requires treating the relations of sign and signified as exclusive even toward different terms. -/
theorem treating_sign_and_signified_as_mutually_exclusive_would_disqualify_a_fulfilled_figure_from_being_a_sign
    {E : Type}
    (passion : E)
    (signified signifies sacrifice : E → Prop)
    (figured : signified passion)
    (exclusivity : ∀ e, signified e → ¬ signifies e)
    (augustine : ∀ e, sacrifice e → signifies e) :
    ¬ sacrifice passion := fun h => exclusivity _ figured (augustine _ h)

/-- III.48.3, ad 2. Earlier sacrifices signify the Passion. First Peter 4 makes the Passion in turn exemplary for a way of life. These two directions of signification are compatible. Neither requires the earlier rite and the exemplary life to be the same. -/
theorem a_sacrifice_can_be_the_referent_of_one_sign_and_itself_a_sign_for_another_referent
    {E : Type}
    (early passion conduct : E)
    (signifies : E → E → Prop)
    (types : signifies early passion)
    (peter : signifies passion conduct)
    (terms : early ≠ conduct) :
    (∃ e, signifies early e ∧ signifies e conduct) ∧ ¬ (∀ a b c, signifies a b → signifies b c → a = c) := ⟨⟨passion,types,peter⟩,fun collapse => terms (collapse _ _ _ types peter)⟩

/-- III.48.3, arg. 3. The objector takes the wrong of the agents acting against Christ and the definition of making a sacred offering. If those agents were precisely the ones offering under that description, their wrongdoing would obstruct the inference to a sacred act on their part. -/
theorem calling_every_external_agent_an_offerer_would_transfer_the_classification_of_their_actions_to_the_offering
    {P : Type}
    (agent : P)
    (performsSacred offers : P → Prop)
    (wrongful : ¬ performsSacred agent)
    (offering : ∀ p, offers p → performsSacred p) :
    ¬ offers agent := fun h => wrongful (offering _ h)

/-- III.48.3, ad 3. The reply assigns the offering to Christ in charity and wrongdoing to those who harmed him. Under those descriptions two different agents are required, although their acts relate to one historical occurrence. -/
theorem the_charitable_offerer_can_be_identified_while_the_wrong_of_another_agent_is_separately_attributed
    {P : Type}
    (christ other : P)
    (offersFromLove : P → Prop)
    (commitsWrong : P → Prop)
    (offering : offersFromLove christ)
    (externalAct : commitsWrong other ∧ ¬ offersFromLove other) :
    (offersFromLove christ ∧ commitsWrong other) ∧ christ ≠ other := ⟨⟨offering,externalAct.1⟩,fun same => externalAct.2 (same ▸ offering)⟩

/-- III.48.3, s. c.. Ephesians 5:2 applies offering and victim to Christ’s giving of himself to God for others. As the article’s account of reflexive offering shows, sameness of giver and gift leaves a separately named recipient. -/
theorem the_grammar_of_ephesians_makes_the_giver_himself_the_gift_and_identifies_the_recipient
    {P : Type}
    (christ father : P)
    (offers : P → P → P → Prop)
    (paul : offers christ christ father) :
    ∃ giver gift, giver = gift ∧ offers giver gift father := Aquinas.Tertia.the_one_offerer_can_also_be_the_offering P christ father offers paul

/-- III.48.3, co.. II–II.85.2 gives the earlier account of outward sacrifice as a sign of inward offering to the source and end of beatitude. Augustine City of God X.6 supplies the end of holy fellowship with God, and IV On the Trinity distinguishes recipient, offerer, gift and beneficiaries. The argument identifies the recipient without identifying the four roles. -/
theorem a_sacrifice_whose_outward_gift_expresses_inward_consecration_takes_its_addressee_from_the_end_of_the_gift
    {G P : Type}
    (gift : G)
    (recipient god : P)
    (outward inward : G → P → Prop)
    (creatorAndEnd : P → Prop)
    (sign : ∀ g p, outward g p → inward g p)
    (endRule : ∀ g p, inward g p → creatorAndEnd p)
    (unique : ∀ p, creatorAndEnd p → p = god)
    (offering : outward gift recipient) :
    recipient = god ∧ inward gift recipient := by
  have addressee := Aquinas.SacrificeAndSigns.the_addressee_of_the_outward_sacrifice_follows_the_inward_offering outward inward creatorAndEnd god sign endRule unique
  exact ⟨addressee _ _ offering,sign _ _ offering⟩

end Aquinas.HowMeritSatisfactionAndSacrificeArePredicated
