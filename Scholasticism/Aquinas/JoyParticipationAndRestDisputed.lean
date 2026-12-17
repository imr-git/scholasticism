import Scholasticism.Aquinas.WholenessMeasureAndMeritDisputed
import Scholasticism.Aquinas.CharityAndJoy
import Scholasticism.Aquinas.MoralDelightEffects

namespace Aquinas.JoyParticipationAndRestDisputed

/-- II-II.28.1, arg. 1. The objection takes the pilgrim’s absence from the Lord and applies the rule relating absence of the beloved to sorrow. -/
theorem the_pilgrims_absence_in_second_corinthians_implies_sorrow_if_absence_is_the_only_relevant_relation
    {P O : Type}
    (loves absentFrom grievesFor : P → O → Prop)
    (pilgrim : P)
    (god : O)
    (charity : loves pilgrim god)
    (paul : absentFrom pilgrim god)
    (absence : ∀ p x, loves p x → absentFrom p x → grievesFor p x) :
    grievesFor pilgrim god := absence pilgrim god charity paul

/-- II-II.28.1, arg. 2. The objection invokes Matthew 5 on the mourning who will be comforted. The inference establishes the presence of sorrow in an act directed toward beatitude. -/
theorem the_beatitude_of_mourning_gives_a_case_of_sorrow_associated_with_the_path_to_beatitude
    {A : Type}
    (mourns meritsBeatitude sorrowful : A → Prop)
    (act : A)
    (mourning : mourns act)
    (matthew : ∀ a, mourns a → meritsBeatitude a)
    (passion : ∀ a, mourns a → sorrowful a) :
    ∃ a, meritsBeatitude a ∧ sorrowful a := ⟨act, matthew act mourning, passion act mourning⟩

/-- II-II.28.1, arg. 3. Romans 12 attributes joy to hope. The inference excluding charity adds the uniqueness of that causal explanation. -/
theorem the_objection_from_rejoicing_in_hope_needs_a_unique_cause_of_the_joy_under_consideration
    {H A : Type}
    (givesRiseTo : H → A → Prop)
    (hope charity : H)
    (joy : A)
    (romans : givesRiseTo hope joy)
    (distinct : hope ≠ charity)
    (exclusive : ∀ h k a, givesRiseTo h a → givesRiseTo k a → h = k) :
    ¬ givesRiseTo charity joy := fun h => distinct (exclusive hope charity joy romans h)

/-- II-II.28.1, s. c.. Romans 5 and 14 give a common source for infused love and spiritual joy. The proof isolates this common-source premise. The body explains the causal connection between them. -/
theorem the_two_passages_of_romans_locate_charity_and_joy_in_the_work_of_the_same_spirit
    {D E : Type}
    (gives : D → E → Prop)
    (spirit : D)
    (charity joy : E)
    (romansFive : gives spirit charity)
    (romansFourteen : gives spirit joy) :
    ∃ d, gives d charity ∧ gives d joy := ⟨spirit, romansFive, romansFourteen⟩

/-- II-II.28.1, ad 1. Aquinas reads the apostle’s pilgrimage language in light of walking by faith and distinguishes the presence of grace from the presence of sight. -/
theorem absence_of_vision_in_the_pilgrim_does_not_exclude_indwelling_through_grace
    {P : Type}
    (seesByVision hasIndwelling walksByFaith : P → Prop)
    (pilgrim : P)
    (pilgrimage : walksByFaith pilgrim ∧ ¬ seesByVision pilgrim)
    (grace : hasIndwelling pilgrim) :
    ∃ p, walksByFaith p ∧ hasIndwelling p ∧ ¬ seesByVision p := ⟨pilgrim, pilgrimage.1, grace, pilgrimage.2⟩

/-- II-II.28.1, ad 2. Aquinas reads the mourning of the Beatitudes in relation to an impediment, which allows grief and rejoicing to refer to distinct objects. -/
theorem one_love_explains_joy_in_the_good_and_mourning_over_what_opposes_that_good
    {O : Type}
    (loved rejoices grieves : O → Prop)
    (opposed : O → O → Prop)
    (good obstacle : O)
    (endGood : loved good)
    (opposition : opposed obstacle good)
    (delight : ∀ x, loved x → rejoices x)
    (loss : ∀ x y, loved y → opposed x y → grieves x) :
    rejoices good ∧ grieves obstacle := ⟨delight good endGood, loss obstacle good endGood opposition⟩

/-- II-II.28.1, ad 3. The reply distinguishes joy in God’s own good and joy in the fruition we hope for. The different aspects of rejoicing answer the objection from Romans 12. -/
theorem hope_of_fruition_explains_joy_in_future_participation_while_charity_rejoices_in_divine_goodness_as_it_is
    {P G : Type}
    (rejoices : P → G → Prop)
    (lovedInItself expectsToShare : P → G → Prop)
    (person : P)
    (divineGood fruition : G)
    (charity : lovedInItself person divineGood)
    (hope : expectsToShare person fruition)
    (first : ∀ p g, lovedInItself p g → rejoices p g)
    (second : ∀ p g, expectsToShare p g → rejoices p g) :
    rejoices person divineGood ∧ rejoices person fruition := ⟨first person divineGood charity, second person fruition hope⟩

/-- II-II.28.2, arg. 1. The objection combines First Corinthians 13 about rejoicing in truth with Romans 12 about weeping with those who weep. -/
theorem pauls_two_injunctions_supply_a_neighborly_case_of_shared_joy_and_shared_grief
    {P : Type}
    (rejoicesWith weepsWith : P → P → Prop)
    (participant joyful distressed : P)
    (sharedJoy : rejoicesWith participant joyful)
    (sharedGrief : weepsWith participant distressed) :
    ∃ p, (∃ q, rejoicesWith p q) ∧ ∃ r, weepsWith p r := ⟨participant, ⟨joyful, sharedJoy⟩, distressed, sharedGrief⟩

/-- II-II.28.2, arg. 2. The objection combines Gregory’s account of penance with the requirement of charity for true penance. -/
theorem gregorys_account_of_repentance_gives_a_case_of_charity_present_with_grief_over_former_faults
    {P : Type}
    (repentant grievesOverFault hasCharity : P → Prop)
    (penitent : P)
    (penance : repentant penitent)
    (gregory : ∀ p, repentant p → grievesOverFault p)
    (charity : ∀ p, repentant p → hasCharity p) :
    ∃ p, hasCharity p ∧ grievesOverFault p := ⟨penitent, charity penitent penance, gregory penitent penance⟩

/-- II-II.28.2, arg. 3. The objection combines the wish in Philippians 1 to be with Christ with the Psalmist’s lament over a prolonged sojourn. -/
theorem the_delay_of_union_with_christ_gives_an_object_of_sorrow_to_the_one_who_desires_it
    {P : Type}
    (seeksUnion mustWait grievesDelay : P → Prop)
    (pilgrim : P)
    (philippians : seeksUnion pilgrim)
    (psalm : mustWait pilgrim)
    (delay : ∀ p, seeksUnion p → mustWait p → grievesDelay p) :
    grievesDelay pilgrim := delay pilgrim philippians psalm

/-- II-II.28.2, s. c.. The authority from Wisdom 8 assigns the unalloyed character of divine wisdom to the joy under that description. -/
theorem wisdoms_communion_without_bitterness_bears_on_joy_in_the_divine_good_itself
    {A : Type}
    (joyInWisdom mingledWithBitterness : A → Prop)
    (act : A)
    (object : joyInWisdom act)
    (wisdom : ∀ a, joyInWisdom a → ¬ mingledWithBitterness a) :
    ¬ mingledWithBitterness act := wisdom act object

/-- II-II.28.2, ad 1. Aquinas interprets the neighbor’s evil as a defect of participation in the highest good and identifies this as the ground of compassion. -/
theorem an_affliction_of_a_neighbor_supplies_an_impediment_to_participation_over_which_charity_grieves
    {P : Type}
    (suffersEvil obstructedParticipation grievesForNeighbor : P → Prop)
    (neighbor : P)
    (affliction : suffersEvil neighbor)
    (privation : ∀ p, suffersEvil p → obstructedParticipation p)
    (compassion : ∀ p, obstructedParticipation p → grievesForNeighbor p) :
    grievesForNeighbor neighbor := compassion neighbor (privation neighbor affliction)

/-- II-II.28.2, ad 2. Aquinas interprets Isaiah 59 by the impairment of participation caused by sin and applies the distinction made in the body of the article. -/
theorem isaiahs_separation_explains_repentant_sorrow_without_removing_joy_in_divine_goodness
    {P : Type}
    (rejoicesInGod committedFault obstructed sorrowForObstacle : P → Prop)
    (person : P)
    (joy : rejoicesInGod person)
    (past : committedFault person)
    (isaiah : ∀ p, committedFault p → obstructed p)
    (charity : ∀ p, obstructed p → sorrowForObstacle p) :
    rejoicesInGod person ∧ sorrowForObstacle person := Aquinas.CharityAndJoy.joy_in_divine_goodness_and_sorrow_at_impaired_participation_can_coexist rejoicesInGod obstructed sorrowForObstacle person joy (isaiah person past) charity

/-- II-II.28.2, ad 3. Aquinas distinguishes present participation by knowledge and love from the full participation still delayed. This specializes the earlier psychology of enjoyment of a part. -/
theorem present_enjoyment_and_desire_for_completed_participation_can_coexist_during_a_pilgrimage
    {P G : Type}
    (enjoys has wants : P → G → Prop)
    (completes : G → G → Prop)
    (pilgrim : P)
    (presentShare fullShare : G)
    (participation : enjoys pilgrim presentShare)
    (perfection : completes fullShare presentShare)
    (delay : ¬ has pilgrim fullShare)
    (appetite : ∀ p g h, enjoys p g → completes h g → ¬ has p h → wants p h) :
    enjoys pilgrim presentShare ∧ wants pilgrim fullShare := Aquinas.MoralDelightEffects.pleasure_in_a_part_can_prompt_desire_for_the_rest enjoys has wants completes pilgrim presentShare fullShare participation perfection delay appetite

/-- II-II.28.3, arg. 1. The objection defines fullness by the object’s worthiness of joy and invokes the limitation of every created act. -/
theorem finite_joy_cannot_be_full_if_fullness_requires_the_entire_measure_of_infinite_divine_goodness
    {A : Type}
    (finite adequateToInfinite fullByObject : A → Prop)
    (joy : A)
    (creation : finite joy)
    (limitation : ∀ a, finite a → ¬ adequateToInfinite a)
    (reading : ∀ a, fullByObject a → adequateToInfinite a) :
    ¬ fullByObject joy := fun h => limitation joy creation (reading joy h)

/-- II-II.28.3, arg. 2. The objection moves from unequal joy among the blessed to an absence of fullness by treating full as admitting no larger joy anywhere. -/
theorem if_fullness_were_global_maximality_the_smaller_of_two_joys_would_not_be_full
    {A : Type}
    (greater : A → A → Prop)
    (full : A → Prop)
    (one other : A)
    (diversity : greater other one)
    (maximality : ∀ a, full a → ∀ b, ¬ greater b a) :
    ¬ full one := fun f => maximality one f other diversity

/-- II-II.28.3, arg. 3. The objection takes comprehending the entire object as the measure of full knowledge and proposes the same requirement for joy. -/
theorem the_argument_from_the_limit_of_comprehension_transfers_an_objective_measure_to_joy
    {P : Type}
    (comprehendsDivineGood hasFullJoy : P → Prop)
    (creature : P)
    (intellectualLimit : ¬ comprehendsDivineGood creature)
    (analogy : ∀ p, hasFullJoy p → comprehendsDivineGood p) :
    ¬ hasFullJoy creature := fun h => intellectualLimit (analogy creature h)

/-- II-II.28.3, s. c.. John 15 speaks of joy being fulfilled in the disciples. The argument uses fulfillment of the promise as its revealed premise. -/
theorem johns_promise_supplies_a_recipient_for_whom_joy_can_be_filled
    {P : Type}
    (promisedFullJoy receivesFullJoy : P → Prop)
    (disciple : P)
    (john : promisedFullJoy disciple)
    (fulfillment : ∀ p, promisedFullJoy p → receivesFullJoy p) :
    ∃ p, receivesFullJoy p := ⟨disciple, fulfillment disciple john⟩

/-- II-II.28.3, ad 1. The reply restricts the first objection to the measure taken from the object. Satisfaction of the person’s desires still supplies fullness in the recipient. -/
theorem excluding_objective_adequacy_leaves_the_recipients_satisfied_desires_intact
    {G : Type}
    (desires attained : G → Prop)
    (measuresUpToObject : Prop)
    (fulfillment : ∀ g, desires g → attained g)
    (limitation : ¬ measuresUpToObject) :
    ¬ (∃ g, desires g ∧ ¬ attained g) ∧ ¬ measuresUpToObject := ⟨Aquinas.CharityAndJoy.fullness_of_joy_in_the_recipient_requires_no_unsatisfied_desire desires attained fulfillment, limitation⟩

/-- II-II.28.3, ad 2. The reply locates fullness in each recipient’s determined attainment. Two distinct capacities reached exactly supply a finite counterexample to global maximality. -/
theorem two_unequal_measures_of_joy_can_each_fill_the_recipients_assigned_capacity :
    ∃ (capacity actual : Bool → Nat),
      (∀ p, actual p = capacity p) ∧ actual false < actual true := by
  let capacity : Bool → Nat := fun p => if p then 2 else 1
  refine ⟨capacity, capacity, fun _ => rfl, ?_⟩
  change 1 < 2
  decide

/-- II-II.28.3, ad 3. Aquinas reads Colossians 1 as permitting fullness in the knower and distinguishes that from knowing the object as far as it is knowable. -/
theorem knowledge_full_for_the_knower_can_fall_short_of_what_is_knowable_in_the_object
    {P : Type}
    (receivesFullKnowledge exhaustsObject : P → Prop)
    (disciple : P)
    (colossians : receivesFullKnowledge disciple)
    (creaturelyLimit : ¬ exhaustsObject disciple) :
    ¬ (∀ p, receivesFullKnowledge p → exhaustsObject p) := fun h => creaturelyLimit (h disciple colossians)

/-- II-II.28.4, arg. 1. The objection cites envy and sloth as specific vicious sorrows and transfers the classification to their contrary. -/
theorem the_objection_from_vicious_sorrows_needs_a_termwise_correspondence_between_vices_and_distinct_virtues
    {A : Type}
    (vicious : A → Prop)
    (contraryOf : A → A)
    (distinctVirtue : A → Prop)
    (sorrow : A)
    (vice : vicious sorrow)
    (correspondence : ∀ a, vicious a → distinctVirtue (contraryOf a)) :
    distinctVirtue (contraryOf sorrow) := correspondence sorrow vice

/-- II-II.28.4, arg. 2. The objector calls all three passions concerned with good and transfers the virtue classification of love and hope to joy. -/
theorem sharing_an_object_description_with_love_and_hope_implies_distinct_virtue_only_on_a_classification_rule
    {A : Type}
    (concernsGood isVirtue : A → Prop)
    (hope joy : A)
    (sameDescription : concernsGood hope ∧ concernsGood joy)
    (hopeCase : isVirtue hope)
    (transfer : ∀ a b, concernsGood a → concernsGood b → isVirtue a → isVirtue b) :
    isVirtue joy := transfer hope joy sameDescription.1 sameDescription.2 hopeCase

/-- II-II.28.4, arg. 3. The objection draws on Philippians 4 and the principle that precepts concern acts of virtues. The proof isolates what those premises entail. -/
theorem the_command_to_rejoice_yields_an_act_of_virtue_before_it_yields_any_distinct_habit
    {A H : Type}
    (commanded : A → Prop)
    (actOf : A → H → Prop)
    (joy : A)
    (philippians : commanded joy)
    (law : ∀ a, commanded a → ∃ h, actOf a h) :
    ∃ h, actOf joy h := law joy philippians

/-- II-II.28.4, s. c.. The opposing argument inspects the three divisions of virtues given previously and finds no further virtue of joy in them. -/
theorem exclusion_from_each_kind_excludes_a_separate_virtue_under_the_received_classification
    {H : Type}
    (virtue theological moral intellectual : H → Prop)
    (separateJoy : H)
    (classification : ∀ h, virtue h → theological h ∨ moral h ∨ intellectual h)
    (list : ¬ theological separateJoy ∧ ¬ moral separateJoy ∧ ¬ intellectual separateJoy) :
    ¬ virtue separateJoy := fun h => (classification separateJoy h).elim list.1 (fun rest => rest.elim list.2.1 list.2.2)

/-- II-II.28.4, ad 1. The reply traces the vicious sorrow to disordered self-love as a general root, whereas joy in God proceeds from charity as a particular virtue. -/
theorem a_particular_vice_of_sorrow_can_have_a_general_root_while_joy_has_an_identifiable_special_habit
    {A H : Type}
    (derivesFrom : A → H → Prop)
    (generalRoot particularHabit : H → Prop)
    (viciousSorrow joy : A)
    (selfLove charity : H)
    (first : derivesFrom viciousSorrow selfLove ∧ generalRoot selfLove)
    (second : derivesFrom joy charity ∧ particularHabit charity)
    (division : ∀ h, generalRoot h → ¬ particularHabit h) :
    selfLove ≠ charity ∧ derivesFrom viciousSorrow selfLove ∧ derivesFrom joy charity := ⟨fun e => division charity (e ▸ first.2) second.2, first.1, second.1⟩

/-- II-II.28.4, ad 2. Hope adds a good that is difficult yet possible to attain. Aquinas denies a further relevant description for joy beyond the good beloved. -/
theorem hope_and_joy_differ_over_whether_the_object_adds_a_special_formal_description
    {A : Type}
    (addsSpecialObject groundsNewHabit : A → Prop)
    (hope joy : A)
    (arduousPossible : addsSpecialObject hope)
    (delight : ¬ addsSpecialObject joy)
    (specification : ∀ a, groundsNewHabit a → addsSpecialObject a) :
    addsSpecialObject hope ∧ ¬ groundsNewHabit joy := ⟨arduousPossible, fun h => delight (specification joy h)⟩

/-- II-II.28.4, ad 3. Paul’s command can reach a subsequent act of charity. The priority of love to joy is supplied by the earlier analysis of the appetitive movements. -/
theorem a_commanded_subsequent_act_can_follow_love_in_the_previously_established_order
    (commanded : Aquinas.MoralPassions.Passion → Prop)
    (philippians : commanded .joy) :
    commanded .joy ∧ Aquinas.MoralPassionOrder.stage .love < Aquinas.MoralPassionOrder.stage .joy :=
  ⟨philippians, Nat.lt_trans Aquinas.MoralPassionOrder.love_desire_enjoyment.1
    Aquinas.MoralPassionOrder.love_desire_enjoyment.2⟩

end Aquinas.JoyParticipationAndRestDisputed
