import Scholasticism.Aquinas.ReligionAndDevotion

namespace Aquinas.PetitionAndPrayer

/-- II-II.83.1, co.. Requesting an act from a superior exercises practical reason, although the result lies outside the petitioner’s power of command. -/
theorem a_petition_orders_an_act_without_commanding_the_recipient
    {A : Type}
    (petition ordersAnAct exerciseOfReason imposesNecessity : A → Prop)
    (prayer : A)
    (request : petition prayer)
    (directs : ∀ a, petition a → ordersAnAct a)
    (reason : ∀ a, ordersAnAct a → exerciseOfReason a)
    (freeRecipient : ¬ imposesNecessity prayer) :
    exerciseOfReason prayer ∧ ¬ imposesNecessity prayer := ⟨reason prayer (directs prayer request), freeRecipient⟩

/-- II-II.83.2, co.. When providence ordains that a gift arrive through a petition, the resulting gift can fulfill an unchanged disposition. -/
theorem a_stable_providential_order_can_include_petition_among_its_causes
    {C G D : Type}
    (arranges : D → C → G → Prop)
    (occurs : C → Prop)
    (obtained : G → Prop)
    (before after : D)
    (request : C)
    (gift : G)
    (plan : arranges before request gift)
    (stable : before = after)
    (petition : occurs request)
    (causal : ∀ d c g, arranges d c g → occurs c → obtained g) :
    arranges after request gift ∧ obtained gift := ⟨stable ▸ plan, causal before request gift plan petition⟩

/-- II-II.83.3, co.. Prayer confesses dependence on God for goods and thereby expresses the reverence proper to religion. -/
theorem acknowledgment_of_dependence_in_prayer_renders_honor
    {A : Type}
    (acknowledgesSource rendersHonor belongsToReligion : A → Prop)
    (prayer : A)
    (confession : acknowledgesSource prayer)
    (reverence : ∀ a, acknowledgesSource a → rendersHonor a)
    (religion : ∀ a, rendersHonor a → belongsToReligion a) :
    belongsToReligion prayer := religion prayer (reverence prayer confession)

/-- II-II.83.4, co.. Aquinas distinguishes addressing God for grace from asking a saint to pray for the one in need. -/
theorem an_intercessor_can_be_invoked_without_being_the_giver_of_grace
    {P : Type}
    (intercedes grantsGrace : P → Prop)
    (saint god : P)
    (intercession : intercedes saint)
    (distinctive : saint ≠ god)
    (divineGift : ∀ p, grantsGrace p → p = god) :
    ∃ p, intercedes p ∧ ¬ grantsGrace p := ⟨saint, intercession, fun h => distinctive (divineGift saint h)⟩

/-- II-II.83.5, co.. Aquinas exempts the goods that constitute beatitude or lead meritoriously to it from the uncertainty of things admitting harmful use. -/
theorem goods_securely_ordered_to_beatitude_can_be_asked_for_absolutely
    {G : Type}
    (constitutiveOrMeritorious admitsMisuse fitForAbsolutePetition : G → Prop)
    (good : G)
    (endOrWay : constitutiveOrMeritorious good)
    (secure : ∀ g, constitutiveOrMeritorious g → ¬ admitsMisuse g)
    (petition : ∀ g, (¬ admitsMisuse g) → fitForAbsolutePetition g) :
    fitForAbsolutePetition good := petition good (secure good endOrWay)

/-- II-II.83.6, co.. The sufficiency of bodily life can be desired for the exercise of virtue, licensing prayer for it under that description. -/
theorem temporal_support_can_be_petitioned_as_a_means
    {G : Type}
    (supportsVirtue lawfullyDesiredAsMeans mayAskAsMeans : G → Prop)
    (sustenance : G)
    (support : supportsVirtue sustenance)
    (desire : ∀ g, supportsVirtue g → lawfullyDesiredAsMeans g)
    (rule : ∀ g, lawfullyDesiredAsMeans g → mayAskAsMeans g) :
    mayAskAsMeans sustenance := rule sustenance (desire sustenance support)

/-- II-II.83.7, co.. Love requires willing another’s good, and what one ought to desire one can rightly request in prayer. -/
theorem charity_extends_the_scope_of_petition_to_ones_neighbors
    {P : Type}
    (neighbor willsGoodFor mayPrayFor : P → Prop)
    (charity : ∀ p, neighbor p → willsGoodFor p)
    (prayer : ∀ p, willsGoodFor p → mayPrayFor p) :
    ∀ p, neighbor p → mayPrayFor p := fun p h => prayer p (charity p h)

/-- II-II.83.8, co.. The general-benefit argument from the treatment of charity applies to common intercession even when there is personal hostility. -/
theorem common_intercession_includes_an_enemy_who_is_a_neighbor
    {P : Type}
    (neighbor enemy includedInCommonPrayer : P → Prop)
    (person : P)
    (human : neighbor person)
    (enmity : enemy person)
    (common : ∀ p, neighbor p → includedInCommonPrayer p) :
    enemy person ∧ includedInCommonPrayer person := Aquinas.CharityAndItsObjects.common_benefits_must_reach_an_enemy_when_the_general_rule_applies neighbor enemy includedInCommonPrayer person human enmity common

inductive Petition where
  | name | kingdom | will | bread | forgiveness | temptation | deliverance

def petitionOrder : List Petition :=
  [.name, .kingdom, .will, .bread, .forgiveness, .temptation, .deliverance]

inductive Aim where
  | endDesired | directAid | removeObstacle
  deriving DecidableEq

def aim : Petition → Aim
  | .name | .kingdom => .endDesired
  | .will | .bread => .directAid
  | .forgiveness | .temptation | .deliverance => .removeObstacle

/-- II-II.83.9, co. The first two petitions concern the end, the next two direct aids, and the last three the removal of obstacles to the end. -/
theorem the_seven_petitions_order_the_end_before_means_and_the_removal_of_obstacles :
    petitionOrder.map aim =
      [.endDesired, .endDesired, .directAid, .directAid,
       .removeObstacle, .removeObstacle, .removeObstacle] := rfl

/-- II-II.83.10, co.. Aquinas excludes the divine persons and nonrational animals from prayer in its strict sense by different missing conditions. -/
theorem proper_petition_requires_reason_and_a_superior
    {P : Type}
    (prays rational hasSuperior : P → Prop)
    (divinePerson animal : P)
    (prerequisites : ∀ p, prays p → rational p ∧ hasSuperior p)
    (supreme : ¬ hasSuperior divinePerson)
    (nonrational : ¬ rational animal) :
    ¬ prays divinePerson ∧ ¬ prays animal := ⟨fun h => supreme (prerequisites divinePerson h).2, fun h => nonrational (prerequisites animal h).1⟩

/-- II-II.83.11, co.. Aquinas combines the saints’ charity with the earthly neighbor’s capacity to benefit. -/
theorem perfected_charity_can_ground_intercession_for_the_living
    {P : Type}
    (perfectlyLoves : P → Prop)
    (canBenefit : P → Prop)
    (willsGoodFor intercedesFor : P → P → Prop)
    (saint pilgrim : P)
    (charity : perfectlyLoves saint)
    (openToHelp : canBenefit pilgrim)
    (willing : ∀ p q, perfectlyLoves p → canBenefit q → willsGoodFor p q)
    (expression : ∀ p q, willsGoodFor p q → canBenefit q → intercedesFor p q) :
    intercedesFor saint pilgrim := expression saint pilgrim (willing saint pilgrim charity openToHelp) openToHelp

/-- II-II.83.12, co.. The historical liturgical argument requires a prayer offered in the people’s name to be made known to them. -/
theorem common_prayer_calls_for_an_outward_voice_because_the_people_share_it
    {A : Type}
    (inPeoplesName mustBeMadeKnown requiresVoice : A → Prop)
    (commonPrayer : A)
    (publicAct : inPeoplesName commonPrayer)
    (participation : ∀ a, inPeoplesName a → mustBeMadeKnown a)
    (audibleForm : ∀ a, mustBeMadeKnown a → requiresVoice a) :
    requiresVoice commonPrayer := audibleForm commonPrayer (participation commonPrayer publicAct)

/-- II-II.83.13, co.. An initially intended prayer can retain its meritorious character during distraction while losing present spiritual refreshment. -/
theorem initial_intention_and_actual_attention_ground_different_effects
    {A : Type}
    (initialCharitableIntention meritorious attentive presentRefreshment : A → Prop)
    (prayer : A)
    (beginning : initialCharitableIntention prayer)
    (merit : ∀ a, initialCharitableIntention a → meritorious a)
    (attention : ∀ a, presentRefreshment a → attentive a)
    (distraction : ¬ attentive prayer) :
    meritorious prayer ∧ ¬ presentRefreshment prayer := ⟨merit prayer beginning, fun h => distraction (attention prayer h)⟩

/-- II-II.83.14, co.. Other obligations can interrupt actual petition while a continuing charitable desire remains effective. -/
theorem continuing_charitable_desire_is_compatible_with_intervals_between_prayers
    {T : Type}
    (desireContinues actuallyPrays otherwiseOccupied : T → Prop)
    (moment : T)
    (disposition : ∀ t, desireContinues t)
    (duty : otherwiseOccupied moment)
    (exclusivity : ∀ t, otherwiseOccupied t → ¬ actuallyPrays t) :
    ∃ t, desireContinues t ∧ ¬ actuallyPrays t := ⟨moment, disposition moment, exclusivity moment duty⟩

/-- II-II.83.15, co.. Merit proceeds from the charity that moves the worshipper, whereas obtaining the requested gift depends on the divine giver. -/
theorem charity_and_divine_generosity_account_for_different_effects_of_prayer
    {A : Type}
    (charityInAct meritorious givenByGrace obtainsRequest : A → Prop)
    (prayer : A)
    (root : charityInAct prayer)
    (merit : ∀ a, charityInAct a → meritorious a)
    (gift : givenByGrace prayer)
    (bestowal : ∀ a, givenByGrace a → obtainsRequest a) :
    meritorious prayer ∧ obtainsRequest prayer := ⟨merit prayer root, bestowal prayer gift⟩

/-- II-II.83.16, co.. A request for oneself, necessary to salvation, pious and persevering can be heard in mercy even in the absence of a claim of justice. -/
theorem a_sinner_can_be_heard_through_mercy_without_a_claim_of_merit
    {A : Type}
    (forSelf necessaryToSalvation pious persevering heardByMercy meritsAnswer : A → Prop)
    (request : A)
    (selfPrayer : forSelf request)
    (need : necessaryToSalvation request)
    (disposition : pious request)
    (persistence : persevering request)
    (mercy : ∀ a, forSelf a → necessaryToSalvation a → pious a → persevering a → heardByMercy a)
    (noClaim : ¬ meritsAnswer request) :
    ¬ (∀ a, heardByMercy a → meritsAnswer a) := fun h => noClaim (h request (mercy request selfPrayer need disposition persistence))

/-- II-II.83.17, co.. Aquinas distinguishes gratitude for benefits already received from appeal to God’s holiness as two grounds within prayer. -/
theorem thanksgiving_and_obsecration_appeal_to_different_grounds
    {A : Type}
    (appealsToHoliness recallsPastGifts suppliesGround : A → Prop)
    (appeal thanks : A)
    (sacred : appealsToHoliness appeal)
    (grateful : recallsPastGifts thanks)
    (divineGround : ∀ a, appealsToHoliness a → suppliesGround a)
    (receivedGround : ∀ a, recallsPastGifts a → suppliesGround a) :
    suppliesGround appeal ∧ suppliesGround thanks := ⟨divineGround appeal sacred, receivedGround thanks grateful⟩

end Aquinas.PetitionAndPrayer
