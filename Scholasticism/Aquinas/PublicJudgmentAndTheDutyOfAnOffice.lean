import Scholasticism.Aquinas.ActingForTheChurchAndRetainingOrders

namespace Aquinas.PublicJudgmentAndTheDutyOfAnOffice

/-- III.82.9, arg. 1. The objector takes declining the sacrament from a particular minister to constitute shunning God’s sacrament itself. The reply gives a case where the two judgments separate. -/
theorem augustines_rule_against_shunning_gods_sacrament_yields_permission_to_receive_here_only_under_an_additional_identification
    {A : Type}
    (occasion : A)
    (sacrament forbiddenToShun mustAcceptHere : A → Prop)
    (divineGift : sacrament occasion)
    (principle : ∀ a, sacrament a → forbiddenToShun a)
    (identification : ∀ a, forbiddenToShun a → mustAcceptHere a) :
    mustAcceptHere occasion := identification _ (principle _ divineGift)

/-- III.82.9, ad 1. Aquinas keeps the host fixed across two occasions. The communicant venerates it even where receiving it now would join the minister’s fault. A lawful priest can subsequently administer it if reserved. -/
theorem the_same_consecrated_gift_can_be_venerated_and_later_received_lawfully_after_the_first_ministers_administration_is_declined
    {H : Type}
    (host : H)
    (consecrated reserved adore licitHere licitLater : H → Prop)
    (gift : consecrated host)
    (kept : reserved host)
    (refuse : ¬ licitHere host)
    (veneration : ∀ h, consecrated h → adore h)
    (nextMinister : ∀ h, consecrated h → reserved h → licitLater h) :
    (adore host ∧ ¬ licitHere host ∧ licitLater host) ∧ ¬ (∀ h, adore h → licitHere h) := ⟨⟨veneration _ gift,refuse,nextMinister _ gift kept⟩,fun h => refuse (h _ (veneration _ gift))⟩

/-- III.82.9, arg. 2. The argument needs a rule connecting the sacrament’s signification of unity with the lawfulness of participation at this celebration. -/
theorem the_objection_moves_from_the_figure_of_the_mystical_body_to_a_members_permission_to_share_in_a_particular_offering
    {R : Type}
    (offering : R)
    (containsBody figuresUnity permitted : R → Prop)
    (real : containsBody offering)
    (sign : ∀ r, containsBody r → figuresUnity r)
    (permission : ∀ r, figuresUnity r → permitted r) :
    permitted offering := permission _ (sign _ real)

/-- III.82.9, ad 2. The real body received is the ground of the signification. Aquinas adds the condition of worthy reception or ministry for enjoying its fruit, distinguishing these two scopes. -/
theorem a_sacrament_can_signify_the_unity_which_its_unworthy_minister_or_recipient_fails_to_share_as_fruit
    {P : Type}
    (minister : P)
    (handlesTrueBody worthy enjoysUnity : P → Prop)
    (sign : handlesTrueBody minister)
    (unworthy : ¬ worthy minister)
    (condition : ∀ p, enjoysUnity p → worthy p) :
    (handlesTrueBody minister ∧ ¬ enjoysUnity minister) ∧ ¬ (∀ p, handlesTrueBody p → enjoysUnity p) := Aquinas.TheObjectReceivedAndTheProfessionMade.augustines_condition_of_formed_faith_restricts_spiritual_eating_without_excluding_every_sacramental_reception minister handlesTrueBody enjoysUnity worthy sign unworthy condition

/-- III.82.9, arg. 3. The objection compares the specific prohibition with graver faults. It assumes a disciplinary response would increase monotonically with gravity. -/
theorem a_disciplinary_prohibition_for_a_lesser_fault_with_a_graver_unprohibited_case_challenges_a_rule_ordered_only_by_gravity
    {F : Type}
    (lesser graver : F)
    (moreGrave : F → F → Prop)
    (hearingForbidden : F → Prop)
    (ranking : moreGrave graver lesser)
    (exception : ¬ hearingForbidden graver)
    (scale : ∀ a b, moreGrave a b → hearingForbidden b → hearingForbidden a) :
    ¬ hearingForbidden lesser := fun h => exception (scale _ _ ranking h)

/-- III.82.9, ad 3. Aquinas attributes the specific rule to the frequency of the temptation, then limits it to public notoriety. The three grounds have the same consequence while a privately suspected case can lack it. -/
theorem a_sentence_or_judicial_confession_or_indisputably_public_fact_supplies_the_notoriety_required_by_the_specific_prohibition
    {P : Type}
    (publicCase hidden : P)
    (convicted confessed manifest notorious barred : P → Prop)
    (evidence : convicted publicCase ∨ confessed publicCase ∨ manifest publicCase)
    (grounds : ∀ p, notorious p ↔ (convicted p ∨ confessed p ∨ manifest p))
    (none : ¬ convicted hidden ∧ ¬ confessed hidden ∧ ¬ manifest hidden)
    (discipline : ∀ p, barred p ↔ notorious p) :
    (barred publicCase ∧ ¬ barred hidden) ∧ publicCase ≠ hidden := by
  have yes := (discipline _).mpr ((grounds _).mpr evidence)
  have no : ¬ barred hidden := fun h => ((grounds _).mp ((discipline _).mp h)).elim none.1 (fun other => other.elim none.2.1 none.2.2)
  exact ⟨⟨yes,no⟩,fun eq => no (eq ▸ yes)⟩

/-- III.82.9, s. c.. Gregory’s example offers the prospect of recovering his father’s favor by accepting communion from an Arian bishop. The described refusal supplies a witness against the claim that devotion always requires acceptance from whoever offers. -/
theorem gregorys_account_of_hermenegild_exhibits_a_refusal_of_a_specific_administration_that_is_compatible_with_devotion
    {P : Type}
    (son : P)
    (devoted offered accepts : P → Prop)
    (faith : devoted son)
    (approach : offered son)
    (refusal : ¬ accepts son) :
    (devoted son ∧ offered son ∧ ¬ accepts son) ∧ ¬ (∀ p, devoted p → offered p → accepts p) := ⟨⟨faith,approach,refusal⟩,fun h => refusal (h _ faith approach)⟩

/-- III.82.9, co.. Aquinas distinguishes the minister’s responsibility before God from the recipient’s duty towards an act subject to ecclesial judgment. The gloss on 1 Corinthians 5 refuses to make an observer’s suspicion a private tribunal. -/
theorem the_ministers_private_fault_and_the_public_ground_for_another_persons_withdrawal_can_have_different_extensions
    {P : Type}
    (hidden sentenced : P)
    (suspected condemned forbiddenToAttend wrongForMinister : P → Prop)
    (suspicion : suspected hidden)
    (noSentence : ¬ condemned hidden)
    (personal : wrongForMinister hidden)
    (publicCase : condemned sentenced)
    (requisite : ∀ p, forbiddenToAttend p → condemned p)
    (disciplinary : ∀ p, condemned p → forbiddenToAttend p) :
    (wrongForMinister hidden ∧ ¬ forbiddenToAttend hidden) ∧ forbiddenToAttend sentenced ∧ ¬ (∀ p, wrongForMinister p → forbiddenToAttend p) := by
  have distinction := Aquinas.Tertia.private_suspicion_cannot_establish_the_public_prohibition_of_communion_with_a_minister P hidden suspected condemned forbiddenToAttend suspicion noSentence requisite
  exact ⟨⟨personal,distinction.2⟩,disciplinary _ publicCase,fun h => distinction.2 (h _ personal)⟩

/-- III.82.10, arg. 1. The objection generalizes from a duty of providing sacraments to assigned souls to an alleged duty only where such a charge exists. -/
theorem extending_the_recipient_based_condition_for_other_ministries_to_every_priestly_duty_would_exempt_an_unassigned_priest
    {P : Type}
    (priest : P)
    (assigned dutyToCelebrate owesRecipientService : P → Prop)
    (noCharge : ¬ assigned priest)
    (rule : ∀ p, owesRecipientService p → assigned p)
    (analogy : ∀ p, dutyToCelebrate p → owesRecipientService p) :
    ¬ dutyToCelebrate priest := fun h => noCharge (rule _ (analogy _ h))

/-- III.82.10, ad 1. The reply locates completion of the Eucharist in the consecration and its offering to God. The other sacraments considered here reach completion in the use of those entrusted to the minister. -/
theorem the_duty_attached_to_the_eucharistic_offering_can_bind_a_priest_who_lacks_a_charge_to_administer_other_sacraments
    {P : Type}
    (priest : P)
    (ordered assigned owesOffering owesParochialService : P → Prop)
    (commission : ordered priest)
    (noCharge : ¬ assigned priest)
    (sacrifice : ∀ p, ordered p → owesOffering p)
    (care : ∀ p, owesParochialService p → assigned p) :
    (owesOffering priest ∧ ¬ owesParochialService priest) ∧ ¬ (∀ p, owesOffering p → assigned p) := ⟨⟨sacrifice _ commission,fun h => noCharge (care _ h)⟩,fun h => noCharge (h _ (sacrifice _ commission))⟩

/-- III.82.10, arg. 2. The objection denies that one can be simultaneously required and forbidden to do the very same act. It next asks whether culpable disqualification would confer an advantage. -/
theorem the_no_conflict_rule_exempts_a_forbidden_priest_if_the_obligation_is_construed_as_celebrating_in_his_present_state
    {P : Type}
    (priest : P)
    (mayActNow mustActNow : P → Prop)
    (forbidden : ¬ mayActNow priest)
    (consistency : ∀ p, mustActNow p → mayActNow p) :
    ¬ mustActNow priest := fun h => forbidden (consistency _ h)

/-- III.82.10, ad 2. Aquinas removes the duty during a prohibition, while treating the lost fruit as a deprivation. An unsentenced priest can repent and celebrate, so an obligation that allows prior repentance need not command sin. -/
theorem deprivation_by_sentence_and_fault_open_to_repentance_produce_different_results_for_the_present_obligation
    {P : Type}
    (barred unbarred : P)
    (sentence duty lostFruit pathByRepentance : P → Prop)
    (judgment : sentence barred)
    (deprivation : ∀ p, sentence p → ¬ duty p ∧ lostFruit p)
    (ordinary : ¬ sentence unbarred)
    (remedy : ∀ p, ¬ sentence p → duty p ∧ pathByRepentance p) :
    (¬ duty barred ∧ lostFruit barred) ∧ (duty unbarred ∧ pathByRepentance unbarred) ∧ barred ≠ unbarred := ⟨deprivation _ judgment,remedy _ ordinary,fun eq => ordinary (eq ▸ judgment)⟩

/-- III.82.10, arg. 3. The objection joins Gelasius’s distinction between a condition at ordination and subsequent illness to the possibility of inability to celebrate. It exhibits the failure of an unrestricted inference from dignity. -/
theorem retained_priestly_dignity_in_a_physically_impeded_minister_challenges_an_unqualified_duty_of_immediate_exercise
    {P : Type}
    (priest : P)
    (ordered able obligedNow : P → Prop)
    (dignity : ordered priest)
    (impediment : ¬ able priest)
    (limit : ∀ p, obligedNow p → able p) :
    (ordered priest ∧ ¬ obligedNow priest) ∧ ¬ (∀ p, ordered p → obligedNow p) := by
  have no : ¬ obligedNow priest := fun h => impediment (limit _ h)
  exact ⟨⟨dignity,no⟩,fun h => no (h _ dignity)⟩

/-- III.82.10, ad 3. Aquinas’s historical example distinguishes an impediment limited to a public celebration from a further loss of physical capacity. The two cases preserve orders while differing about possible private exercise. -/
theorem an_impediment_to_public_celebration_and_an_inability_to_celebrate_at_all_are_different_conditions_in_the_final_example
    {P : Type}
    (restricted unable : P)
    (ordered publicExercise privateExercise : P → Prop)
    (standing : ordered restricted ∧ ordered unable)
    (restriction : ¬ publicExercise restricted)
    (privateCase : privateExercise restricted)
    (incapacity : ¬ privateExercise unable) :
    (ordered restricted ∧ ¬ publicExercise restricted ∧ privateExercise restricted) ∧ (ordered unable ∧ ¬ privateExercise unable) ∧ restricted ≠ unable := ⟨⟨standing.1,restriction,privateCase⟩,⟨standing.2,incapacity⟩,fun eq => incapacity (eq ▸ privateCase)⟩

/-- III.82.10, s. c.. The priest’s prayer compares two faults rather than conferring a permission for unworthy action. Its ordering is sufficient to refute a claim that fearful omission is free of fault. -/
theorem the_prayer_weighing_neglect_more_gravely_than_fear_of_unworthiness_does_not_treat_refusal_on_that_ground_as_faultless
    {A : Type}
    (unworthy neglect : A)
    (graver : A → A → Prop)
    (fault : A → Prop)
    (comparison : graver neglect unworthy)
    (approach : fault unworthy)
    (scale : ∀ a b, graver a b → fault b → fault a) :
    fault unworthy ∧ fault neglect := ⟨approach,scale _ _ comparison approach⟩

/-- III.82.10, co.. From 2 Corinthians 6 Aquinas infers a duty to use a received gift on a suitable occasion. The offering to God supplies such an occasion in addition to the faithful’s need. His proposal about principal feasts is expressly qualified. -/
theorem an_opportunity_to_offer_to_god_can_arise_without_parochial_charge_so_total_voluntary_refusal_leaves_a_duty_undischarged
    {P : Type}
    (priest : P)
    (hasGift occasion assigned owesSome neverCelebrates dischargesDuty : P → Prop)
    (commission : hasGift priest)
    (opportunity : occasion priest)
    (noCharge : ¬ assigned priest)
    (office : ∀ p, hasGift p ∧ occasion p → owesSome p)
    (refusal : neverCelebrates priest)
    (consequence : ∀ p, owesSome p → neverCelebrates p → ¬ dischargesDuty p) :
    (owesSome priest ∧ ¬ assigned priest) ∧ ¬ dischargesDuty priest := by
  let opportunityFor := fun p => hasGift p ∧ occasion p
  have available : opportunityFor priest := ⟨commission,opportunity⟩
  have no := Aquinas.Tertia.an_office_ordered_to_worship_precludes_a_permanent_voluntary_refusal_of_its_act P priest opportunityFor owesSome neverCelebrates dischargesDuty available office refusal consequence
  exact ⟨⟨office _ available,noCharge⟩,no⟩

end Aquinas.PublicJudgmentAndTheDutyOfAnOffice
