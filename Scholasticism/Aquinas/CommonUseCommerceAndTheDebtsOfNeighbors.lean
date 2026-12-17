import Scholasticism.Aquinas.TheChoiceOfOfficersAndTheLimitsOfRoyalPower

namespace Aquinas.CommonUseCommerceAndTheDebtsOfNeighbors

/-- I-II.105.2, arg. 1. The objection cites the permission in Deuteronomy 23 and assumes that taking any quantity conflicts with peace. The reply distinguishes licensed use on the spot. -/
theorem the_permission_to_eat_from_a_neighbors_vineyard_would_threaten_peace_if_every_use_of_anothers_property_were_an_injury
    {A : Type}
    (meal : A)
    (usesAnotherHolding allowed injures peaceful : A → Prop)
    (vineyard : usesAnotherHolding meal ∧ allowed meal)
    (assumption : ∀ a, usesAnotherHolding a → injures a)
    (peace : ∀ a, injures a → ¬ peaceful a) :
    allowed meal ∧ ¬ peaceful meal := ⟨vineyard.2,peace meal (assumption meal vineyard.1)⟩

/-- I-II.105.2, ad 1. The legal distinction limits damage while habituating people to share. Romans 13:8, First John 3:17 and First Timothy 6:18 connect the practice to neighborly love. -/
theorem permission_to_eat_at_the_vine_does_not_grant_permission_to_carry_away_its_produce
    {A : Type}
    (eating removing : A)
    (onSiteMeal carriesAway allowed : A → Prop)
    (actions : onSiteMeal eating ∧ carriesAway removing)
    (permission : ∀ a, onSiteMeal a → allowed a)
    (boundary : ∀ a, carriesAway a → ¬ allowed a) :
    (allowed eating ∧ ¬ allowed removing) ∧ eating ≠ removing := by
  have yes := permission eating actions.1
  have no := boundary removing actions.2
  exact ⟨⟨yes,no⟩,fun eq => no (eq ▸ yes)⟩

/-- I-II.105.2, arg. 2. Numbers 27 allows an inheritance to pass to a daughter in the absence of a son. The objector appeals to a political danger drawn from Aristotle. -/
theorem the_objection_from_landed_property_passing_to_daughters_needs_a_rule_extending_a_political_risk_to_every_such_inheritance
    {C : Type}
    (estate : C)
    (withoutSon passesToDaughter harmsCity : C → Prop)
    (vacancy : withoutSon estate)
    (numbers : ∀ c, withoutSon c → passesToDaughter c)
    (political : ∀ c, passesToDaughter c → harmsCity c) :
    passesToDaughter estate ∧ harmsCity estate := by
  have h := numbers estate vacancy
  exact ⟨h,political estate h⟩

/-- I-II.105.2, ad 2. Numbers 27 and 36 are read together. The first provides a family successor, the second adds an intratribal condition to the historical rule. -/
theorem inheritance_by_a_daughter_in_the_absence_of_a_son_can_preserve_both_family_succession_and_the_tribal_allotment
    {E : Type}
    (estate : E)
    (lacksSon hasDaughter daughterSucceeds withinTribe familyRetains tribeRetains : E → Prop)
    (house : lacksSon estate ∧ hasDaughter estate)
    (numbersTwentySeven : ∀ e, lacksSon e → hasDaughter e → daughterSucceeds e)
    (heir : ∀ e, daughterSucceeds e → familyRetains e)
    (numbersThirtySix : withinTribe estate)
    (territory : ∀ e, daughterSucceeds e → withinTribe e → tribeRetains e) :
    daughterSucceeds estate ∧ familyRetains estate ∧ tribeRetains estate := by
  have h := numbersTwentySeven estate house.1 house.2
  exact ⟨h,heir estate h,territory estate h numbersThirtySix⟩

/-- I-II.105.2, arg. 3. The objection joins the social need for exchange to a concept of sale which excludes a time-limited grant. -/
theorem reversion_at_the_jubilee_would_destroy_every_sale_only_if_a_sale_had_to_convey_an_irrevocable_title
    {P : Type}
    (allotment : P)
    (reverts permanentlyAlienated effectiveSale : P → Prop)
    (jubilee : reverts allotment)
    (natureOfReversion : ∀ p, reverts p → ¬ permanentlyAlienated p)
    (assumption : ∀ p, effectiveSale p → permanentlyAlienated p) :
    ¬ effectiveSale allotment := fun h => natureOfReversion allotment jubilee (assumption allotment h)

/-- I-II.105.2, ad 3. The field and the rural dwelling serving it revert, whereas the city house can pass permanently. Aquinas distinguishes an assignable field of fixed extent from a city’s possible growth in houses. -/
theorem the_exception_for_a_walled_town_depends_on_how_a_house_relates_to_the_original_tribal_allotment
    {P : Type}
    (field rural urban : P)
    (allotted servesAllotment urbanDwelling reverts mayPassPermanently : P → Prop)
    (fieldDatum : allotted field)
    (farm : servesAllotment rural)
    (city : urbanDwelling urban)
    (protection : ∀ p, allotted p ∨ servesAllotment p → reverts p)
    (exception : ∀ p, urbanDwelling p → mayPassPermanently p)
    (effects : ∀ p, mayPassPermanently p → ¬ reverts p) :
    (reverts field ∧ reverts rural) ∧ (mayPassPermanently urban ∧ ¬ reverts urban) ∧ rural ≠ urban := by
  have r := protection rural (Or.inr farm)
  have u := exception urban city
  have no := effects urban u
  exact ⟨⟨protection field (Or.inl fieldDatum),r⟩,⟨u,no⟩,fun eq => no (eq ▸ r)⟩

/-- I-II.105.2, arg. 4. The Latin names creditors and what they received; the Dominican rendering supplies pledges. Sirach 29 separately concerns lenders who fear loss. One can report the latter concern without an actual retention of collateral by that lender. -/
theorem a_creditor_retaining_a_pledge_and_a_creditor_fearing_loss_on_a_loan_concern_two_directions_of_return
    {P G : Type}
    (lender borrower : P)
    (loan pledge : G)
    (received : P → G → Prop)
    (fearsLoss : P → Prop)
    (returns : P → G → Prop)
    (exchange : received borrower loan ∧ received lender pledge)
    (sirach : fearsLoss lender)
    (fulfills : returns lender pledge)
    (goods : loan ≠ pledge) :
    (received borrower loan ∧ received lender pledge ∧ loan ≠ pledge) ∧ (fearsLoss lender ∧ returns lender pledge) ∧ ¬ (∀ p, fearsLoss p → ¬ returns p pledge) := ⟨⟨exchange.1,exchange.2,goods⟩,⟨sirach,fulfills⟩,fun all => all lender sirach fulfills⟩

/-- I-II.105.2, ad 4. The reply distinguishes willingness to lend, protection of necessities, restraint in collection and the seventh-year release. The proof takes the debtor who lacks means and the garment needed that evening. -/
theorem preserving_a_debtors_essential_cloak_and_releasing_an_unpayable_debt_do_not_depend_on_denying_the_earlier_loan
    {P G : Type}
    (debtor : P)
    (cloak : G)
    (borrowed unable releaseYear remitted : P → Prop)
    (essential secured returnedToday : G → Prop)
    (debt : borrowed debtor ∧ unable debtor ∧ releaseYear debtor)
    (relief : ∀ p, borrowed p → unable p → releaseYear p → remitted p)
    (pledge : essential cloak ∧ secured cloak)
    (exodus : ∀ g, essential g → secured g → returnedToday g) :
    (borrowed debtor ∧ remitted debtor) ∧ (secured cloak ∧ returnedToday cloak) ∧ ¬ (∀ p, remitted p → ¬ borrowed p) := by
  have freed := relief debtor debt.1 debt.2.1 debt.2.2
  exact ⟨⟨debt.1,freed⟩,⟨pledge.2,exodus cloak pledge.1 pledge.2⟩,fun all => all debtor freed debt.1⟩

/-- I-II.105.2, arg. 5. The objection invokes 2 Maccabees 3 and the oath in Exodus 22. The inadequacy conclusion depends on the claim that an oath could never suffice in a case of loss. -/
theorem the_priests_prayer_for_deposited_goods_and_an_oath_after_loss_leave_open_how_much_safeguarding_the_law_requires
    {C : Type}
    (loss : C)
    (entrusted oathAlone adequate : C → Prop)
    (treasury : entrusted loss)
    (exodus : oathAlone loss)
    (rule : ∀ c, entrusted c → oathAlone c → ¬ adequate c) :
    entrusted loss ∧ ¬ adequate loss := ⟨treasury,rule loss treasury exodus⟩

/-- I-II.105.2, ad 5. The deposit serves its owner, the loan its recipient. In the chosen deposit examples unavoidable loss requires an oath, whereas a negligent loss imposes restitution. -/
theorem unavoidable_loss_and_a_preventable_failure_of_custody_have_different_consequences_under_the_rule_for_deposits
    {C : Type}
    (storm negligence : C)
    (deposit unavoidable preventable sworn owedReplacement : C → Prop)
    (occurrences : (deposit storm ∧ unavoidable storm) ∧ (deposit negligence ∧ preventable negligence))
    (discharge : ∀ c, deposit c → unavoidable c → sworn c ∧ ¬ owedReplacement c)
    (negligenceRule : ∀ c, deposit c → preventable c → owedReplacement c) :
    (sworn storm ∧ ¬ owedReplacement storm) ∧ owedReplacement negligence ∧ ¬ (∀ c, deposit c → owedReplacement c) := by
  have cleared := discharge storm occurrences.1.1 occurrences.1.2
  exact ⟨cleared,negligenceRule negligence occurrences.2.1 occurrences.2.2,fun all => cleared.2 (all storm occurrences.1.1)⟩

/-- I-II.105.2, arg. 6. The objection treats the leasing of personal labor and the letting of a house as sufficient for the same timing rule. -/
theorem the_analogy_from_a_landlords_rent_to_a_laborers_pay_transfers_a_payment_term_from_the_common_category_of_hire
    {T : Type}
    (rent wage : T)
    (hire mustPayToday : T → Prop)
    (twoKinds : hire rent ∧ hire wage)
    (tenancy : ¬ mustPayToday rent)
    (parity : ∀ x y, hire x → hire y → ¬ mustPayToday x → ¬ mustPayToday y) :
    ¬ mustPayToday wage := parity rent wage twoKinds.1 twoKinds.2 tenancy

/-- I-II.105.2, ad 6. Leviticus 19 and the worker’s dependence on that day’s earnings justify prompt payment. The comparison is with a lessor able to wait in Aquinas’s example. -/
theorem dependence_on_daily_earnings_supplies_an_urgency_missing_from_the_mere_description_of_both_contracts_as_hire
    {P : Type}
    (worker lessor : P)
    (receivesHire needsDailyPay canWait promptDue : P → Prop)
    (labor : receivesHire worker ∧ needsDailyPay worker)
    (lease : receivesHire lessor ∧ canWait lessor)
    (necessity : ∀ p, needsDailyPay p → promptDue p)
    (sufficiency : ∀ p, canWait p → ¬ needsDailyPay p) :
    (receivesHire worker ∧ promptDue worker) ∧ (receivesHire lessor ∧ ¬ needsDailyPay lessor) ∧ ¬ (∀ p, receivesHire p → needsDailyPay p) := by
  have waitRule := sufficiency lessor lease.2
  exact ⟨⟨labor.1,necessity worker labor.2⟩,⟨lease.1,waitRule⟩,fun all => waitRule (all lessor lease.1)⟩

/-- I-II.105.2, s. c.. The Latin Psalm 147:9, modern 147:20, presents the communication of these judgments to Israel as a particular benefit. The universal order of justice is a separate issue. -/
theorem the_psalms_distinctive_gift_of_disclosed_judgments_varies_by_recipient_without_changing_the_identity_of_the_gift
    {N P : Type}
    (israel other : N)
    (statute : P)
    (disclosed : N → P → Prop)
    (receivedGift : N → Prop)
    (psalm : disclosed israel statute ∧ ¬ disclosed other statute)
    (gift : ∀ n, disclosed n statute → receivedGift n) :
    receivedGift israel ∧ israel ≠ other ∧ ¬ (∀ n, disclosed n statute) := by
  exact ⟨gift israel psalm.1,fun eq => psalm.2 (eq ▸ psalm.1),fun all => psalm.2 (all other)⟩

/-- I-II.105.2, co.. Aquinas reads private holdings alongside common protection and use, including a special provision for the poor, and the further power of possessors to give and exchange. These are distinct grounds of another person’s access. -/
theorem the_gleaning_reserved_for_the_poor_and_a_voluntary_transfer_of_another_portion_are_distinct_ways_of_sharing_private_property
    {G : Type}
    (gleaning gift : G)
    (held relief shared requiresHolderConsent : G → Prop)
    (allotment : held gleaning)
    (levitical : relief gleaning)
    (useRule : ∀ x, relief x → shared x)
    (permission : ¬ requiresHolderConsent gleaning)
    (generosity : held gift ∧ requiresHolderConsent gift)
    (donation : ∀ x, requiresHolderConsent x → shared x) :
    (held gleaning ∧ shared gleaning ∧ ¬ requiresHolderConsent gleaning) ∧ (held gift ∧ shared gift ∧ requiresHolderConsent gift) ∧ gleaning ≠ gift := by
  have share := Aquinas.MoralJudicialReasons.shared_use_can_qualify_private_holding held relief shared gleaning allotment levitical useRule
  exact ⟨⟨share.1,share.2,permission⟩,⟨generosity.1,donation gift generosity.2,generosity.2⟩,fun eq => permission (eq ▸ generosity.2)⟩

end Aquinas.CommonUseCommerceAndTheDebtsOfNeighbors
