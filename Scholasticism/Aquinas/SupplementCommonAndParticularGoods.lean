import Scholasticism.Aquinas.SupplementIndulgenceAndMeasure

namespace Aquinas.Supplement

/-- ST Suppl. 26.1. A parish with a surplus (objection 1). -/
theorem some_surplus_in_each_congregation_does_not_establish_an_inexhaustible_general_stock
    (localSurplus outstanding : Nat)
    (some : 0 < localSurplus)
    (exceedsLocal : localSurplus < outstanding)
    : 0 < localSurplus ∧ ¬ outstanding ≤ localSurplus := ⟨some, Nat.not_le_of_gt exceedsLocal⟩

/-- ST Suppl. 26.1. Representing a particular multitude (objection 2). -/
theorem local_representation_can_establish_authority_over_local_goods_without_establishing_control_of_universal_goods
    (E : Type)
    (prelate : E)
    (representsLocal distributesLocal distributesUniversal : E → Prop)
    (representative : representsLocal prelate)
    (localCommission : ∀ x, representsLocal x → distributesLocal x)
    (limitedScope : ¬ distributesUniversal prelate)
    : distributesLocal prelate ∧ ¬ distributesUniversal prelate := ⟨localCommission prelate representative, limitedScope⟩

/-- ST Suppl. 26.1. Comparison with the public forum (contrary argument 1). -/
theorem the_minor_public_act_counters_a_parish_power_to_grant_only_under_an_order_of_competences
    (E : Type)
    (pastor : E)
    (mayCensure mayGrant : E → Prop)
    (ordinaryLimit : ¬ mayCensure pastor)
    (orderOfPowers : ∀ x, mayGrant x → mayCensure x)
    : ¬ mayGrant pastor := fun h => ordinaryLimit (orderOfPowers pastor h)

/-- ST Suppl. 26.2. A deacon and the two keys (objection 1). -/
theorem exclusive_possession_of_the_priestly_key_excludes_a_nonpriest_only_if_granting_requires_that_key
    (E : Type)
    (deacon : E)
    (holdsOrderKey grantsIndulgence : E → Prop)
    (orderAbsent : ¬ holdsOrderKey deacon)
    (identification : ∀ x, grantsIndulgence x → holdsOrderKey x)
    : ¬ grantsIndulgence deacon := fun h => orderAbsent (identification deacon h)

/-- ST Suppl. 26.2. Magnitude and kind of power (objection 2). -/
theorem a_larger_possible_remission_does_not_imply_the_power_to_give_sacramental_absolution_without_a_common_forum_rule
    (E : Type)
    (delegate : E)
    (canAbsolve canGrant : E → Prop)
    (nonpriest : ¬ canAbsolve delegate)
    (supposedScope : ∀ x, canGrant x → canAbsolve x)
    : ¬ canGrant delegate := fun h => nonpriest (supposedScope delegate h)

/-- ST Suppl. 26.2. Entrusted governance (contrary argument 1). -/
theorem a_nonpriest_entrusted_with_governance_can_be_authorized_to_distribute_without_authority_to_absolve
    (E : Type)
    (delegate : E)
    (governs priest mayGrant mayAbsolve : E → Prop)
    (government : governs delegate)
    (noOrder : ¬ priest delegate)
    (treasury : ∀ x, governs x → mayGrant x)
    (sacramental : ∀ x, mayAbsolve x → priest x)
    : mayGrant delegate ∧ ¬ mayAbsolve delegate := jurisdiction_can_ground_a_grant_without_sacramental_absolution E delegate governs priest mayGrant mayAbsolve government noOrder treasury sacramental

/-- ST Suppl. 26.3. One treasury for the whole Church (objection 1). -/
theorem the_universal_scope_of_the_stock_would_exclude_a_bishop_only_if_delegation_from_the_universal_head_were_impossible
    (E : Type)
    (bishop headOfChurch : E)
    (mayDistribute : E → Prop)
    (different : bishop ≠ headOfChurch)
    (exclusive : ∀ x, mayDistribute x → x = headOfChurch)
    : ¬ mayDistribute bishop := fun h => different (exclusive bishop h)

/-- ST Suppl. 26.3. The authority of the lawgiver (objection 2). -/
theorem reserving_legislation_to_one_office_does_not_resolve_who_may_act_by_another_offices_commission
    (E : Type)
    (bishop : E)
    (legislatesOnPenalty grantsRemission : E → Prop)
    (ordinaryLimit : ¬ legislatesOnPenalty bishop)
    (proposedNecessary : ∀ x, grantsRemission x → legislatesOnPenalty x)
    : ¬ grantsRemission bishop := fun h => ordinaryLimit (proposedNecessary bishop h)

/-- ST Suppl. 26.3. A bishop making a grant (contrary argument 1). -/
theorem the_historical_practice_of_episcopal_grants_is_an_instance_against_blanket_exclusion
    (E : Type)
    (holder : E)
    (bishop makesGrant : E → Prop)
    (office : bishop holder)
    (custom : makesGrant holder)
    : ¬ (∀ x, bishop x → ¬ makesGrant x) := fun h => h holder office custom

/-- ST Suppl. 26.4. A stream and its source (objection 1). -/
theorem the_dry_stream_analogy_would_bar_a_sinful_distributor_only_if_the_grace_distributed_were_his_own
    (E : Type)
    (holder : E)
    (receivesPersonalGrace distributes : E → Prop)
    (privation : ¬ receivesPersonalGrace holder)
    (streamAnalogy : ∀ x, distributes x → receivesPersonalGrace x)
    : ¬ distributes holder := fun h => privation (streamAnalogy holder h)

/-- ST Suppl. 26.4. Giving and receiving (objection 2). -/
theorem inability_to_receive_reaches_inability_to_give_only_if_the_conditions_on_the_two_roles_are_nested
    (E : Type)
    (prelate : E)
    (canReceive canGrant : E → Prop)
    (recipientLimit : ¬ canReceive prelate)
    (supposedNesting : ∀ x, canGrant x → canReceive x)
    : ¬ canGrant prelate := fun h => recipientLimit (supposedNesting prelate h)

/-- ST Suppl. 26.4. Loss of goodness and retention of public office (contrary argument 1). -/
theorem a_personal_fault_that_leaves_jurisdiction_intact_does_not_by_itself_exclude_a_grant
    (E : Type)
    (holder : E)
    (mortallyAtFault retainsAuthority mayGrant : E → Prop)
    (guilt : mortallyAtFault holder)
    (jurisdiction : retainsAuthority holder)
    (governingRule : ∀ x, retainsAuthority x → mayGrant x)
    : mortallyAtFault holder ∧ mayGrant holder := ⟨guilt, governingRule holder jurisdiction⟩

/-- ST Suppl. 26.4. Whose good the prelate distributes (reply 1). -/
theorem another_source_for_the_distributed_good_undercuts_the_dry_stream_analogy
    (E F : Type)
    (holder : E)
    (commonStock personalStock : F)
    (drawsFrom : E → F → Prop)
    (church : drawsFrom holder commonStock)
    (privateLimit : ¬ drawsFrom holder personalStock)
    : commonStock ≠ personalStock := fun h => privateLimit (h ▸ church)

/-- ST Suppl. 26.4. Power to act and benefit received (reply 2). -/
theorem giving_and_receiving_can_reverse_order_when_measured_by_authority_and_by_personal_benefit
    (E : Type)
    (giving receiving : E)
    (authority benefit : E → Nat)
    (greaterPower : authority receiving < authority giving)
    (lesserBenefit : benefit giving < benefit receiving)
    : ¬ (∀ x y, authority x < authority y → benefit x ≤ benefit y) := fun h => Nat.not_le_of_gt lesserBenefit (h receiving giving greaterPower)

end Aquinas.Supplement
