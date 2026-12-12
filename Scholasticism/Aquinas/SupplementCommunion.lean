import Scholasticism.Aquinas.SupplementKeys

namespace Aquinas.Supplement

/-- ST Suppl. 22.1. The forum of conscience and the external forum. -/
theorem the_external_forum_requires_judicial_authority_beyond_parochial_order
    (E : Type)
    (parishPriest : E)
    (holdsOrder judgesExternally mayCensure : E → Prop)
    (order : holdsOrder parishPriest)
    (noCommission : ¬ judgesExternally parishPriest)
    (forum : ∀ x, mayCensure x → judgesExternally x)
    : holdsOrder parishPriest ∧ ¬ mayCensure parishPriest := ⟨order, fun h => noCommission (forum parishPriest h)⟩

/-- ST Suppl. 22.2. A nonpriest judge and a sacramental minister. -/
theorem external_jurisdiction_can_support_a_censure_by_a_nonpriest
    (E : Type)
    (official : E)
    (judicialAuthority priest mayCensure administersSacrament : E → Prop)
    (office : judicialAuthority official)
    (lay : ¬ priest official)
    (court : ∀ x, judicialAuthority x → mayCensure x)
    (order : ∀ x, administersSacrament x → priest x)
    : mayCensure official ∧ ¬ administersSacrament official := ⟨court official office, fun h => lay (order official h)⟩

/-- ST Suppl. 22.3. Suspending order or jurisdiction. -/
theorem suspension_from_jurisdiction_blocks_the_jurisdictional_act
    (E : Type)
    (official : E)
    (suspended activeJurisdiction mayCensure : E → Prop)
    (restriction : suspended official)
    (office : ∀ x, suspended x → ¬ activeJurisdiction x)
    (act : ∀ x, mayCensure x → activeJurisdiction x)
    : ¬ mayCensure official := fun h => office official restriction (act official h)

/-- ST Suppl. 22.4. The relation between judge and subject. -/
theorem a_judge_cannot_impose_a_censure_on_himself
    (E : Type)
    (judges censures : E → E → Prop)
    (authority : ∀ x y, censures x y → judges x y)
    (strict : ∀ x, ¬ judges x x)
    : ∀ x, ¬ censures x x := fun x h => strict x (authority x x h)

/-- ST Suppl. 22.5. Collective action and individual liability. -/
theorem a_dissenting_member_blocks_an_indiscriminate_sentence
    (E : Type)
    (member agreesWithFault liable : E → Prop)
    (dissenter : ∃ x, member x ∧ ¬ agreesWithFault x)
    (individual : ∀ x, liable x → agreesWithFault x)
    : ¬ (∀ x, member x → liable x) := fun indiscriminate => dissenter.elim (fun x ⟨included, dissents⟩ => dissents (individual x (indiscriminate x included)))

/-- ST Suppl. 22.6. Reiteration and a new ground. -/
theorem distinct_grounds_can_support_distinct_censures
    (E F : Type)
    (first second : E)
    (sentence : E → F)
    (ground : F → E)
    (different : first ≠ second)
    (individuation : ∀ c, ground (sentence c) = c)
    : sentence first ≠ sentence second := fun h => different ((individuation first).symm.trans ((congrArg ground h).trans (individuation second)))

/-- ST Suppl. 23.1. Necessity and the limits on association. -/
theorem a_requirement_of_charity_can_supply_an_exception_for_necessary_aid
    (E : Type)
    (caseMatter : E)
    (urgentNeed owesAid permittedContact : E → Prop)
    (danger : urgentNeed caseMatter)
    (charity : ∀ x, urgentNeed x → owesAid x)
    (exceptionRule : ∀ x, owesAid x → permittedContact x)
    : permittedContact caseMatter := exceptionRule caseMatter (charity caseMatter danger)

/-- ST Suppl. 23.2. Participation in a fault and an ordinary encounter. -/
theorem material_contact_is_distinguished_from_aiding_the_offense
    (E : Type)
    (encounter : E)
    (ordinaryContact assistsCrime includesAccomplices lesserCensure : E → Prop)
    (meeting : ordinaryContact encounter)
    (neutral : ¬ assistsCrime encounter)
    (unrestricted : ¬ includesAccomplices encounter)
    (classification : ∀ x, ordinaryContact x → ¬ assistsCrime x → ¬ includesAccomplices x → lesserCensure x)
    : lesserCensure encounter := classification encounter meeting neutral unrestricted

/-- ST Suppl. 23.3. Gravity of voluntary association. -/
theorem a_fleeting_contact_lacking_the_grave_conditions_is_not_mortal_under_the_favored_opinion
    (E : Type)
    (word : E)
    (assistsCrime sharesWorship contempt mortal : E → Prop)
    (limits : ¬ assistsCrime word ∧ ¬ sharesWorship word ∧ ¬ contempt word)
    (favored : ∀ e, mortal e → assistsCrime e ∨ sharesWorship e ∨ contempt e)
    : ¬ mortal word := fun h => (favored word h).elim limits.1 (fun other => other.elim limits.2.1 limits.2.2)

/-- ST Suppl. 24.1. Competence to lift a censure. -/
theorem a_judicial_censure_can_be_lifted_by_a_competent_superior
    (E F : Type)
    (judge superior : E)
    (sentence : F)
    (issued : E → F → Prop)
    (presidesOver : E → E → Prop)
    (competentToLift : E → F → Prop)
    (judicial : issued judge sentence)
    (hierarchy : presidesOver superior judge)
    (rule : ∀ x y c, presidesOver x y → issued y c → competentToLift x c)
    : competentToLift superior sentence := rule superior judge sentence hierarchy judicial

/-- ST Suppl. 24.2. The will and the removal of a penalty. -/
theorem lifting_an_externally_imposed_penalty_does_not_require_consent_in_the_same_way_as_pardon
    (E : Type)
    (person : E)
    (unwilling penaltyLifted guiltRemitted : E → Prop)
    (caseMatter : unwilling person ∧ penaltyLifted person)
    (inward : ∀ x, guiltRemitted x → ¬ unwilling x)
    : penaltyLifted person ∧ ¬ guiltRemitted person := ⟨caseMatter.2, fun h => inward person h caseMatter.1⟩

/-- ST Suppl. 24.3. Independent sentences and the scope of an absolution. -/
theorem remission_of_one_independent_censure_need_not_remove_another
    (E : Type)
    (first second : E)
    (lifted remainsBound : E → Prop)
    (removed : lifted first)
    (otherSentence : ¬ lifted second)
    (force : ∀ c, ¬ lifted c → remainsBound c)
    : lifted first ∧ remainsBound second := ⟨removed, force second otherSentence⟩

/-- ST Suppl. 25.1. The common treasury and its distribution. -/
theorem satisfaction_assigned_from_a_common_stock_can_be_credited_to_an_individual
    (E F : Type)
    (faithful : E)
    (work : F)
    (common : F → Prop)
    (assigned credited : F → E → Prop)
    (debtReduced : E → Prop)
    (treasury : common work)
    (allocation : assigned work faithful)
    (sharing : ∀ w x, common w → assigned w x → credited w x)
    (satisfaction : ∀ w x, credited w x → debtReduced x)
    : debtReduced faithful := satisfaction work faithful (sharing work faithful treasury allocation)

/-- ST Suppl. 25.2. Measure under the stated conditions. -/
theorem the_declared_measure_of_an_indulgence_depends_on_authority_charity_and_cause
    (E F : Type)
    (grant : E)
    (announced credited : E → F)
    (authorized charitableRecipient piousCause effective : E → Prop)
    (office : authorized grant)
    (charity : charitableRecipient grant)
    (endNature : piousCause grant)
    (conditions : ∀ g, authorized g → charitableRecipient g → piousCause g → effective g)
    (measure : ∀ g, effective g → credited g = announced g)
    : credited grant = announced grant := measure grant (conditions grant office charity endNature)

/-- ST Suppl. 25.3. Temporal means and a spiritual cause. -/
theorem a_temporal_work_can_serve_a_spiritual_end_without_being_its_price
    (E : Type)
    (aid : E)
    (servesCommunity orderedToSpiritual permissibleCause priceOfGrace : E → Prop)
    (commonGood : servesCommunity aid)
    (endNature : ∀ x, servesCommunity x → orderedToSpiritual x)
    (admissible : ∀ x, orderedToSpiritual x → permissibleCause x)
    (freeGift : ¬ priceOfGrace aid)
    : permissibleCause aid ∧ ¬ priceOfGrace aid := ⟨admissible aid (endNature aid commonGood), freeGift⟩

/-- ST Suppl. 26.1. Parochial ministry and distribution of the common treasury. -/
theorem distribution_of_common_satisfaction_requires_public_authority
    (E : Type)
    (assistant : E)
    (ordained controlsCommonGrant mayGrant : E → Prop)
    (office : ordained assistant)
    (limit : ¬ controlsCommonGrant assistant)
    (publicPower : ∀ x, mayGrant x → controlsCommonGrant x)
    : ordained assistant ∧ ¬ mayGrant assistant := ⟨office, fun h => limit (publicPower assistant h)⟩

/-- ST Suppl. 26.2. A delegated grant and the penitential forum. -/
theorem jurisdiction_can_ground_a_grant_without_sacramental_absolution
    (E : Type)
    (delegate : E)
    (authorized priest mayGrant mayAbsolve : E → Prop)
    (commission : authorized delegate)
    (lay : ¬ priest delegate)
    (jurisdiction : ∀ x, authorized x → mayGrant x)
    (order : ∀ x, mayAbsolve x → priest x)
    : mayGrant delegate ∧ ¬ mayAbsolve delegate := ⟨jurisdiction delegate commission, fun h => lay (order delegate h)⟩

/-- ST Suppl. 26.3. Plenary and limited jurisdiction. -/
theorem the_measure_of_a_delegated_grant_is_limited_by_its_commission
    (E : Type)
    (grant : E)
    (withinCommission exceedsCommission episcopallyAuthorized : E → Prop)
    (excess : exceedsCommission grant)
    (boundary : ∀ g, exceedsCommission g → ¬ withinCommission g)
    (localRule : ∀ g, episcopallyAuthorized g → withinCommission g)
    : ¬ episcopallyAuthorized grant := fun h => boundary grant excess (localRule grant h)

/-- ST Suppl. 26.4. Personal sin and the source of the benefit. -/
theorem personal_merit_is_not_the_treasury_used_for_the_grant
    (E : Type)
    (minister : E)
    (retainsJurisdiction personallyHoly authorizedToApply : E → Prop)
    (authority : retainsJurisdiction minister)
    (privation : ¬ personallyHoly minister)
    (commonTreasury : ∀ x, retainsJurisdiction x → authorizedToApply x)
    : authorizedToApply minister ∧ ¬ personallyHoly minister := ⟨commonTreasury minister authority, privation⟩

/-- ST Suppl. 27.1. The disposition of the recipient. -/
theorem unremitted_mortal_guilt_precludes_the_specified_remission_of_penalty
    (E : Type)
    (penitent : E)
    (mortalGuilt charity receivesIndulgence : E → Prop)
    (unreconciled : mortalGuilt penitent)
    (incompatibility : ∀ x, mortalGuilt x → ¬ charity x)
    (requirement : ∀ x, receivesIndulgence x → charity x)
    : ¬ receivesIndulgence penitent := fun h => incompatibility penitent unreconciled (requirement penitent h)

/-- ST Suppl. 27.2. State of life and the common gift. -/
theorem the_same_conditions_can_apply_to_religious_and_secular_recipients
    (E : Type)
    (religious secular : E)
    (charitable performsWork receives : E → Prop)
    (first : charitable religious ∧ performsWork religious)
    (second : charitable secular ∧ performsWork secular)
    (sharing : ∀ x, charitable x → performsWork x → receives x)
    : receives religious ∧ receives secular := ⟨sharing religious first.1 first.2, sharing secular second.1 second.2⟩

/-- ST Suppl. 27.3. Failure to perform the specified work. -/
theorem nonperformance_defeats_a_conditioned_grant
    (E F : Type)
    (recipient : E)
    (work : F)
    (performs : E → F → Prop)
    (receives : E → Prop)
    (condition : ∀ x, receives x → performs x work)
    (omission : ¬ performs recipient work)
    : ¬ receives recipient := fun h => omission (condition recipient h)

/-- ST Suppl. 27.4. Sharing in a grant made for others. -/
theorem a_prelate_can_share_a_general_grant_without_being_its_sole_inducement
    (E : Type)
    (prelate : E)
    (includedInGeneralGrant meetsConditions receives personalInducement : E → Prop)
    (scope : includedInGeneralGrant prelate)
    (work : meetsConditions prelate)
    (benefit : ∀ x, includedInGeneralGrant x → meetsConditions x → receives x)
    (officer : ¬ personalInducement prelate)
    : receives prelate ∧ ¬ personalInducement prelate := ⟨benefit prelate scope work, officer⟩

end Aquinas.Supplement
