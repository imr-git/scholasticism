import Scholasticism.Lombard.ConversionAndPenance
namespace Lombard

/-- IV.21 cc.4–5. The foundation is part of the exegesis of the builder. SCTA pl-l4d21c4-d1e112, pl-l4d21c5-d1e130, pl-l4d21c5-d1e133. -/
theorem loss_of_works_alone_does_not_establish_the_pauline_case {Person : Type}
    (builder : Person)
    (losesWorks hasFoundation savedThroughFire : Person → Prop)
    (loss : losesWorks builder)
    (noBase : ¬ hasFoundation builder)
    (paul : ∀ p, savedThroughFire p → hasFoundation p) :
    ∃ p, losesWorks p ∧ ¬ savedThroughFire p := by
  exact ⟨builder, loss, fun h => noBase (paul builder h)⟩

/-- IV.22 c.1. The competing readings agree about increased liability. SCTA pl-l4d22c1-d1e209, pl-l4d22c1-d1e218, pl-l4d22c1-d1e222. -/
theorem greater_penalty_underdetermines_return_of_old_guilt {Reading : Type}
    (returnView ingratitudeView : Reading)
    (increased oldGuiltReturns : Reading → Prop)
    (first : increased returnView ∧ oldGuiltReturns returnView)
    (second : increased ingratitudeView ∧ ¬ oldGuiltReturns ingratitudeView) :
    ¬ (∀ r, increased r → oldGuiltReturns r) ∧ ¬ (∀ r, increased r → ¬ oldGuiltReturns r) := by
  exact ⟨fun h => second.2 (h ingratitudeView second.1), fun h => h returnView first.1 first.2⟩

/-- IV.23 c.3, Quaracchi II p. 890 §§230–231. The proviso limits bodily benefit. SCTA pl-l4d23c2-d1e140. -/
theorem anointing_spiritual_relief_need_not_include_bodily_recovery {Person : Type}
    (sick : Person)
    (faithful expedient soulHealed bodyHealed : Person → Prop)
    (devotion : faithful sick)
    (condition : ¬ expedient sick)
    (spiritual : ∀ p, faithful p → soulHealed p)
    (bodily : ∀ p, bodyHealed p → expedient p) :
    ∃ p, soulHealed p ∧ ¬ bodyHealed p := by
  exact ⟨sick, spiritual sick devotion, fun h => condition (bodily sick h)⟩

/-- IV.24 cc.3 and 19. The cantor’s office does not add an eighth grade. SCTA pl-l4d24c3-d1e117, pl-l4d24c19-d1e115. -/
theorem cantor_is_an_office_outside_the_seven_named_orders {Title : Type}
    (cantor : Title)
    (office amongSeven : Title → Prop)
    (sings : office cantor)
    (enumeration : ¬ amongSeven cantor) :
    ¬ (∀ t, office t → amongSeven t) := by
  intro rule
  exact enumeration (rule cantor sings)

/-- IV.25 c.4. The defense of purchasing a separable temporal benefit fails under the stated condition. SCTA pl-l4d25c4-d1e115. -/
theorem an_inseparable_benefit_cannot_be_conveyed_alone {Contract : Type}
    (sale : Contract)
    (conveysBenefit conveysOffice : Contract → Prop)
    (purchase : conveysBenefit sale)
    (inseparable : ∀ c, conveysBenefit c → conveysOffice c) :
    ¬ (conveysBenefit sale ∧ ¬ conveysOffice sale) := by
  intro isolated
  exact isolated.2 (inseparable sale purchase)

/-- IV.26.6, pl-l4d26c6-d1e115–127. Consent and consummation receive distinct referents. SCTA pl-l4d26c6-d1e115, pl-l4d26c6-d1e124, pl-l4d26c6-d1e158. -/
theorem two_nuptial_aspects_signify_distinct_unions {Aspect Union : Type}
    (consent consummation : Aspect)
    (charity incarnation : Union)
    (signifies : Aspect → Union)
    (spiritual : signifies consent = charity)
    (bodily : signifies consummation = incarnation)
    (distinct : charity ≠ incarnation) :
    signifies consent ≠ signifies consummation := by
  intro equal
  exact distinct (spiritual.symm.trans (equal.trans bodily))

/-- IV.27.8–10, pl-l4d27c8-d1e130–140. Temporal content distinguishes the cases. -/
theorem shared_betrothal_name_does_not_decide_present_marriage {Case : Type}
    (future present : Case)
    (betrothed binding hasPresentConsent : Case → Prop)
    (promise : betrothed future ∧ ¬ hasPresentConsent future)
    (exchange : betrothed present ∧ hasPresentConsent present)
    (necessary : ∀ c, binding c → hasPresentConsent c)
    (sufficient : hasPresentConsent present → binding present) :
    (∃ c, betrothed c ∧ ¬ binding c) ∧ (∃ c, betrothed c ∧ binding c) := by
  exact ⟨⟨future, promise.1, fun h => promise.2 (necessary future h)⟩, ⟨present, exchange.1, sufficient exchange.2⟩⟩

/-- IV.28.3–4, pl-l4d28c4-d1e112–118. Mary and Joseph exemplify the distinction. SCTA pl-l4d28c3-d1e115. -/
theorem continent_marriage_excludes_a_universal_intent_to_intercourse {Union : Type}
    (holyFamily : Union)
    (marriage mutualContinence intendsIntercourse : Union → Prop)
    (bond : marriage holyFamily)
    (vow : mutualContinence holyFamily)
    (continence : ∀ u, mutualContinence u → ¬ intendsIntercourse u) :
    ¬ (∀ u, marriage u → intendsIntercourse u) := by
  intro universal
  exact continence holyFamily vow (universal holyFamily bond)

/-- IV.29.1, pl-l4d29c1-d1e118–137. Distinguishing the acts across time. SCTA pl-l4d29c1-d1e124, pl-l4d29c1-d1e131. -/
theorem subsequent_consent_does_not_ratify_the_initial_force_as_consent {Occasion : Type}
    (first later : Occasion)
    (coerced freeConsent formsBond : Occasion → Prop)
    (force : coerced first)
    (resistance : ∀ t, coerced t → ¬ freeConsent t)
    (necessity : ∀ t, formsBond t → freeConsent t)
    (laterConsent : freeConsent later)
    (laterCapacity : freeConsent later → formsBond later) :
    ¬ formsBond first ∧ formsBond later := by
  exact ⟨fun h => resistance first force (necessity first h), laterCapacity laterConsent⟩

/-- IV.30.1, pl-l4d30c1-d1e118–165. Mistaken identity requires two different individuals. SCTA pl-l4d30c1-d1e137, pl-l4d30c1-d1e140, pl-l4d30c1-d1e144, pl-l4d30c1-d1e162. -/
theorem consent_to_one_person_does_not_reach_a_substitute {Person : Type}
    (intended substituted : Person)
    (withinConsent : Person → Prop)
    (intention : withinConsent intended)
    (exclusive : ∀ p, withinConsent p → p = intended)
    (different : substituted ≠ intended) :
    withinConsent intended ∧ ¬ withinConsent substituted := by
  exact ⟨intention, fun h => different (exclusive substituted h)⟩

end Lombard
