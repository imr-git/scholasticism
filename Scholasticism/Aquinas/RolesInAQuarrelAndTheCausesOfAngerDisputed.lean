import Scholasticism.Aquinas.FidelityAndFestalRestDisputed
import Scholasticism.Aquinas.CharityAndStrife
import Scholasticism.Aquinas.MoralAngerEffects

namespace Aquinas.RolesInAQuarrelAndTheCausesOfAngerDisputed

/-- II-II.41.1, arg. 1. The objection treats Isidore’s description as assimilating rixa to verbal contention. A harmless dispute will furnish a counterexample only if included in the former term. -/
theorem the_objection_from_isidore_moves_from_a_permissible_disputation_to_strife_through_an_assimilation_of_the_terms
    {A : Type}
    (disputation rixa wrongful : A → Prop)
    (exchange : A)
    (speech : disputation exchange)
    (permitted : ¬ wrongful exchange)
    (assimilation : ∀ a, disputation a → rixa a) :
    ∃ a, rixa a ∧ ¬ wrongful a := ⟨exchange, assimilation exchange speech, permitted⟩

/-- II-II.41.1, arg. 2. The objection treats the servants as agents of the quarrel over the well in Genesis 26 and infers permission from the presupposition about Isaac’s household. -/
theorem the_objection_about_isaacs_servants_relies_on_assigning_the_disputed_action_to_his_household
    {A : Type}
    (quarrel imputedToHousehold wrongful : A → Prop)
    (disputeAtWell : A)
    (genesisReading : quarrel disputeAtWell ∧ imputedToHousehold disputeAtWell)
    (householdPremise : ∀ a, imputedToHousehold a → ¬ wrongful a) :
    ∃ a, quarrel a ∧ ¬ wrongful a := ⟨disputeAtWell, genesisReading.1, householdPremise disputeAtWell genesisReading.2⟩

/-- II-II.41.1, arg. 3. The objector’s comparison with public conflict requires an admissible example also classified as the private quarrel under discussion. -/
theorem an_exception_in_a_wider_class_supports_an_exception_in_a_subclass_only_when_an_instance_falls_in_both
    {A : Type}
    (broadConflict privateQuarrel permissible : A → Prop)
    (caseAtIssue : A)
    (exampleInWiderClass : broadConflict caseAtIssue ∧ permissible caseAtIssue)
    (identification : privateQuarrel caseAtIssue) :
    ∃ a, privateQuarrel a ∧ permissible a := ⟨caseAtIssue, identification, exampleInWiderClass.2⟩

/-- II-II.41.1, s. c.. The opposing argument interprets the exclusion from the kingdom in Galatians 5 as a sign of mortal fault in the strife meant there. -/
theorem the_reading_of_galatians_applies_the_exclusion_language_to_strife_counted_among_the_works_of_the_flesh
    {A : Type}
    (strifeAsCondemned excludes mortal : A → Prop)
    (galatians : ∀ a, strifeAsCondemned a → excludes a)
    (interpretation : ∀ a, excludes a → mortal a) :
    ∀ a, strifeAsCondemned a → mortal a := fun a h => interpretation a (galatians a h)

/-- II-II.41.1, ad 1. Aquinas finds three features in Isidore’s wording, readiness to contradict regardless of merit, pleasure in contention, and provoking others. A disagreement may lack those features. -/
theorem isidores_description_adds_dispositions_and_initiative_to_the_shared_feature_of_contradiction
    {A : Type}
    (contradicts delightsInDispute habituallyQuarrels : A → Prop)
    (disagreement : A)
    (difference : contradicts disagreement)
    (reluctant : ¬ delightsInDispute disagreement)
    (isidore : ∀ a, habituallyQuarrels a → delightsInDispute a) :
    contradicts disagreement ∧ ¬ habituallyQuarrels disagreement := ⟨difference, fun h => reluctant (isidore disagreement h)⟩

/-- II-II.41.1, ad 2. Aquinas places the initiative with the inhabitants of the land and the injury suffered with Isaac’s servants. The earlier argument about distinct positions in one event applies. -/
theorem being_the_recipient_of_a_quarrel_over_isaacs_well_does_not_assign_the_initiators_intention_to_the_servants
    {P : Type}
    (involved intendsInjustice : P → Prop)
    (servant : P)
    (genesis : involved servant)
    (interpretation : ¬ intendsInjustice servant) :
    ¬ (∀ p, involved p → intendsInjustice p) := Aquinas.CharityAndStrife.a_common_outward_description_does_not_identify_each_partys_intention involved intendsInjustice servant genesis interpretation

/-- II-II.41.1, ad 3. The reply distinguishes an act proceeding from private anger from the public character presupposed by the comparison with an act of office. -/
theorem a_private_quarrel_lacks_the_public_capacity_presupposed_by_the_objectors_comparison
    {A : Type}
    (privateQuarrel hasPublicCapacity meetsPublicDescription : A → Prop)
    (quarrel : A)
    (privateAction : privateQuarrel quarrel)
    (privateCharacter : ∀ a, privateQuarrel a → ¬ hasPublicCapacity a)
    (necessary : ∀ a, meetsPublicDescription a → hasPublicCapacity a) :
    ¬ meetsPublicDescription quarrel := fun h => privateCharacter quarrel privateAction (necessary quarrel h)

/-- II-II.41.2, arg. 1. James 4 is read as assigning quarrels to desire. Excluding anger requires the further assumption that a source in one appetite precludes a source in the other. -/
theorem the_objection_from_james_assigns_the_source_to_desire_and_treats_the_two_appetitive_faculties_as_exclusive_explanations
    {A : Type}
    (fromDesire fromAnger : A → Prop)
    (quarrel : A)
    (james : fromDesire quarrel)
    (exclusive : ∀ a, fromDesire a → ¬ fromAnger a) :
    ¬ fromAnger quarrel := exclusive quarrel james

/-- II-II.41.2, arg. 2. Proverbs 28 is read as linking boasting to wrangling. The objection connects this disposition to pride and identifies the wrangling with strife. -/
theorem the_objection_from_boasting_relates_vainglory_to_quarrels_through_the_effect_of_self_exaltation
    {A : Type}
    (boast occasionsWrangling occasionsStrife : A → Prop)
    (selfExaltation : A)
    (vainglory : boast selfExaltation)
    (proverbs : ∀ a, boast a → occasionsWrangling a)
    (assimilation : ∀ a, occasionsWrangling a → occasionsStrife a) :
    occasionsStrife selfExaltation := assimilation selfExaltation (proverbs selfExaltation vainglory)

/-- II-II.41.2, arg. 3. The objection invokes Proverbs 18 on the fool and treats the distinction between folly and anger as sufficient to exclude their joint relevance. -/
theorem the_inference_from_the_fools_lips_to_the_absence_of_anger_requires_distinct_dispositions_to_exclude_one_another
    {P : Type}
    (foolish provokesStrife angry : P → Prop)
    (speaker : P)
    (fool : foolish speaker)
    (proverbs : ∀ p, foolish p → provokesStrife p)
    (exclusivity : ∀ p, foolish p → ¬ angry p) :
    provokesStrife speaker ∧ ¬ angry speaker := ⟨proverbs speaker fool, exclusivity speaker fool⟩

/-- II-II.41.2, arg. 4. Proverbs 10 associates hatred and strife, while Gregory traces hatred to envy. The objector composes the two attributions. -/
theorem the_objection_relates_envy_to_strife_through_hatred_as_an_intermediate_source
    {V : Type}
    (causalAncestor : V → V → Prop)
    (envy hatred strife : V)
    (gregory : causalAncestor envy hatred)
    (proverbs : causalAncestor hatred strife)
    (compose : ∀ x y z, causalAncestor x y → causalAncestor y z → causalAncestor x z) :
    causalAncestor envy strife := compose envy hatred strife gregory proverbs

/-- II-II.41.2, arg. 5. Proverbs 17 is read as linking an intention to produce discord to a subsequent quarrel, and the objection adds vainglory as discord’s source. -/
theorem the_objection_connects_vainglory_to_strife_through_a_preexisting_intention_to_divide
    {V : Type}
    (remoteSource : V → V → Prop)
    (vainglory discord strife : V)
    (earlierQuestion : remoteSource vainglory discord)
    (proverbs : remoteSource discord strife)
    (relation : ∀ x y z, remoteSource x y → remoteSource y z → remoteSource x z) :
    remoteSource vainglory strife := relation vainglory discord strife earlierQuestion proverbs

/-- II-II.41.2, s. c.. The opposing evidence juxtaposes Gregory’s relation of daughterhood with the tendency described in Proverbs 15 and 29. -/
theorem gregory_and_proverbs_supply_a_genealogy_and_a_description_of_the_angry_persons_tendency
    {V : Type}
    (rootOfStrife associatedWithQuarrels : V → Prop)
    (anger : V)
    (gregory : rootOfStrife anger)
    (proverbs : associatedWithQuarrels anger) :
    ∃ v, rootOfStrife v ∧ associatedWithQuarrels v := ⟨anger, gregory, proverbs⟩

/-- II-II.41.2, ad 1. The reply reads James as speaking of the underlying concupiscible appetite while identifying anger as a proximate passion in the case of strife. -/
theorem the_remote_root_in_desire_and_the_immediate_source_in_anger_are_compatible
    {V : Type}
    (rootedIn : V → V → Prop)
    (immediate : V → V → Prop)
    (strife anger desire : V)
    (near : immediate strife anger)
    (dependence : rootedIn anger desire)
    (compose : ∀ x y z, immediate x y → rootedIn y z → rootedIn x z) :
    immediate strife anger ∧ rootedIn strife desire := ⟨near, compose strife anger desire near dependence⟩

/-- II-II.41.2, ad 2. Aquinas treats another’s self-exaltation as an occasion for an appraisal of injury which can provoke anger. The boast thus plays a different causal role from the passion. -/
theorem the_effect_of_boasting_can_be_mediated_by_an_appraisal_of_personal_injury
    {E : Type}
    (readAsInjury provokesAnger occasionsQuarrel : E → Prop)
    (boast : E)
    (appraisal : readAsInjury boast)
    (anger : ∀ e, readAsInjury e → provokesAnger e)
    (occasion : ∀ e, provokesAnger e → occasionsQuarrel e) :
    occasionsQuarrel boast := occasion boast (anger boast appraisal)

/-- II-II.41.2, ad 3. The reply explicitly refers back to the passion treatise. The earlier argument establishes impaired judgment through sensory interference and accounts for the resemblance in effect. -/
theorem angers_interference_with_the_exercise_of_judgment_explains_its_resemblance_to_folly
    {P : Type}
    (disturbed sensoryImpediment judgesFreely : P → Prop)
    (person : P)
    (passion : disturbed person)
    (organs : ∀ p, disturbed p → sensoryImpediment p)
    (assistance : ∀ p, judgesFreely p → ¬ sensoryImpediment p) :
    ¬ judgesFreely person := Aquinas.MoralAngerEffects.anger_can_disturb_judgment_indirectly disturbed sensoryImpediment judgesFreely person passion organs assistance

/-- II-II.41.2, ad 4. The reply admits a quarrel may arise from hatred and draws the distinction from what is willed. The passion treatise separates ill will without qualification from a response seen as redress. -/
theorem occasional_quarreling_from_hatred_leaves_its_formal_object_distinct_from_the_object_of_anger
    {A : Type}
    (asEvil asRedress withoutQualification : A → Prop)
    (hatred anger : A)
    (illWill : asEvil hatred)
    (redress : asRedress anger)
    (simple : ∀ a, asEvil a → withoutQualification a)
    (conditioned : ∀ a, asRedress a → ¬ withoutQualification a) :
    hatred ≠ anger := Aquinas.MoralAnger.hatred_and_anger_differ_in_formal_reason asEvil asRedress withoutQualification hatred anger illWill redress simple conditioned

/-- II-II.41.2, ad 5. The reply distinguishes the end for which an act is commanded from the direct source eliciting it. A common ultimate aim does not identify the two sources. -/
theorem a_remote_intention_to_produce_discord_does_not_determine_the_direct_source_of_every_intermediate_act
    {A V : Type}
    (directsToEnd elicits : A → V)
    (act : A)
    (vainglory anger : V)
    (ultimate : directsToEnd act = vainglory)
    (proximate : elicits act = anger)
    (distinction : vainglory ≠ anger) :
    directsToEnd act ≠ elicits act := fun h => distinction (ultimate.symm.trans (h.trans proximate))

end Aquinas.RolesInAQuarrelAndTheCausesOfAngerDisputed
