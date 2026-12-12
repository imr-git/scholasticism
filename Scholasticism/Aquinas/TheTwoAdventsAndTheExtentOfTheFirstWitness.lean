import Scholasticism.Aquinas.TheAssentOfFaithAndRevealedSigns
import Scholasticism.Aquinas.BethlehemNazarethAndTheMeasureOfDaylight

namespace Aquinas.TheTwoAdventsAndTheExtentOfTheFirstWitness

/-- III.36.1, arg. 1. Psalm 49 promises an open coming. The objection selects the Nativity as its fulfillment. The conclusion concerning the Nativity requires the identification of these two referents. -/
theorem the_promise_of_an_open_coming_requires_identification_of_the_coming_with_the_nativity_to_entail_its_universal_manifestation
    {E : Type}
    (promised nativity : E)
    (openToAll : E → Prop)
    (psalm : openToAll promised)
    (interpretation : promised = nativity) :
    openToAll nativity := interpretation ▸ psalm

/-- III.36.1, ad 1. The gloss assigns the promised open coming to the judgment. A norm that public acknowledgment be present at the judgment does not apply at birth merely through the two events sharing the name coming. The hidden birth is consistent with the reading. -/
theorem reading_the_open_coming_as_judgment_leaves_the_degree_of_publicity_at_birth_undetermined_by_that_verse
    {E : Type}
    (promised judgment nativity : E)
    (openToAll : E → Prop)
    (gloss : promised = judgment)
    (psalm : openToAll promised)
    (birth : ¬ openToAll nativity) :
    openToAll judgment ∧ nativity ≠ judgment := ⟨gloss ▸ psalm,fun same => birth (same ▸ (gloss ▸ psalm))⟩

/-- III.36.1, arg. 2. The objection combines 1 Timothy 1 on the salvation of sinners with Titus 2 on grace and its teaching. Inferring notice at the Nativity requires the further assumption that someone intended for salvation must be instructed on the spot. -/
theorem a_universal_salvific_purpose_would_require_universal_immediate_notice_if_no_other_mode_of_instruction_were_possible
    {P : Type}
    (intended immediatelyTaught : P → Prop)
    (all : ∀ p, intended p)
    (onlyMode : ∀ p, intended p → immediatelyTaught p) :
    ∀ p, immediatelyTaught p := fun p => onlyMode _ (all p)

/-- III.36.1, ad 2. Aquinas places Matthew 28’s mission after the Passion and Resurrection. A hearer instructed later but still uninstructed at the Nativity witnesses the difference between universal later instruction and its alleged immediate accomplishment. -/
theorem a_mission_to_teach_every_nation_after_the_resurrection_does_not_require_everyone_to_have_been_instructed_at_birth
    {P : Type}
    (aHearer : P)
    (atBirth laterTaught : P → Prop)
    (mission : ∀ p, laterTaught p)
    (initiallyAbsent : ¬ atBirth aHearer) :
    (∀ p, laterTaught p) ∧ ¬ (∀ p, laterTaught p → atBirth p) := ⟨mission,fun instant => initiallyAbsent (instant _ (mission _))⟩

/-- III.36.1, arg. 3. The objection appeals to the greater prominence of divine mercy and Matthew 24’s open final coming. It needs a principle transferring the publicity of an act of judgment to an act of mercy. -/
theorem mercy_being_preferred_to_judgment_yields_a_more_public_birth_only_if_publicity_is_monotone_in_that_preference
    {E : Type}
    (birth judgment : E)
    (mercifulPriority : E → E → Prop)
    (manifest : E → Prop)
    (psalm : mercifulPriority birth judgment)
    (matthew : manifest judgment)
    (transfer : ∀ a b, mercifulPriority a b → manifest b → manifest a) :
    manifest birth := transfer _ _ psalm matthew

/-- III.36.1, ad 3. Aquinas gives different reasons for the modes of manifestation. Judgment requires recognition of the judge’s authority. In the first advent the faith in view has an unseen object. No universal inference from the mode of one coming to that of the other is needed. -/
theorem public_recognition_of_a_judge_and_faith_in_what_is_unseen_supply_different_conditions_for_the_two_advents
    {E : Type}
    (judgment birth : E)
    (adjudicates callsForFaith fullyPublic : E → Prop)
    (last : adjudicates judgment)
    (authority : ∀ e, adjudicates e → fullyPublic e)
    (first : callsForFaith birth)
    (unseen : ∀ e, callsForFaith e → ¬ fullyPublic e) :
    (fullyPublic judgment ∧ ¬ fullyPublic birth) ∧ judgment ≠ birth := by
  have openLast := authority _ last
  have hiddenFirst := unseen _ first
  exact ⟨⟨openLast,hiddenFirst⟩,fun eq => hiddenFirst (eq ▸ openLast)⟩

/-- III.36.1, s. c.. The two passages invoked from Isaiah associate the saving God with concealment and an unregarded face. Applied to the coming in humility they counter an unrestricted rule demanding universal visibility for any salvific appearance. -/
theorem isaiahs_hidden_savior_is_a_counterexample_to_requiring_complete_visibility_of_every_salvific_appearance
    {E : Type}
    (coming : E)
    (saving publicToAll : E → Prop)
    (isaiah : saving coming ∧ ¬ publicToAll coming) :
    (∃ e, saving e ∧ ¬ publicToAll e) ∧ ¬ (∀ e, saving e → publicToAll e) := ⟨⟨coming,isaiah⟩,fun all => isaiah.2 (all _ isaiah.1)⟩

/-- III.36.1, co.. The respondeo adds an Augustinian argument to those from redemption and faith. Visible ordinary acts of embodied life give observers grounds for affirming genuine humanity. An account on which there are none removes that ground and risks the contrary appearance. This is an argument about evidence, not a demonstration that the absent signs would render genuine humanity impossible. -/
theorem augustines_food_sleep_and_growth_sustain_a_distinct_evidential_ground_for_christs_true_humanity
    {E : Type}
    (food sleep growth : E)
    (observed ordinary humanEvidence : E → Prop)
    (nourishment : observed food ∧ ordinary food)
    (rest : observed sleep ∧ ordinary sleep)
    (ages : observed growth ∧ ordinary growth)
    (warrant : ∀ e, observed e → ordinary e → humanEvidence e) :
    (humanEvidence food ∧ humanEvidence sleep ∧ humanEvidence growth) ∧ ¬ (∀ e, observed e → ¬ ordinary e) := ⟨⟨warrant _ nourishment.1 nourishment.2,warrant _ rest.1 rest.2,warrant _ ages.1 ages.2⟩,fun exceptional => exceptional _ nourishment.1 nourishment.2⟩

/-- III.36.2, arg. 1. The objection takes concealment conducive to salvation as a condition that must be met in the case of each intended recipient. Together with a universal salvific intention that pointwise requirement eliminates every witness. -/
theorem the_absence_of_universal_notice_does_not_yield_no_notice_without_reading_the_hiddenness_as_a_condition_for_each_person
    {P : Type}
    (intended receivesNotice : P → Prop)
    (scope : ∀ p, intended p)
    (secrecy : ∀ p, intended p → ¬ receivesNotice p) :
    ¬ (∃ p, receivesNotice p) := fun ⟨p,h⟩ => secrecy _ (scope p) h

/-- III.36.2, ad 1. Aquinas appeals to Romans 10: faith comes through hearing. One witness sees and can testify; another person may assent without personally seeing. I.12.13 ad 3 already distinguishes determinate assent on a trusted witness from the hearer’s own demonstrative science. Together they exclude both limiting distributions. -/
theorem the_witnesses_knowledge_and_the_hearers_faith_exclude_both_total_secrecy_and_universal_direct_sight
    {P K : Type}
    (witness hearer : P)
    (nativity : K)
    (sees assents knows : P → K → Prop)
    (trusts : P → P → Prop)
    (testifier : sees witness nativity ∧ trusts hearer witness)
    (hearing : ∀ p q k, trusts p q → sees q k → assents p k)
    (unseen : ¬ sees hearer nativity)
    (science : ∀ p k, knows p k → sees p k) :
    (assents hearer nativity ∧ ¬ knows hearer nativity) ∧ (¬ (∀ p, sees p nativity) ∧ ¬ (∀ p, ¬ sees p nativity)) := by
  have faith := Aquinas.Prima.the_witnesses_vision_can_explain_determinate_faith_without_conferring_the_believers_own_science P K witness hearer nativity sees assents knows trusts testifier hearing unseen science
  exact ⟨faith,fun all => unseen (all hearer),fun none => none witness testifier.1⟩

/-- III.36.2, arg. 2. The objection points out that Mary and Joseph already knew before the birth. To exclude further witnesses that fact must make their prior testimony sufficient for all subsequent purposes. -/
theorem advance_notice_to_the_household_would_exclude_the_need_for_further_witnesses_only_if_the_household_witnesses_met_every_relevant_evidential_need
    {P : Type}
    (mary joseph : P)
    (informed : P → Prop)
    (outsideNeeded : Prop)
    (prior : informed mary ∧ informed joseph)
    (adequacy : informed mary → informed joseph → ¬ outsideNeeded) :
    ¬ outsideNeeded := adequacy prior.1 prior.2

/-- III.36.2, ad 2. Aquinas gives a reason for letting Mary and Joseph know before the birth and another reason for a witness outside the household. If every household witness would face suspicion in this context, one accepted witness without that objection must be outside it. -/
theorem the_households_need_to_care_for_the_child_and_the_hearers_need_for_an_outside_witness_are_different
    {P : Type}
    (mary joseph witness : P)
    (caresForChild informed household suspect : P → Prop)
    (parents : caresForChild mary ∧ caresForChild joseph)
    (service : ∀ p, caresForChild p → informed p)
    (domestic : ∀ p, household p → suspect p)
    (publicTrust : ¬ suspect witness) :
    (informed mary ∧ informed joseph) ∧ ¬ household witness := ⟨⟨service _ parents.1,service _ parents.2⟩,fun inside => publicTrust (domestic _ inside)⟩

/-- III.36.2, arg. 3. Matthew records Herod’s disturbance and the suffering of the children. The objection joins these historical premises to its proposed rule against any disclosure followed by such distress. The disputed conclusion assesses the disclosure and cannot be inferred from the bare sequence alone. -/
theorem attributing_disturbance_and_harm_to_disclosure_yields_irresponsibility_only_under_the_objectors_unqualified_practical_rule
    {E : Type}
    (announcement : E)
    (disturbance harm wise : E → Prop)
    (matthew : disturbance announcement ∧ harm announcement)
    (rule : ∀ e, disturbance e → harm e → ¬ wise e) :
    ¬ wise announcement := rule _ matthew.1 matthew.2

/-- III.36.2, ad 3. Leo distinguishes Herod’s apprehension of a rival from Christ’s actual kingship. A fear about loss of a particular earthly throne can be present while the child’s kingdom exceeds it. This is one argument in the reply, which also considers the children and their reward. -/
theorem the_fear_of_losing_earthly_kingship_does_not_establish_that_the_child_comes_to_claim_the_earthly_scepter
    {P : Type}
    (child : P)
    (fearedAsEarthlyRival claimsHerodsThrone heavenlyKing : P → Prop)
    (alarm : fearedAsEarthlyRival child)
    (dignity : heavenlyKing child)
    (scope : ∀ p, heavenlyKing p → ¬ claimsHerodsThrone p) :
    (fearedAsEarthlyRival child ∧ ¬ claimsHerodsThrone child) ∧ ¬ (∀ p, fearedAsEarthlyRival p → claimsHerodsThrone p) := ⟨⟨alarm,scope _ dignity⟩,fun rule => scope _ dignity (rule _ alarm)⟩

/-- III.36.2, s. c.. The counterauthority denies that the Nativity was fruitless and argues that total concealment would make it so. Classical logic yields a witness from the exclusion of universal concealment. -/
theorem a_providentially_fruitful_nativity_and_a_necessary_role_for_testimony_require_at_least_one_informed_person
    {P : Type}
    (informed : P → Prop)
    (fruitful : Prop)
    (purpose : fruitful)
    (concealed : (∀ p, ¬ informed p) → ¬ fruitful) :
    ∃ p, informed p := by
  exact Classical.byContradiction (fun none => concealed (fun p h => none ⟨p,h⟩) purpose)

end Aquinas.TheTwoAdventsAndTheExtentOfTheFirstWitness
