import Scholasticism.Aquinas.SpiritualMinistry
import Scholasticism.Aquinas.PublicTeachingParablesAndApostolicWriting

namespace Aquinas.MiraclesAsSignsAndTheScopeOfCreatedPower

/-- III.43.1, arg. 1. The first objection in Matthew 16 invokes the exception of Jonah. From that exception alone it takes every other instance of a sign as prohibited. The argument depends on extending the refusal over all requests and audiences. -/
theorem the_refusal_to_grant_a_demanded_sign_would_prohibit_all_other_signs_only_if_it_were_unrestricted
    {S : Type}
    (jonah other : S)
    (granted : S → Prop)
    (different : other ≠ jonah)
    (exclusive : ∀ s, granted s → s = jonah) :
    ¬ granted other := fun h => different (exclusive _ h)

/-- III.43.1, ad 1. Chrysostom limits the demand to a heavenly sign sought on that occasion. Aquinas also distinguishes the people who demanded the sign from those for whose good other signs were given. The first reading yields a counterexample to a general denial. -/
theorem refusing_the_requested_heavenly_sign_is_compatible_with_granting_a_different_sign
    {S : Type}
    (requested other : S)
    (granted : S → Prop)
    (refusal : ¬ granted requested)
    (effect : granted other) :
    (requested ≠ other ∧ (∃ s, granted s)) ∧ ¬ (∀ s, ¬ granted s) := ⟨⟨fun eq => refusal (eq ▸ effect),⟨other,effect⟩⟩,fun none => none other effect⟩

/-- III.43.1, arg. 2. The objection compares Isaiah 53 with Matthew 24. Describing the earlier advent by bodily weakness would exclude signs of power if the two predicates could not be true of the same advent. -/
theorem the_weakness_assigned_to_the_first_advent_excludes_miracles_only_on_an_incompatibility_of_power_and_passibility
    {E : Type}
    (first : E)
    (passible powerfulSign : E → Prop)
    (isaiah : passible first)
    (exclusion : ∀ e, passible e → ¬ powerfulSign e) :
    ¬ powerfulSign first := exclusion _ isaiah

/-- III.43.1, ad 2. Aquinas associates suffering with weakness of the flesh and signs with divine power. The pairing supplies incompatible evidence only when the predicates are forced into a single respect. -/
theorem bodily_suffering_and_a_work_of_power_can_manifest_distinct_respects_of_one_advent
    {E : Type}
    (advent : E)
    (suffers showsWeakness worksSign showsPower : E → Prop)
    (acts : suffers advent ∧ worksSign advent)
    (flesh : ∀ e, suffers e → showsWeakness e)
    (divinity : ∀ e, worksSign e → showsPower e) :
    (showsWeakness advent ∧ showsPower advent) ∧ ¬ (∀ e, showsWeakness e → ¬ showsPower e) := by
  have weak := flesh advent acts.1
  have strong := divinity advent acts.2
  exact ⟨⟨weak,strong⟩,fun all => all advent weak strong⟩

/-- III.43.1, arg. 3. The objection cites John 4:48 against dependence on signs and extends the cost in merit to every miracle. Its consequence relies on that extension together with a duty to avoid every such cost. -/
theorem johns_reproof_would_rule_out_every_miracle_only_if_all_signs_diminished_the_merit_of_every_believer
    {S : Type}
    (signal : S)
    (diminishesMerit fitting : S → Prop)
    (objection : diminishesMerit signal)
    (exclusion : ∀ s, diminishesMerit s → ¬ fitting s) :
    ¬ fitting signal := exclusion _ objection

/-- III.43.1, ad 3. The reply restricts the reproof to those who insist on a sign despite the scriptural warrant. Aquinas orders three states: readiness to believe, eventual conversion by a sign, and remaining without faith. A lower comparison in the first pair does not reverse the preference in the second. -/
theorem a_sign_can_lead_a_reluctant_hearer_to_faith_even_if_prior_readiness_to_believe_would_have_been_better
    {S : Type}
    (willing converted refusing : S)
    (rank : S → Nat)
    (merit : rank converted < rank willing)
    (conversion : rank refusing < rank converted) :
    rank refusing < rank willing ∧ ¬ (rank converted ≤ rank refusing) := ⟨Nat.lt_trans conversion merit,Nat.not_le_of_gt conversion⟩

/-- III.43.1, s. c.. John 11:47 places acknowledgment of many signs on the opponents’ lips. Acknowledgment in that speech furnishes testimony independent of the speakers becoming believers. The proof uses the stated difference in reception. -/
theorem the_adversaries_report_many_signs_without_thereby_assenting_to_the_claim_the_signs_witness
    {P : Type}
    (council : P)
    (acknowledges assents : P → Prop)
    (gospel : acknowledges council)
    (opposition : ¬ assents council) :
    (∃ p, acknowledges p ∧ ¬ assents p) ∧ ¬ (∀ p, acknowledges p → assents p) := ⟨⟨council,gospel,opposition⟩,fun all => opposition (all _ gospel)⟩

/-- III.43.2, co.. The response invokes the Prima Pars on a genuine miracle and then distinguishes the instrument from the principal divine power. Given a strict miracle and the natural scope of a creature’s own power, I.110.4 excludes such power as the principal source. Instrumental activity has a distinct place. -/
theorem a_work_beyond_the_created_order_cannot_be_produced_by_a_creatures_own_power_under_the_definition_of_miracle
    {P E : Type}
    (creatureAgent : P)
    (wonder : E)
    (own : P → E → Prop)
    (created : P → Prop)
    (within strict : E → Prop)
    (creature : created creatureAgent)
    (orderOfNature : ∀ p e, created p → own p e → within e)
    (proper : ∀ e, strict e → ¬ within e)
    (miracle : strict wonder) :
    ¬ own creatureAgent wonder := fun purported => Aquinas.Prima.what_a_creature_does_by_its_own_power_is_within_created_nature P E creatureAgent wonder own created within strict creature purported orderOfNature proper miracle

/-- III.43.2, arg. 1. The objection takes Mark 6:5 of the hometown as a statement about absolute power. A local denial would contradict a universal capacity only if it is a denial in this same sense. -/
theorem reading_marks_could_not_as_an_absolute_incapacity_would_be_incompatible_with_omnipotence
    {L : Type}
    (hometown : L)
    (able : L → Prop)
    (unlimited : Prop)
    (markAsAbsolute : ¬ able hometown)
    (omnipotence : unlimited → ∀ l, able l) :
    ¬ unlimited := fun all => markAsAbsolute (omnipotence all hometown)

/-- III.43.2, ad 1. Aquinas appeals to Genesis 18 and 19 for a qualified sense of cannot. On this reading the lack of a fitting occasion among unbelieving hearers may coexist with the absolute power in question. Mark 6:5 itself also mentions a few healings. -/
theorem the_lack_of_a_fitting_occasion_does_not_show_the_lack_of_absolute_power
    {L : Type}
    (hometown : L)
    (absolute fitting : L → Prop)
    (capacity : absolute hometown)
    (circumstance : ¬ fitting hometown) :
    (absolute hometown ∧ ¬ fitting hometown) ∧ ¬ (∀ l, ¬ fitting l → ¬ absolute l) := ⟨⟨capacity,circumstance⟩,fun reduce => reduce _ circumstance capacity⟩

/-- III.43.2, arg. 2. The objection invokes Lazarus and the loaves. A prayer in those narratives indicates incapacity only under a rule excluding every other reason for praying. -/
theorem prayer_in_a_miracle_excludes_personal_divine_power_only_if_prayer_always_signifies_dependence_on_external_help
    {E : Type}
    (lazarus : E)
    (prays needsAid byOwnPower : E → Prop)
    (john : prays lazarus)
    (inference : ∀ e, prays e → needsAid e)
    (conflict : ∀ e, byOwnPower e → ¬ needsAid e) :
    ¬ byOwnPower lazarus := fun h => conflict _ h (inference _ john)

/-- III.43.2, ad 2. Aquinas interprets prayer at Lazarus by the explanation Jesus gives in John 11:42 about the people standing by. The stated purpose of witness distinguishes the prayer from a request occasioned by an absence of power. -/
theorem jesuss_prayer_for_the_bystanders_can_show_his_mission_without_stating_that_the_father_first_supplied_a_missing_capacity
    {E : Type}
    (lazarus : E)
    (publicPrayer toManifestMission needsAid : E → Prop)
    (john : publicPrayer lazarus ∧ toManifestMission lazarus)
    (interpretation : ¬ needsAid lazarus) :
    ((publicPrayer lazarus ∧ toManifestMission lazarus) ∧ ¬ needsAid lazarus) ∧ ¬ (∀ e, publicPrayer e → needsAid e) := ⟨⟨john,interpretation⟩,fun all => interpretation (all _ john.1)⟩

/-- III.43.2, arg. 3. The objection cites the attribution to Beelzebub and assumes that what can be done through a created power cannot as such be exclusively divine. Applying that principle requires an identity of effect and mode. -/
theorem the_rival_attribution_of_an_effect_would_exclude_a_divine_source_only_if_the_rival_power_explained_this_same_effect
    {E : Type}
    (deliverance : E)
    (explainedByCreature requiresDivine : E → Prop)
    (attribution : explainedByCreature deliverance)
    (exclusive : ∀ e, requiresDivine e → ¬ explainedByCreature e) :
    ¬ requiresDivine deliverance := fun h => exclusive _ h attribution

/-- III.43.2, ad 3. The reply distinguishes bodily appearance and the work’s inner effect, appealing to the saying about a kingdom divided. The narrow argument uses Aquinas’s stated premise that an agency preserving spiritual dominion cannot account for an effect which removes it. -/
theorem the_rival_attribution_fails_if_it_preserves_the_very_dominion_that_the_deliverance_removes
    {E : Type}
    (deliverance : E)
    (rivalAccount retainsDominion removesDominion : E → Prop)
    (effect : removesDominion deliverance)
    (rival : ∀ e, rivalAccount e → retainsDominion e)
    (incompatible : ∀ e, removesDominion e → ¬ retainsDominion e) :
    ¬ rivalAccount deliverance := fun account => incompatible _ effect (rival _ account)

/-- III.43.2, s. c.. John 14:10 assigns the works to the Father dwelling in the Son. The theological identification of the Father as divine yields an agent acting in and through the reported works without excluding the Son’s own agency. -/
theorem johns_saying_about_the_father_at_work_in_the_son_identifies_divine_agency_in_the_works
    {P E : Type}
    (father : P)
    (work : E)
    (divine : P → Prop)
    (acts : P → E → Prop)
    (john : acts father work)
    (godhead : divine father) :
    ∃ p, divine p ∧ acts p work := ⟨father,godhead,john⟩

end Aquinas.MiraclesAsSignsAndTheScopeOfCreatedPower
