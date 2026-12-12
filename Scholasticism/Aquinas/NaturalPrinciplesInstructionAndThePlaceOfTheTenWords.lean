import Scholasticism.Aquinas.MoralDecalogue
import Scholasticism.Aquinas.JudicialDeterminationTheLanguageOfCommandsAndTemporalPromises

namespace Aquinas.NaturalPrinciplesInstructionAndThePlaceOfTheTenWords

/-- I-II.100.1, arg. 1. The objection opposes an acquired discernment to an innate practical starting point. Its exclusion relies on holding every natural precept to be learned by nobody. -/
theorem the_discipline_mentioned_in_sirach_excludes_natural_law_only_if_what_has_a_natural_ground_can_never_be_learned
    {P : Type}
    (learnedCase : P)
    (learned natural : P → Prop)
    (discipline : learned learnedCase)
    (incompatibility : ∀ p, natural p → ¬ learned p) :
    ¬ natural learnedCase := fun h => incompatibility learnedCase h discipline

/-- I-II.100.1, arg. 2. The objection observes varying practices under human laws and argues from the higher dignity of divine law. The particular discrepancy defeats universality of the local institution. A transfer to all moral precepts depends on what moral here denotes. -/
theorem divergent_local_practices_show_that_some_morally_relevant_institutions_are_not_universal_without_settling_the_status_of_moral_precepts_strictly_so_called
    {C A : Type}
    (first second : C)
    (practice : A)
    (enjoins : C → A → Prop)
    (morallyRelevant : A → Prop)
    (differentRules : enjoins first practice ∧ ¬ enjoins second practice)
    (subjectMatter : morallyRelevant practice) :
    (∃ a, morallyRelevant a ∧ ¬ (∀ c, enjoins c a)) ∧ first ≠ second := ⟨⟨practice,subjectMatter,fun all => differentRules.2 (all second)⟩,fun e => differentRules.2 (e ▸ differentRules.1)⟩

/-- I-II.100.1, arg. 3. The objection moves from the supernatural character of faith and Galatians 5:6 to denial of a natural foundation for some duties. It needs the exclusiveness of the grounds. -/
theorem faith_working_through_love_excludes_every_natural_ground_of_the_resulting_moral_duty_only_if_grounds_cannot_be_shared
    {P : Type}
    (act : P)
    (promptedByFaith moral naturallyGrounded : P → Prop)
    (paul : promptedByFaith act ∧ moral act)
    (exclusivity : ∀ p, promptedByFaith p → ¬ naturallyGrounded p) :
    ∃ p, moral p ∧ ¬ naturallyGrounded p := ⟨act,paul.2,exclusivity act paul.1⟩

/-- I-II.100.1, s. c.. Paul’s language in Romans 2:14 supplies an instance of acting by nature without the written Law. The claim about all precepts also depends on Aquinas’s general theory of practical judgment in the main answer. -/
theorem the_gentiles_of_romans_can_perform_a_moral_duty_by_nature_without_having_received_the_written_code
    {P A : Type}
    (gentile : P)
    (duty : A)
    (hasCode : P → Prop)
    (byNature does : P → A → Prop)
    (moral : A → Prop)
    (romans : ¬ hasCode gentile ∧ byNature gentile duty)
    (interpretation : moral duty)
    (work : ∀ p a, byNature p a → does p a) :
    (moral duty ∧ does gentile duty ∧ ¬ hasCode gentile) ∧ ¬ (∀ p a, does p a → moral a → hasCode p) := by
  have performed := work gentile duty romans.2
  exact ⟨⟨interpretation,performed,romans.1⟩,fun all => romans.1 (all gentile duty performed interpretation)⟩

/-- I-II.100.1, co.. Aquinas contrasts near conclusions open to ordinary persons, subtler duties taught by the wise and judgment about divine things assisted by revelation. The natural foundation of a moral precept does not collapse those different routes into instant recognition. -/
theorem honor_to_parents_respect_for_old_age_and_the_instruction_of_faith_show_three_modes_of_reaching_moral_judgment
    {P : Type}
    (honorParents respectAge divineName : P)
    (reasonable natural needsTeaching evident needsRevelation : P → Prop)
    (examplesOfReason : reasonable honorParents ∧ reasonable respectAge ∧ reasonable divineName)
    (nature : ∀ p, reasonable p → natural p)
    (immediate : evident honorParents)
    (subtle : needsTeaching respectAge)
    (mediated : ∀ p, needsTeaching p → ¬ evident p)
    (divineAid : needsRevelation divineName) :
    (natural honorParents ∧ evident honorParents) ∧ (natural respectAge ∧ ¬ evident respectAge) ∧ (natural divineName ∧ needsRevelation divineName) := by
  have middle := Aquinas.MoralDecalogue.naturally_grounded_moral_judgment_can_require_teaching reasonable natural needsTeaching evident respectAge examplesOfReason.2.1 nature subtle mediated
  exact ⟨⟨nature honorParents examplesOfReason.1,immediate⟩,middle,nature divineName examplesOfReason.2.2,divineAid⟩

/-- I-II.100.2, arg. 1. The objection starts with Psalm 118. The additional assumption excludes a duty of justice toward God exercised in an act proper to another virtue. -/
theorem the_psalters_name_justifications_confines_commands_to_one_virtue_only_if_fulfilment_of_justice_always_names_the_acts_proper_virtue
    {A : Type}
    (commanded calledJustification properToJustice : A → Prop)
    (psalter : ∀ a, commanded a → calledJustification a)
    (identityRule : ∀ a, calledJustification a → properToJustice a) :
    ∀ a, commanded a → properToJustice a := fun a h => identityRule a (psalter a h)

/-- I-II.100.2, ad 1. The reply offers two readings of justice, obedience due to God and the ordering of human powers to reason. The first shows why fulfilling a command can be just whatever virtue supplies the specific act. -/
theorem obedience_to_god_can_make_the_fulfilment_of_an_act_of_another_virtue_just_in_a_further_respect
    {A : Type}
    (act : A)
    (commanded fulfills otherVirtue obeysGod justInObedience : A → Prop)
    (deed : commanded act ∧ fulfills act ∧ otherVirtue act)
    (commandOfGod : ∀ a, commanded a → fulfills a → obeysGod a)
    (obligation : ∀ a, obeysGod a → justInObedience a) :
    otherVirtue act ∧ justInObedience act := ⟨deed.2.2,obligation act (commandOfGod act deed.1 deed.2.1)⟩

/-- I-II.100.2, arg. 2. The objector moves from obligation to debt and treats every debt as the proper matter of justice toward another. -/
theorem reserving_all_debt_to_interpersonal_justice_would_exclude_other_virtues_from_the_preceptive_order
    {A : Type}
    (precept due interpersonal : A → Prop)
    (obligation : ∀ a, precept a → due a)
    (scope : ∀ a, due a → interpersonal a) :
    ∀ a, precept a → interpersonal a := fun a h => scope a (obligation a h)

/-- I-II.100.2, ad 2. Aristotle’s metaphorical justice concerns order within one agent. Giving an inferior faculty its due rule differs from rendering something owed to another human being. -/
theorem the_subordination_of_an_inferior_power_to_reason_gives_a_sense_of_debt_without_an_interpersonal_creditor
    {A : Type}
    (act : A)
    (lowerObeysReason owesToReason interpersonal : A → Prop)
    (ordered : lowerObeysReason act)
    (metaphor : ∀ a, lowerObeysReason a → owesToReason a)
    (internalAct : ¬ interpersonal act) :
    (owesToReason act ∧ ¬ interpersonal act) ∧ ¬ (∀ a, owesToReason a → interpersonal a) := by
  have h := metaphor act ordered
  exact ⟨⟨h,internalAct⟩,fun all => internalAct (all act h)⟩

/-- I-II.100.2, arg. 3. The question takes common good from Isidore and general justice from Aristotle. The inference to one virtue assumes that the common good of every community is exhausted by external interpersonal relations. -/
theorem the_common_end_of_every_law_restricts_it_to_justice_only_if_every_community_has_the_same_interpersonal_form
    {A : Type}
    (required concernsCommon externallyJust : A → Prop)
    (purpose : ∀ a, required a → concernsCommon a)
    (assumption : ∀ a, concernsCommon a → externallyJust a) :
    ∀ a, required a → externallyJust a := fun a h => assumption a (purpose a h)

/-- I-II.100.2, s. c.. The counterauthority treats sin as a transgression of divine law and uses the opposition of sins to different virtues. The proof makes explicit the negative direction of this argument for the range of divine regulation. -/
theorem ambroses_account_of_transgression_reaches_an_additional_virtue_through_the_wrong_that_opposes_its_act
    {V A : Type}
    (virtue : V)
    (wrong : A)
    (opposed : A → V → Prop)
    (sin forbidden : A → Prop)
    (contrary : opposed wrong virtue ∧ sin wrong)
    (ambrose : ∀ a, sin a → forbidden a) :
    ∃ a, opposed a virtue ∧ forbidden a := ⟨wrong,contrary.1,ambrose wrong contrary.2⟩

/-- I-II.100.3, arg. 1. The objection places the great love commandments of Matthew 22 outside the counted ten. Its inference identifies inclusion in a deductive order with explicit membership. -/
theorem the_two_great_commands_are_counterexamples_to_reduction_to_the_ten_only_if_reduction_requires_explicit_membership
    {P : Type}
    (love : P)
    (moral explicitInTen relatedToTen : P → Prop)
    (gospel : moral love ∧ ¬ explicitInTen love)
    (reduction : ∀ p, relatedToTen p → explicitInTen p) :
    ¬ (∀ p, moral p → relatedToTen p) := fun all => gospel.2 (reduction love (all love gospel.1))

/-- I-II.100.3, ad 1. Aquinas identifies two different directions of derivation. The foundational commandments of love stand to the Decalogue as principles do to near conclusions, while subtler duties proceed from it. -/
theorem the_great_love_commands_can_ground_the_ten_and_a_further_moral_duty_can_follow_from_a_command_of_the_ten
    {P : Type}
    (love word further : P)
    (derives : P → P → Prop)
    (member : P → Prop)
    (foundation : derives love word)
    (reflection : derives word further)
    (chain : ∀ p q r, derives p q → derives q r → derives p r)
    (counted : member word ∧ ¬ member love) :
    (derives love further ∧ member word ∧ ¬ member love) ∧ ¬ (∀ p q, derives p q → member p) := by
  have h := Aquinas.MoralDecalogue.the_decalogue_mediates_two_orders_of_inference derives love word further foundation reflection chain
  exact ⟨⟨h,counted⟩,fun all => counted.2 (all love word foundation)⟩

/-- I-II.100.3, arg. 2. The objection treats an appointed time as a wholly ceremonial command. The inability of a purely ceremonial ground to support moral duty is then applied to the whole Sabbath command. -/
theorem the_sabbath_objection_against_moral_reduction_needs_every_aspect_of_that_command_to_be_purely_ceremonial
    {P : Type}
    (sabbath : P)
    (exclusivelyCeremonial groundsMoral : P → Prop)
    (classification : exclusivelyCeremonial sabbath)
    (scopeRule : ∀ p, exclusivelyCeremonial p → ¬ groundsMoral p) :
    ¬ groundsMoral sabbath := scopeRule sabbath classification

/-- I-II.100.3, ad 2. Aquinas reads Psalm 45:11 as supporting the moral demand to make time for divine things. A specific time is a ceremonial determination of that duty. -/
theorem reserving_time_for_divine_things_and_prescribing_a_specific_day_supply_different_respects_of_one_sabbath_command
    {R : Type}
    (worship specifiedDay : R)
    (moral ceremonialDetermination : R → Prop)
    (generalDuty : moral worship)
    (temporal : ceremonialDetermination specifiedDay)
    (underdetermined : ¬ ceremonialDetermination worship) :
    (moral worship ∧ ceremonialDetermination specifiedDay) ∧ worship ≠ specifiedDay := ⟨⟨generalDuty,temporal⟩,fun e => underdetermined (e.symm ▸ temporal)⟩

/-- I-II.100.3, arg. 3. The objection compares the range of moral precepts and the accessible acts of justice that appear among the first elements of the Law. It treats a mediated conclusion as confined to the virtue directly expressed in the starting rule. -/
theorem the_presence_of_acts_of_justice_among_the_ten_excludes_other_virtues_only_if_every_deduction_preserves_the_immediate_virtue_of_its_premise
    {P : Type}
    (other : P)
    (inTen concerningJustice derivedFromTen moral : P → Prop)
    (distinct : moral other ∧ ¬ concerningJustice other)
    (count : ∀ p, inTen p → concerningJustice p)
    (sameness : (∀ p, inTen p → concerningJustice p) → ∀ p, derivedFromTen p → concerningJustice p) :
    ¬ (∀ p, moral p → derivedFromTen p) := fun all => distinct.2 (sameness count other (all other distinct.1))

/-- I-II.100.3, ad 3. For Aquinas the debt is more readily seen in an act of justice than in requirements touching the other virtues. Eligibility for initial public instruction and the range of moral obligation therefore differ. -/
theorem the_obviousness_of_interpersonal_debt_can_explain_its_place_in_the_elementary_commands_without_excluding_less_obvious_debts_from_morality
    {P : Type}
    (civil inward : P)
    (owed readilySeen firstElements : P → Prop)
    (duties : owed civil ∧ owed inward)
    (visibility : readilySeen civil ∧ ¬ readilySeen inward)
    (elementary : ∀ p, firstElements p → readilySeen p) :
    (owed civil ∧ readilySeen civil) ∧ (owed inward ∧ ¬ firstElements inward) ∧ ¬ (∀ p, owed p → firstElements p) := by
  have n := fun h => visibility.2 (elementary inward h)
  exact ⟨⟨duties.1,visibility.1⟩,⟨duties.2,n⟩,fun all => n (all inward duties.2)⟩

/-- I-II.100.3, s. c.. The counterauthority quotes a gloss on Matthew 5, which says Moses expounds particulars after the Ten Words. That is a direction from summary to specifications, without identifying the later statements with the heading. -/
theorem the_gloss_on_the_beatitudes_uses_mosess_later_specification_as_an_analogy_of_a_general_heading_and_its_exposition
    {P : Type}
    (word particularCase : P)
    (inTen statedLater : P → Prop)
    (explains : P → P → Prop)
    (moses : inTen word ∧ statedLater particularCase)
    (gloss : explains particularCase word)
    (distinction : ¬ statedLater word) :
    (inTen word ∧ explains particularCase word) ∧ word ≠ particularCase := ⟨⟨moses.1,gloss⟩,fun e => distinction (e.symm ▸ moses.2)⟩

end Aquinas.NaturalPrinciplesInstructionAndThePlaceOfTheTenWords
