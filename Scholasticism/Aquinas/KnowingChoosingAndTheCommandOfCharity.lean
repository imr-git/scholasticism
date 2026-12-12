import Scholasticism.Aquinas.TheFormOfTheCommandsAndTheLimitsOfDispensation

namespace Aquinas.KnowingChoosingAndTheCommandOfCharity

/-- I-II.100.9, arg. 1. Deuteronomy 16:20 prescribes doing what is just justly. The objection construes the manner as the manner of a fully virtuous person. -/
theorem the_adverb_justly_in_deuteronomy_requires_a_rooted_habit_only_if_its_meaning_includes_the_agents_settled_disposition
    {A : Type}
    (deed : A)
    (dueInJustice mustDoJustly mustHaveHabit : A → Prop)
    (precept : dueInJustice deed)
    (deuteronomy : ∀ a, dueInJustice a → mustDoJustly a)
    (reading : ∀ a, mustDoJustly a → mustHaveHabit a) :
    mustHaveHabit deed := reading deed (deuteronomy deed precept)

/-- I-II.100.9, ad 1. The reply reads the adverb in terms of the lawful order in the act. It separates the objective relation of right from possessing a stable acquired virtue. -/
theorem accord_with_the_order_of_right_can_be_required_even_where_a_prior_habit_of_justice_is_absent
    {A : Type}
    (learner : A)
    (accordsWithRight fulfills rootHabit : A → Prop)
    (right : accordsWithRight learner)
    (rule : ∀ a, accordsWithRight a → fulfills a)
    (beginning : ¬ rootHabit learner) :
    (fulfills learner ∧ ¬ rootHabit learner) ∧ ¬ (∀ a, fulfills a → rootHabit a) := ⟨⟨rule learner right,beginning⟩,fun all => beginning (all learner (rule learner right))⟩

/-- I-II.100.9, arg. 2. The objection appeals to the aim of legislation described in the Ethics and treats what is principally intended as immediately enjoined. -/
theorem the_lawgivers_aim_of_forming_virtue_entails_a_command_for_the_settled_manner_only_if_every_intended_end_is_the_immediate_subject_of_a_precept
    {G : Type}
    (virtue manner : G)
    (primarilyIntended prescribes : G → Prop)
    (entails : G → G → Prop)
    (aim : primarilyIntended virtue)
    (mannerOfVirtue : entails virtue manner)
    (transfer : ∀ x y, primarilyIntended x → entails x y → prescribes y) :
    prescribes manner := transfer virtue manner aim mannerOfVirtue

/-- I-II.100.9, ad 2. Repeated acts dispose the learner toward a virtue. Aquinas separates what legislation enjoins now from the habit toward which it intends to lead the learner. -/
theorem commanding_practice_as_a_means_of_acquiring_virtue_distinguishes_the_subject_of_the_command_from_its_end
    {G : Type}
    (practice habit : G)
    (directlyEnjoined intendedEnd : G → Prop)
    (disposesTo : G → G → Prop)
    (means : directlyEnjoined practice ∧ disposesTo practice habit)
    (endDatum : intendedEnd habit ∧ ¬ directlyEnjoined habit) :
    (∃ x, directlyEnjoined x ∧ disposesTo x habit) ∧ practice ≠ habit ∧ ¬ (∀ x, intendedEnd x → directlyEnjoined x) := ⟨⟨practice,means⟩,fun e => endDatum.2 (e ▸ means.1),fun all => endDatum.2 (all habit endDatum.1)⟩

/-- I-II.100.9, arg. 3. The gloss on 2 Corinthians 9 transmits Augustine’s exposition of Psalm 91:5, where the ten strings are the commands. Reluctantly doing an outward good does not meet the gloss’s description of doing it well. The objection connects this with voluntariness and delight. -/
theorem the_gloss_on_the_cheerful_giver_distinguishes_a_good_deed_done_sadly_from_doing_it_well_while_the_objection_generalizes_about_virtue
    {A : Type}
    (reluctant willing : A)
    (outwardGood sadly cheerful wellDone : A → Prop)
    (deeds : outwardGood reluctant ∧ outwardGood willing)
    (attitudes : sadly reluctant ∧ cheerful willing)
    (gloss : ∀ a, outwardGood a → cheerful a → wellDone a)
    (reluctance : ∀ a, sadly a → ¬ wellDone a) :
    (wellDone willing ∧ ¬ wellDone reluctant) ∧ ¬ (∀ a, outwardGood a → wellDone a) := ⟨⟨gloss willing deeds.2 attitudes.2,reluctance reluctant attitudes.1⟩,fun all => reluctance reluctant attitudes.1 (all reluctant deeds.1)⟩

/-- I-II.100.9, ad 3. Aquinas distinguishes delight due to a loved end from delight due to the operation fitting the agent’s formed habit. He also interprets the sadness in this testimony as unwillingness in doing the work. -/
theorem the_two_sources_of_delight_distinguish_what_follows_from_charity_from_the_pleasure_of_an_already_settled_habit
    {A : Type}
    (first later : A)
    (lovesEnd settled delighted : A → Prop)
    (learner : lovesEnd first ∧ ¬ settled first)
    (formed : settled later)
    (byLove : ∀ a, lovesEnd a → delighted a)
    (byHabit : ∀ a, settled a → delighted a) :
    (delighted first ∧ delighted later) ∧ ¬ (∀ a, delighted a → settled a) := ⟨⟨byLove first learner.1,byHabit later formed⟩,fun all => learner.2 (all first (byLove first learner.1))⟩

/-- I-II.100.9, s. c.. The counterargument points out that the law teaches virtue by habituation. Making a mature habit a condition of every blameless act would condemn the preliminary conduct by which learners acquire it. -/
theorem the_beginner_who_renders_the_due_honor_supplies_a_counterexample_to_penalizing_every_act_done_without_a_rooted_virtue
    {A : Type}
    (beginner : A)
    (honors satisfies rooted punishedForThis : A → Prop)
    (act : honors beginner)
    (command : ∀ a, honors a → satisfies a)
    (beginning : ¬ rooted beginner)
    (lawful : ∀ a, satisfies a → ¬ punishedForThis a) :
    ∃ a, ¬ rooted a ∧ ¬ punishedForThis a := by
  obtain ⟨a,h,n⟩ := Aquinas.MoralDecalogue.performance_of_a_duty_can_precede_a_rooted_habit honors satisfies rooted beginner act command beginning
  exact ⟨a,n,lawful a h⟩

/-- I-II.100.9, co.. The first aspect of virtuous agency, knowing what one does, matters in both jurisdictions. The inward choice taken alone is exposed to divine judgment. Neither jurisdiction treats the lack of a rooted habit as by itself a punishable transgression in the learner. -/
theorem knowledge_interior_choice_and_the_stability_of_a_habit_have_different_standings_under_human_and_divine_judgment
    {A : Type}
    (knowledge inward habit : A)
    (human divine : A → Prop)
    (knowledgeCase : human knowledge ∧ divine knowledge)
    (willCase : divine inward ∧ ¬ human inward)
    (habitCase : ¬ human habit ∧ ¬ divine habit) :
    (∃ x, human x ∧ divine x) ∧ (∃ x, divine x ∧ ¬ human x) ∧ (∃ x, ¬ human x ∧ ¬ divine x) ∧ inward ≠ habit := ⟨⟨knowledge,knowledgeCase⟩,⟨inward,willCase⟩,⟨habit,habitCase⟩,fun e => habitCase.2 (e ▸ willCase.1)⟩

/-- I-II.100.10, arg. 1. The objection combines Matthew 19:17 on keeping the commandments with Paul’s example of generously giving all one has without charity in 1 Corinthians 13:3. Necessity for complete observance does not itself attach charity to each individual precept. -/
theorem the_combination_of_matthew_and_paul_yields_charity_as_necessary_for_entry_into_life_under_the_sufficiency_assigned_to_complete_observance
    {P : Type}
    (keepsAll entersLife hasCharity : P → Prop)
    (gospel : ∀ p, keepsAll p → entersLife p)
    (paul : ∀ p, ¬ hasCharity p → ¬ entersLife p) :
    ∀ p, keepsAll p → ¬ ¬ hasCharity p := fun p all lacks => paul p lacks (gospel p all)

/-- I-II.100.10, ad 1. Aquinas reads the plural commandments in Matthew 19 as including the love of God and neighbor. A witness who keeps the particular filial duty while missing that precept distinguishes one from all. -/
theorem keeping_every_command_in_matthew_encompasses_the_precept_of_charity_which_keeping_one_particular_command_need_not_encompass
    {P : Type}
    (child : P)
    (honors meetsHonor hasCharity meetsCharity keepsAll : P → Prop)
    (act : honors child)
    (duty : ∀ p, honors p → meetsHonor p)
    (absence : ¬ hasCharity child)
    (love : ∀ p, meetsCharity p → hasCharity p)
    (inclusion : ∀ p, keepsAll p → meetsCharity p) :
    (meetsHonor child ∧ ¬ keepsAll child) ∧ ¬ (∀ p, meetsHonor p → keepsAll p) := by
  have distinction := Aquinas.MoralDecalogue.the_precept_of_charity_differs_from_a_particular_duty honors meetsHonor hasCharity meetsCharity child act duty absence love
  have only := fun h => distinction.2 (inclusion child h)
  exact ⟨⟨distinction.1,only⟩,fun all => only (all child distinction.1)⟩

/-- I-II.100.10, arg. 2. The objection reads 1 Corinthians 10:31 as a universal command concerning the end of acts. Instantiation reaches an act of filial honor. The question left to the reply is which command supplies its force. -/
theorem the_universal_admonition_to_give_glory_to_god_extends_to_the_filial_act_where_its_orientation_is_a_mode_of_charity
    {A : Type}
    (filial : A)
    (act mustReferToGod commandedCharityMode : A → Prop)
    (deed : act filial)
    (paul : ∀ a, act a → mustReferToGod a)
    (modeRule : ∀ a, mustReferToGod a → commandedCharityMode a) :
    commandedCharityMode filial := modeRule filial (paul filial deed)

/-- I-II.100.10, ad 2. Aquinas assigns the obligation to refer all things to God to the precept of whole-hearted love. Since both precepts are affirmative, they need not impose concurrent acts at every instant. -/
theorem two_affirmative_precepts_can_bind_at_different_times_without_turning_performance_of_the_filial_duty_into_a_new_omission_of_charity
    {T : Type}
    (now later : T)
    (filialDue charityDue honors omitsRequiredLove : T → Prop)
    (firstTime : filialDue now ∧ honors now ∧ ¬ charityDue now)
    (secondTime : charityDue later)
    (omission : ∀ t, omitsRequiredLove t → charityDue t) :
    (filialDue now ∧ honors now ∧ ¬ omitsRequiredLove now) ∧ now ≠ later ∧ ¬ (∀ t, filialDue t → charityDue t) := ⟨⟨firstTime.1,firstTime.2.1,fun h => firstTime.2.2 (omission now h)⟩,fun e => firstTime.2.2 (e.symm ▸ secondTime),fun all => firstTime.2.2 (all now firstTime.1)⟩

/-- I-II.100.10, arg. 3. The objection links charity and grace, then fears an implication that all commands can be kept unaided. The inference from a particular instance to keeping the whole law is isolated. -/
theorem the_pelagian_reductio_moves_from_one_precept_done_without_charity_to_the_disputed_universality_only_by_a_further_assumption
    {P : Type}
    (worker : P)
    (keepsOne keepsAll hasCharity aided : P → Prop)
    (individual : keepsOne worker ∧ ¬ hasCharity worker)
    (graceAndLove : ∀ p, aided p → hasCharity p)
    (extensionPremise : ∀ p, keepsOne p → ¬ hasCharity p → keepsAll p) :
    ∃ p, keepsAll p ∧ ¬ aided p := ⟨worker,extensionPremise worker individual.1 individual.2,fun h => individual.2 (graceAndLove worker h)⟩

/-- I-II.100.10, ad 3. Augustine’s account of the controversy in On Heresies 88.2–3 explicitly concerns doing all the divine commands and the grace that pours love into hearts. The reply uses inclusion of the charity command and its dependence on grace. -/
theorem the_necessity_of_grace_for_the_whole_law_follows_through_the_included_command_of_charity
    {P : Type}
    (keepsAll fulfillsLove hasCharity hasGrace : P → Prop)
    (included : ∀ p, keepsAll p → fulfillsLove p)
    (actuality : ∀ p, fulfillsLove p → hasCharity p)
    (gift : ∀ p, hasCharity p → hasGrace p) :
    (∀ p, keepsAll p → hasGrace p) ∧ ¬ (∃ p, keepsAll p ∧ ¬ hasGrace p) := by
  have required := fun p h => gift p (actuality p (included p h))
  exact ⟨required,fun ⟨p,h,n⟩ => n (required p h)⟩

/-- I-II.100.10, s. c.. The counterargument tests a proposed universal rule against an act good in its kind by someone without charity. The conclusion is about whether every such act incurs a fresh mortal fault. -/
theorem a_good_act_without_charity_that_is_not_a_new_mortal_offense_refutes_the_flat_identification_of_the_mode_with_each_particular_precept
    {A : Type}
    (particular : A)
    (goodInKind fromLove newMortalFault : A → Prop)
    (caseDatum : goodInKind particular ∧ ¬ fromLove particular)
    (acceptable : ¬ newMortalFault particular) :
    ¬ (∀ a, goodInKind a → ¬ fromLove a → newMortalFault a) := fun all => acceptable (all particular caseDatum.1 caseDatum.2)

end Aquinas.KnowingChoosingAndTheCommandOfCharity
