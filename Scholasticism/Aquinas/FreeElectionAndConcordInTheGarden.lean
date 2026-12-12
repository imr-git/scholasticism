import Scholasticism.Lombard.TwoWillsAndMeritArguments
import Scholasticism.Aquinas.NaturePersonAndTheDifferentActsOfWilling

namespace Aquinas.FreeElectionAndConcordInTheGarden

/-- III.18.4, arg. 1. Damascene denies gnome and proairesis properly understood. The objection moves from the lexical restriction to free choice by the dependence of the power upon its distinctive act. -/
theorem excluding_choice_in_the_strict_sense_would_exclude_free_choice_if_that_is_its_only_possible_act
    {P : Type}
    (christ : P)
    (free actsInStrictSense : P → Prop)
    (damascene : ¬ actsInStrictSense christ)
    (dependence : ∀ p, free p → actsInStrictSense p) :
    ¬ free christ := fun h => damascene (dependence christ h)

/-- III.18.4, ad 1. The choice before the foundation of the world supplies a counterexample to doubt as essential to every choice. This distinguishes the act from the condition limiting Damascene’s usage. -/
theorem ephesians_attributes_election_to_god_without_the_doubt_that_attends_choice_in_an_ignorant_nature
    {P : Type}
    (god : P)
    (chooses doubts lacksKnowledge : P → Prop)
    (ephesians : chooses god)
    (omniscience : ¬ lacksKnowledge god)
    (ignorance : ∀ p, doubts p → lacksKnowledge p) :
    (chooses god ∧ ¬ doubts god) ∧ ¬ (∀ p, chooses p → doubts p) := by
  have h := fun d => omniscience (ignorance god d)
  exact ⟨⟨ephesians,h⟩,fun all => h (all god ephesians)⟩

/-- III.18.4, arg. 2. Aristotle’s description of election as appetite of the deliberated is joined to the claim that one does not inquire concerning matters already certain. -/
theorem certainty_excludes_election_if_deliberative_inquiry_is_necessary_for_every_choice
    {A : Type}
    (elected inquired certain : A → Prop)
    (knowledge : ∀ a, certain a)
    (inquiry : ∀ a, certain a → ¬ inquired a)
    (election : ∀ a, elected a → inquired a) :
    ¬ (∃ a, elected a) := fun ⟨a,h⟩ => inquiry a (knowledge a) (election a h)

/-- III.18.4, ad 2. Aquinas locates the efficacy of deliberation in its concluding practical judgment. Given that judgment without inquiry, a choice can still issue from it. -/
theorem a_settled_judgment_can_determine_election_without_the_inquiry_needed_to_reach_it_in_ignorance
    {A : Type}
    (deed : A)
    (judgedToBeDone chosen inquired : A → Prop)
    (certainty : judgedToBeDone deed ∧ ¬ inquired deed)
    (assent : ∀ a, judgedToBeDone a → chosen a) :
    (chosen deed ∧ ¬ inquired deed) ∧ ¬ (∀ a, chosen a → inquired a) := by
  have h := assent deed certainty.1
  exact ⟨⟨h,certainty.2⟩,fun all => certainty.2 (all deed h)⟩

/-- III.18.4, arg. 3. The objection construes openness to either alternative as power to choose between good and evil. This reading drives the inference from impeccability. -/
theorem impeccability_would_exclude_freedom_if_freedom_must_be_open_to_an_evil_as_well_as_a_good
    {P : Type}
    (christ : P)
    (free canSin : P → Prop)
    (firm : ¬ canSin christ)
    (alternatives : ∀ p, free p → canSin p) :
    ¬ free christ := fun h => firm (alternatives christ h)

/-- III.18.4, ad 3. Confirmation in good fixes the kind of end. Two distinct goods can remain open to choice, as in the blessed. -/
theorem having_a_choice_between_two_goods_can_leave_every_eligible_object_good
    {A : Type}
    (one another : A)
    (eligible good : A → Prop)
    (both : eligible one ∧ eligible another)
    (alternatives : one ≠ another)
    (confirmed : ∀ a, eligible a → good a) :
    (good one ∧ good another ∧ one ≠ another) ∧ ¬ (∀ a b, eligible a → eligible b → a = b) := ⟨⟨confirmed one both.1,confirmed another both.2,alternatives⟩,fun all => alternatives (all one another both.1 both.2)⟩

/-- III.18.4, s. c.. Isaiah 7 attributes the rejection of evil and election of good to the child on Aquinas’s reading. The account of the power from its proper act is the further premise. -/
theorem isaiahs_election_of_the_good_exhibits_the_power_whose_act_election_is
    {P A : Type}
    (child : P)
    (good evil : A)
    (elects rejects : P → A → Prop)
    (free : P → Prop)
    (isaiah : elects child good ∧ rejects child evil)
    (properAct : ∀ p a, elects p a → free p) :
    free child ∧ (∃ a, elects child a) ∧ rejects child evil := ⟨properAct child good isaiah.1,⟨good,isaiah.1⟩,isaiah.2⟩

/-- III.18.5, arg. 1. The psalm is read in Christ’s person. The objector extends the intention to fulfill another’s will to complete agreement on every object. -/
theorem the_psalms_profession_to_do_the_fathers_will_implies_unqualified_agreement_only_under_an_extension_to_every_desire
    {P A : Type}
    (child father : P)
    (intendsToFulfil : P → P → Prop)
    (wants : P → A → Prop)
    (psalm : intendsToFulfil child father)
    (extension : ∀ p q, intendsToFulfil p q → ∀ a, wants p a ↔ wants q a) :
    ∀ a, wants child a ↔ wants father a := extension child father psalm

/-- III.18.5, ad 1. Sensory appetite does not attain the divine will as an object. Natural willing regards its object absolutely. Neither has the relational consideration proper to rational obedience. -/
theorem obedience_to_the_father_is_an_object_of_reason_beyond_both_sensory_appetite_and_absolute_natural_willing
    {F : Type}
    (sense nature reason : F)
    (relatesToFather intendsObedience : F → Prop)
    (limits : ¬ relatesToFather sense ∧ ¬ relatesToFather nature)
    (rational : intendsObedience reason)
    (object : ∀ f, intendsObedience f → relatesToFather f) :
    (intendsObedience reason ∧ relatesToFather reason) ∧ ¬ intendsObedience sense ∧ ¬ intendsObedience nature := ⟨⟨rational,object reason rational⟩,fun h => limits.1 (object sense h),fun h => limits.2 (object nature h)⟩

/-- III.18.5, arg. 2. Ephesians is cited for Christ’s surpassing charity. Aristotle describes friends by common choosing. The objection applies this without distinguishing natural inclination from deliberate choice. -/
theorem the_friendship_argument_yields_agreement_on_every_object_if_perfect_charity_extends_the_comparison_that_far
    {P A : Type}
    (child father : P)
    (perfectCharity friendship : P → P → Prop)
    (wants : P → A → Prop)
    (ephesians : perfectCharity child father)
    (love : ∀ p q, perfectCharity p q → friendship p q)
    (reading : ∀ p q, friendship p q → ∀ a, wants p a ↔ wants q a) :
    ∀ a, wants child a ↔ wants father a := reading child father (love child father ephesians)

/-- III.18.5, arg. 3. Aquinas’s opponent argues that the blessed would lack what they will if they willed something God did not will. The stated supply condition connects the Augustinian description with the divine will. -/
theorem beatitude_precludes_an_ungranted_desire_under_the_objections_reading_of_the_comprehensor
    {P A : Type}
    (christ : P)
    (blessed : P → Prop)
    (wants has : P → A → Prop)
    (divinelyWilled : A → Prop)
    (state : blessed christ)
    (augustine : ∀ p a, blessed p → wants p a → has p a)
    (supply : ∀ p a, has p a → divinelyWilled a) :
    ∀ a, wants christ a → divinelyWilled a := fun a w => supply christ a (augustine christ a state w)

/-- III.18.5, ad 3. Christ has fruition by mind and still journeys in passible flesh. An injury of that flesh supplies a real counterexample to exclusion of all naturally adverse events from a comprehensor. -/
theorem vision_with_a_passible_body_leaves_room_for_an_event_contrary_to_natural_appetite
    {P E : Type}
    (christ : P)
    (injury : E)
    (enjoys passible : P → Prop)
    (harms contraryToNatural : E → P → Prop)
    (mind : enjoys christ)
    (flesh : passible christ)
    (event : harms injury christ)
    (nature : ∀ e p, passible p → harms e p → contraryToNatural e p) :
    (enjoys christ ∧ contraryToNatural injury christ) ∧ ¬ (∀ p, enjoys p → ∀ e, ¬ contraryToNatural e p) := by
  have h := nature injury christ flesh event
  exact ⟨⟨mind,h⟩,fun all => all christ mind injury h⟩

/-- III.18.5, s. c.. Augustine against Maximinus locates the difference disclosed in the prayer in the human heart. Lombard’s argument about the petition and acceptance distinguishes this reading from an inference to rational rebellion. -/
theorem augustines_reading_of_the_cup_locates_the_distinct_natural_desire_in_the_human_affect_without_attributing_rebellion
    {E : Type}
    (passion : E)
    (recoils accepts rebels : E → Prop)
    (showsHumanAffect : E → Prop)
    (petition : recoils passion)
    (submission : accepts passion)
    (rebellion : ∀ e, rebels e → ¬ accepts e)
    (augustine : ∀ e, recoils e → showsHumanAffect e) :
    (showsHumanAffect passion ∧ ¬ rebels passion) ∧ accepts passion := by
  have prayer := Lombard.the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will passion recoils accepts rebels petition submission rebellion
  exact ⟨⟨augustine passion prayer.1.1,prayer.1.2⟩,submission⟩

/-- III.18.6, arg. 1. The objection reads the prayer’s natural recoil and divine willingness through Aristotle’s comparison of movements specified by contrary termini. It needs an unqualified transfer from termini to wills. -/
theorem opposite_termini_imply_contrary_wills_if_the_motion_analogy_is_extended_without_a_qualification_of_respect
    {W E : Type}
    (human divine : W)
    (passion : E)
    (seeks flees : W → E → Prop)
    (contrary : W → W → Prop)
    (prayer : flees human passion ∧ seeks divine passion)
    (comparison : ∀ a b e, flees a e → seeks b e → contrary a b) :
    contrary human divine := comparison human divine passion prayer.1 prayer.2

/-- III.18.6, arg. 2. Isaiah supplies the willing offering while the flesh recoils. To assimilate this directly to Galatians requires the supposition that such different motions oppose one another. -/
theorem the_application_of_galatians_depends_on_treating_every_disagreement_of_flesh_and_spirit_as_an_impediment
    {P E : Type}
    (christ : P)
    (passion : E)
    (spirited fleshRecoil : P → E → Prop)
    (opposed : P → Prop)
    (isaiah : spirited christ passion)
    (flesh : fleshRecoil christ passion)
    (comparison : ∀ p e, spirited p e → fleshRecoil p e → opposed p) :
    opposed christ := comparison christ passion isaiah flesh

/-- III.18.6, arg. 3. The objection takes agony in Luke as a conflict of contrary decisions. Its inference turns on that sense of agony. -/
theorem lukan_agony_yields_conflict_of_wills_if_the_word_always_signifies_a_struggle_between_rational_judgments
    {P : Type}
    (christ : P)
    (agony contends contrary : P → Prop)
    (luke : agony christ)
    (meaning : ∀ p, agony p → contends p)
    (conflict : ∀ p, contends p → contrary p) :
    contrary christ := conflict christ (meaning christ luke)

/-- III.18.6, ad 1. Damascene’s explanation places the human nature’s proper movement within divine permission. The different inclinations thus give no general rule that every proper movement resists the divine ordering. -/
theorem a_human_inclination_permitted_by_divine_willing_can_differ_in_its_immediate_object_without_resisting_that_permission
    {M : Type}
    (recoil : M)
    (proper permitted resists : M → Prop)
    (human : proper recoil)
    (dispensation : ∀ m, proper m → permitted m)
    (conformity : ∀ m, permitted m → ¬ resists m) :
    (proper recoil ∧ permitted recoil ∧ ¬ resists recoil) ∧ ¬ (∀ m, proper m → resists m) := by
  have p := dispensation recoil human
  have h := conformity recoil p
  exact ⟨⟨human,p,h⟩,fun all => h (all recoil human)⟩

/-- III.18.6, ad 3. Aquinas distinguishes Damascene’s fear of impending misfortune from a struggle of reason unable to judge what is best. Christ’s settled judgment concerns human salvation through the Passion. -/
theorem sensory_distress_can_accompany_a_definite_practical_judgment_about_the_good_of_salvation
    {P : Type}
    (christ : P)
    (fearsIncoming settledForSalvation indecisive sensoryAgony : P → Prop)
    (garden : fearsIncoming christ)
    (reason : settledForSalvation christ)
    (judgment : ∀ p, settledForSalvation p → ¬ indecisive p)
    (damascene : ∀ p, fearsIncoming p → sensoryAgony p) :
    (sensoryAgony christ ∧ ¬ indecisive christ) ∧ ¬ (∀ p, sensoryAgony p → indecisive p) := by
  have h := judgment christ reason
  have a := damascene christ garden
  exact ⟨⟨a,h⟩,fun all => h (all christ a)⟩

/-- III.18.6, s. c.. The conciliar account in the Master distinguishes natures, operations and acting person. Aquinas cites the additional qualification in the definition that the human will follows the divine. The common end and ordered agreement are explicit here. -/
theorem the_conciliar_distinction_of_the_two_natural_wills_is_compatible_with_the_human_wills_following_the_divine_without_resistance
    {Person Nature Will Operation End : Type}
    (christ : Person)
    (divine human : Nature)
    (purpose : End)
    (will : Nature → Will)
    (operation : Nature → Operation)
    (natureOfWill : Will → Nature)
    (natureOfOperation : Operation → Nature)
    (agent : Operation → Person)
    (wills : Will → End → Prop)
    (follows resists : Will → Will → Prop)
    (natures : human ≠ divine)
    (properWill : ∀ n, natureOfWill (will n) = n)
    (properAct : ∀ n, natureOfOperation (operation n) = n)
    (oneSubject : agent (operation human) = christ ∧ agent (operation divine) = christ)
    (concord : wills (will human) purpose ∧ wills (will divine) purpose)
    (following : follows (will human) (will divine))
    (order : ∀ a b, follows a b → ¬ resists a b) :
    (will human ≠ will divine ∧ agent (operation human) = agent (operation divine)) ∧ (wills (will human) purpose ∧ wills (will divine) purpose) ∧ ¬ resists (will human) (will divine) := by
  have council := Lombard.the_two_natural_wills_and_operations_confessed_against_macarius_can_belong_to_one_and_the_same_acting_person christ divine human purpose will operation natureOfWill natureOfOperation agent wills natures properWill properAct oneSubject concord
  exact ⟨⟨council.1.1,council.2.1.1⟩,council.2.1.2,order _ _ following⟩

end Aquinas.FreeElectionAndConcordInTheGarden
