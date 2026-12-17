import Scholasticism.Aquinas.BeingAndWill

namespace Aquinas.NaturePersonAndTheDifferentActsOfWilling

/-- III.18.1, arg. 1. The objection makes first-moving and commanding definitive of each will. If all human acts are moved by divine willing, this criterion would exclude a human will. -/
theorem divine_command_excludes_a_human_will_if_every_will_must_be_an_unmoved_first_mover
    {W : Type}
    (human : W)
    (movedByDivine will : W → Prop)
    (movement : movedByDivine human)
    (criterion : ∀ w, will w → ¬ movedByDivine w) :
    ¬ will human := fun h => criterion human h movement

/-- III.18.1, ad 1. Philippians attributes willing and performing to divine action in the saints. Their example excludes a rule that would erase their own acts through dependence on God. -/
theorem the_divinely_moved_willing_of_the_saints_refutes_the_rule_that_being_moved_by_god_removes_human_willing
    {P : Type}
    (saint christ : P)
    (godMoves humanWills follows : P → Prop)
    (philippians : godMoves saint ∧ humanWills saint)
    (psalm : godMoves christ ∧ follows christ)
    (voluntary : ∀ p, follows p → humanWills p) :
    (godMoves christ ∧ humanWills christ) ∧ ¬ (∀ p, godMoves p → ¬ humanWills p) := ⟨⟨psalm.1,voluntary christ psalm.2⟩,fun all => all saint philippians.1 philippians.2⟩

/-- III.18.1, arg. 2. The objection treats the principal mover’s willing as exhausting the activity of every kind of instrument. -/
theorem the_instrumental_humanity_lacks_its_own_will_if_every_instrument_is_moved_like_an_inanimate_tool
    {A : Type}
    (humanity : A)
    (instrument ownWilling : A → Prop)
    (union : instrument humanity)
    (rule : ∀ x, instrument x → ¬ ownWilling x) :
    ¬ ownWilling humanity := rule humanity union

/-- III.18.1, ad 2. Aquinas distinguishes the movement of an inanimate tool, the sensitive response of a horse, and the willing response of a rational agent. This models the last case against a blanket instrumental exclusion. -/
theorem the_kind_of_instrument_determines_whether_it_can_answer_a_principal_mover_through_its_own_will
    {A : Type}
    (human : A)
    (instrument rational moved ownWilling : A → Prop)
    (union : instrument human ∧ rational human)
    (command : moved human)
    (kind : ∀ a, instrument a → rational a → moved a → ownWilling a) :
    (moved human ∧ ownWilling human) ∧ ¬ (∀ a, instrument a → ¬ ownWilling a) := by
  have h := kind human union.1 union.2 command
  exact ⟨⟨command,h⟩,fun all => all human union.1 h⟩

/-- III.18.1, arg. 3. The objection moves from the contingency of a voluntary act to a claim about whether its power follows nature. -/
theorem the_nonnecessity_of_an_act_would_remove_its_power_from_nature_if_natural_powers_necessitated_all_their_acts
    {A : Type}
    (choice : A)
    (necessary : A → Prop)
    (powerNatural : Prop)
    (contingent : ¬ necessary choice)
    (transfer : powerNatural → ∀ a, necessary a) :
    ¬ powerNatural := fun h => contingent (transfer h choice)

/-- III.18.1, ad 3. The reply distinguishes willing happiness as end and freely choosing from among means. A natural origin of the faculty does not make every act necessary. -/
theorem a_natural_power_of_will_can_be_necessary_to_humanity_while_its_election_of_a_means_is_contingent
    {A : Type}
    (endAct meansAct : A)
    (necessary enacted : A → Prop)
    (naturalPower : Prop)
    (nature : naturalPower)
    (endOfWill : enacted endAct ∧ necessary endAct)
    (choice : enacted meansAct ∧ ¬ necessary meansAct) :
    (naturalPower ∧ enacted endAct ∧ enacted meansAct) ∧ endAct ≠ meansAct ∧ ¬ (∀ a, enacted a → necessary a) := ⟨⟨nature,endOfWill.1,choice.1⟩,fun e => choice.2 (e ▸ endOfWill.2),fun all => choice.2 (all meansAct choice.1)⟩

/-- III.18.1, arg. 4. Damascene attributes the particular manner of willing to the person. The objection treats every power with a determinate manner as individuated by person alone. -/
theorem the_personal_determination_of_how_one_wills_yields_one_will_only_if_it_fixes_the_identity_of_the_natural_power
    {P W : Type}
    (christ : P)
    (divine human : W)
    (exercisedBy : W → P → Prop)
    (personal : exercisedBy divine christ ∧ exercisedBy human christ)
    (unique : ∀ w v p, exercisedBy w p → exercisedBy v p → w = v) :
    divine = human := unique divine human christ personal.1 personal.2

/-- III.18.1, ad 4. A mode qualifies the act or faculty whose mode it is. The divine hypostasis determines how a specifically human will acts while its natural ground remains distinguishable. -/
theorem the_personal_mode_of_human_willing_can_be_conformity_to_the_divine_without_identity_of_its_natural_power
    {W N : Type}
    (human divine : W)
    (humanNature divineNature : N)
    (natureOf : W → N)
    (conforms : W → W → Prop)
    (grounds : natureOf human = humanNature ∧ natureOf divine = divineNature)
    (distinction : humanNature ≠ divineNature)
    (mode : conforms human divine) :
    conforms human divine ∧ human ≠ divine := ⟨mode,fun e => distinction (grounds.1.symm.trans ((congrArg natureOf e).trans grounds.2))⟩

/-- III.18.1, s. c.. Luke supplies the contrast between mine and yours. Ambrose’s reading locates the first according to humanity and contrasts the temporality of human willing with eternal divinity. -/
theorem the_prayer_in_luke_contrasts_a_temporal_human_will_with_eternal_divine_willing_on_ambroses_interpretation
    {W : Type}
    (mine yours : W)
    (human divine temporal : W → Prop)
    (ambrose : human mine ∧ divine yours)
    (creature : ∀ w, human w → temporal w)
    (eternity : ∀ w, divine w → ¬ temporal w) :
    (human mine ∧ divine yours) ∧ mine ≠ yours := ⟨ambrose,fun e => eternity yours ambrose.2 (e ▸ creature mine ambrose.1)⟩

/-- III.18.2, arg. 1. Aristotle distinguishes rational will from irascible and concupiscible appetite. Under a strictly essential use a sensitive power cannot be that rational will. -/
theorem restricting_the_proper_name_of_will_to_reason_excludes_a_sensory_will_if_no_participative_use_is_admitted
    {F : Type}
    (sensory : F)
    (sensitive rational will : F → Prop)
    (appetite : sensitive sensory)
    (division : ∀ f, sensitive f → ¬ rational f)
    (proper : ∀ f, will f → rational f) :
    ¬ will sensory := fun h => division sensory appetite (proper sensory h)

/-- III.18.2, arg. 2. The objection joins Augustine’s serpent as a figure of sensuality with the likeness of a poisonous animal without its poison. The universal inference depends on what the serpent figures. -/
theorem excluding_the_serpents_poison_excludes_sensitive_appetite_only_if_the_type_covers_the_whole_faculty
    {P : Type}
    (christ : P)
    (appetite poisoned : P → Prop)
    (likeness : ¬ poisoned christ)
    (reading : ∀ p, appetite p → poisoned p) :
    ¬ appetite christ := fun h => likeness (reading christ h)

/-- III.18.2, ad 2. The serpent signifies the corruption associated with the fomes under this interpretation. A genuinely assumed faculty can therefore lack what is figured by poison. -/
theorem the_serpents_poison_can_figure_corruption_while_sensual_appetite_itself_remains
    {P : Type}
    (christ : P)
    (appetite disordered hasPoison : P → Prop)
    (incarnation : appetite christ)
    (rectitude : ¬ disordered christ)
    (figure : ∀ p, hasPoison p → disordered p) :
    (appetite christ ∧ ¬ hasPoison christ) ∧ ¬ (∀ p, appetite p → hasPoison p) := by
  have h := fun q => rectitude (figure christ q)
  exact ⟨⟨incarnation,h⟩,fun all => h (all christ incarnation)⟩

/-- III.18.2, arg. 3. The objection transfers the rule that will follows nature to the count of proper human wills. It does not settle participation of sensitive appetite. -/
theorem one_human_nature_excludes_a_second_proper_human_will_if_natural_powers_are_counted_one_per_nature_here
    {F N : Type}
    (reason sense : F)
    (human : N)
    (natureOf : F → N)
    (proper : F → Prop)
    (both : natureOf reason = human ∧ natureOf sense = human)
    (rational : proper reason)
    (separate : reason ≠ sense)
    (oneWill : ∀ f g, proper f → proper g → natureOf f = natureOf g → f = g) :
    ¬ proper sense := fun h => separate (oneWill reason sense rational h (both.1.trans both.2.symm))

/-- III.18.2, ad 3. Aquinas compares participation to a surface visible by its color. A sensitive act called voluntary in virtue of reason can depend on that very principle. -/
theorem the_visibility_of_a_surface_through_color_illustrates_why_participation_need_not_add_a_second_independent_principle
    {F : Type}
    (sense reason : F)
    (follows : F → F → Prop)
    (denominatedBy : F → F)
    (properPrinciple : F → F)
    (distinctFaculty : F → F → Prop)
    (obedience : follows sense reason)
    (derivative : ∀ f r, follows f r → denominatedBy f = properPrinciple r)
    (difference : distinctFaculty sense reason) :
    (distinctFaculty sense reason ∧ denominatedBy sense = properPrinciple reason) ∧ ¬ (∀ f r, distinctFaculty f r → denominatedBy f ≠ properPrinciple r) := by
  have h := derivative sense reason obedience
  exact ⟨⟨difference,h⟩,fun all => all sense reason difference h⟩

/-- III.18.2, s. c.. Ambrose associates sorrow and what Christ calls his own will. Since sorrow belongs to sensitive appetite, the attribution requires a participative sense of will according to Aquinas. -/
theorem ambroses_association_of_assumed_sorrow_and_will_supports_a_sensory_application_of_will
    {A : Type}
    (sorrow : A)
    (sensitive ascribedToWill : A → Prop)
    (ambrose : ascribedToWill sorrow)
    (seat : sensitive sorrow) :
    (∃ a, sensitive a ∧ ascribedToWill a) ∧ ¬ (∀ a, sensitive a → ¬ ascribedToWill a) := ⟨⟨sorrow,seat,ambrose⟩,fun all => all sorrow seat ambrose⟩

/-- III.18.3, arg. 1. Damascene’s division into natural and rational willing is granted. The disputed transfer identifies distinct sorts of acts with distinct faculties. -/
theorem damascenes_two_kinds_of_human_willing_yield_two_powers_only_if_each_kind_of_act_has_a_separate_power
    {A F : Type}
    (natural rational : A)
    (power : A → F)
    (kinds : natural ≠ rational)
    (transfer : ∀ a b, a ≠ b → power a ≠ power b) :
    power natural ≠ power rational := transfer natural rational kinds

/-- III.18.3, arg. 2. The objector analogizes sensation and intellect to reasoning and simple intellectual apprehension. The premise that the latter are different powers needs defense. -/
theorem the_analogy_with_intellect_and_reason_yields_distinct_appetitive_powers_only_if_the_compared_cognitive_powers_are_distinct
    {F : Type}
    (intellect reasoning : F)
    (appetite : F → F)
    (division : intellect ≠ reasoning)
    (analogy : ∀ a b, a ≠ b → appetite a ≠ appetite b) :
    appetite intellect ≠ appetite reasoning := analogy intellect reasoning division

/-- III.18.3, ad 2. The reply invokes the First Part’s rejection of two separate powers for intellect and reason. The same ground yields the same corresponding appetite under the objector’s comparison. -/
theorem one_intellective_power_for_simple_apprehension_and_reasoning_removes_the_premise_of_the_appetite_analogy
    {F A : Type}
    (intellect reasoning : F)
    (appetite : F → A)
    (same : intellect = reasoning) :
    appetite intellect = appetite reasoning := congrArg appetite same

/-- III.18.3, arg. 3. The reported will of pity belongs to the rational side. An additional faculty follows only with distinctness from the will already counted. -/
theorem calling_pity_a_rational_will_yields_an_extra_will_only_if_pity_requires_a_distinct_power
    {W : Type}
    (pity nature : W)
    (rational : W → Prop)
    (location : rational pity ∧ rational nature)
    (separate : pity ≠ nature) :
    ∃ a b, rational a ∧ rational b ∧ a ≠ b := ⟨pity,nature,location.1,location.2,separate⟩

/-- III.18.3, ad 3. The reply specifies pity by its object, the other’s harm considered simply. This falls under willing as nature and therefore supplies no requirement for a further power. -/
theorem pitys_recoil_from_anothers_harm_absolutely_considered_can_be_an_act_of_the_natural_will
    {A F : Type}
    (pity : A)
    (natureWill : F)
    (recoilsAtOtherHarm : A → Prop)
    (bears : A → F → Prop)
    (object : recoilsAtOtherHarm pity)
    (absolute : ∀ a, recoilsAtOtherHarm a → bears a natureWill) :
    ∃ a, recoilsAtOtherHarm a ∧ bears a natureWill := ⟨pity,object,absolute pity object⟩

/-- III.18.3, s. c.. The counterargument confines the counting rule to the order of properly human acts. Under the uniqueness of the first mover in this order two proposed proper wills coincide. -/
theorem first_motion_in_a_single_order_of_human_acts_fixes_one_proper_rational_will
    {F : Type}
    (a b : F)
    (rationalWill firstMover : F → Prop)
    (powers : rationalWill a ∧ rationalWill b)
    (office : ∀ f, rationalWill f → firstMover f)
    (unique : ∀ f g, firstMover f → firstMover g → f = g) :
    a = b := unique a b (office a powers.1) (office b powers.2)

end Aquinas.NaturePersonAndTheDifferentActsOfWilling
