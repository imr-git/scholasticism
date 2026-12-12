import Scholasticism.Aquinas.MoralSinSpecies

namespace Aquinas.Prologues

/-- General prologue. The teaching office extends to beginners. An
    exposition meeting that obligation must supply each prior item in
    time for a learner who still needs it. -/
theorem instruction_for_beginners_requires_an_order_they_can_follow {T R : Type}
    (p q : T) (reader : R) (stage : T → Nat) (novice instructed : R → Prop)
    (needs : R → T → T → Prop) (beginning : novice reader)
    (office : ∀ r, novice r → instructed r) (dependency : needs reader p q)
    (adequacy : ∀ r a b, instructed r → needs r a b → stage a < stage b) :
    instructed reader ∧ stage p < stage q ∧ ¬ stage q ≤ stage p := by
  have h := office reader beginning
  have preceding := adequacy _ _ _ h dependency
  exact ⟨h, preceding, Nat.not_le_of_lt preceding⟩

/-- General prologue. The same two subjects can appear in a text and still
    be presented in an order that violates the dependency between them. -/
theorem covering_the_same_material_does_not_ensure_teaching_order :
    ∃ (text lesson : Bool → Nat),
      (∀ n, (∃ t, text t = n) ↔ ∃ t, lesson t = n) ∧
      text true < text false ∧ lesson false < lesson true := by
  refine ⟨fun t => if t then 0 else 1, fun t => if t then 1 else 0, ?_, by decide, by decide⟩
  intro n
  constructor <;> rintro ⟨t, h⟩ <;> cases t
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

/-- I-II, prologue. On Damascene's reading of the divine image, an
    intellectual agent with free choice governs acts of its own. This is
    the formal respect under which the second part studies a human agent. -/
theorem the_divine_image_introduces_the_human_agent_as_a_principle {P A : Type}
    (human : P) (image understands free : P → Prop) (elects governs : P → A → Prop)
    (likeness : image human) (reading : ∀ p, image p → understands p ∧ free p)
    (exercise : ∃ a, elects human a) (mastery : ∀ p a, understands p → free p → elects p a → governs p a) :
    free human ∧ ∃ a, elects human a ∧ governs human a := by
  obtain ⟨rational, choice⟩ := reading human likeness
  obtain ⟨a, chosen⟩ := exercise
  exact ⟨choice, a, chosen, mastery _ _ rational choice chosen⟩

/-- II-II, prologue. A general moral description may fit two cases while
    leaving open the difference that matters for deliberating about this act. -/
theorem one_general_description_can_leave_a_particular_judgment_open :
    ∃ (common : Bool → Unit) (fits : Bool → Prop),
      common true = common false ∧ fits true ∧ ¬ fits false :=
  ⟨fun _ => (), fun t => t = true, rfl, rfl, Bool.noConfusion⟩

/-- II-II, prologue. The precept about adultery needs the account of its
    vice; that account in turn needs the opposed virtue. Treating them
    together permits a single presentation satisfying both dependencies. -/
theorem a_precept_can_use_the_account_of_its_opposed_vice_and_virtue {T : Type}
    (virtue vice precept : T) (stage : T → Nat)
    (contrast : stage virtue < stage vice) (matter : stage vice < stage precept) :
    stage virtue < stage precept ∧ ¬ stage precept < stage virtue := by
  have earlier := Nat.lt_trans contrast matter
  exact ⟨earlier, Nat.lt_asymm earlier⟩

/-- II-II, prologue. I-II.72.1 supplies the distinction of specific objects.
    The virtue-topic may group the right and wrong uses of the same matter
    under one subject even as different chosen objects distinguish vices. -/
theorem common_matter_groups_exposition_while_objects_distinguish_vices {A O S T : Type}
    (a b : A) (obj : A → O) (species : A → S) (topic : A → T)
    (specific : ∀ x y, species x = species y → obj x = obj y)
    (different : obj a ≠ obj b) (oneMatter : topic a = topic b) :
    species a ≠ species b ∧ topic a = topic b :=
  ⟨Aquinas.MoralSinSpecies.the_chosen_object_distinguishes_sins_in_species obj species a b different specific, oneMatter⟩

/-- II-II, prologue. Producing an artifact belongs in Aquinas's account to the
    productive order. Prudence concerns action; the two have different
    formal ends even where they enter the same human undertaking. -/
theorem the_end_of_making_distinguishes_art_from_prudence {H E : Type}
    (art prudence : H) (product action : E) (endOf : H → E)
    (making : endOf art = product) (doing : endOf prudence = action) (different : product ≠ action) :
    art ≠ prudence := fun same => different (making.symm.trans ((congrArg endOf same).trans doing))

/-- I.2 and III, prologues. Christ as way, the means of communicating his
    saving work, and the end of resurrection belong within a study of the
    way to eternal life. The salvific role is a revealed premise. -/
theorem a_full_account_of_the_way_to_life_includes_the_saviour_and_his_benefits {T : Type}
    (christ sacraments life : T) (covers : T → Prop) (mediates : T → T → Prop)
    (goal : covers life) (way : mediates christ life) (gifts : mediates sacraments life)
    (complete : ∀ means e, covers e → mediates means e → covers means) :
    covers christ ∧ covers sacraments ∧ covers life :=
  ⟨complete _ _ goal way, complete _ _ goal gifts, goal⟩

/-- I.3, prologue. Knowledge that something exists need not supply a
    positive grasp of what it is. Excluding a mode of being can still
    narrow the possibilities consistent with that knowledge. -/
theorem denying_a_creaturely_mode_can_narrow_a_description {M : Type}
    (mode : M) (possibleAfter possibleBefore : M → Prop)
    (initial : possibleBefore mode) (excluded : ¬ possibleAfter mode)
    (refines : ∀ m, possibleAfter m → possibleBefore m) :
    (∀ m, possibleAfter m → possibleBefore m) ∧ ¬ (∀ m, possibleBefore m → possibleAfter m) :=
  ⟨refines, fun converse => excluded (converse mode initial)⟩


/-- I-II.1 prologue. Whether an act directs one to the end cannot be
    settled by the act in isolation. Changing the stipulated end in this
    counterexample changes whether the same intermediate step is suitable. -/
theorem the_suitability_of_a_means_depends_on_its_end :
    ∃ (leadsTo : Unit → Bool → Prop), leadsTo () true ∧ ¬ leadsTo () false :=
  ⟨fun _ e => e = true, rfl, Bool.noConfusion⟩

inductive PrincipalVirtue where
  | faith | hope | charity | prudence | justice | fortitude | temperance
  deriving DecidableEq

def isTheological : PrincipalVirtue → Bool
  | .faith | .hope | .charity => true
  | _ => false

def isCardinal : PrincipalVirtue → Bool
  | .prudence | .justice | .fortitude | .temperance => true
  | _ => false

/-- II-II prologue. Given Aquinas's reduction of moral topics to the
    principal virtues, every topic assigned a principal virtue falls
    within exactly one of the two parts of the treatment. The classification
    of topics and the exhaustive enumeration of headings are separate steps. -/
theorem the_seven_principal_virtues_supply_two_exhaustive_classes {T : Type}
    (pertains : T → PrincipalVirtue → Prop) (moral : T → Prop)
    (reduction : ∀ t, moral t → ∃ v, pertains t v) :
    (∀ v, (isTheological v = true ↔ isCardinal v = false) ∧
      (isCardinal v = true ↔ isTheological v = false)) ∧
    (∀ t, moral t → ∃ v, pertains t v ∧ (isTheological v = true ∨ isCardinal v = true)) := by
  constructor
  · intro v
    cases v <;> decide
  · intro t h
    obtain ⟨v,hv⟩ := reduction t h
    refine ⟨v,hv,?_⟩
    cases v <;> decide

end Aquinas.Prologues
