import Scholasticism.Aquinas.PersonalUnion

namespace Aquinas.IntegralHumanity

/-- III.5.1. Three independent arguments run from the nature assumed, the
    saving death, and the truth of the manifestation. The last two eliminate
    the phantom on different grounds. -/
theorem a_real_body_by_three_arguments (human body dies salvation phantom deceives : Prop)
    (hasBody : human → body) (savingDeath : salvation → dies)
    (appearanceOnly : phantom → ¬ dies) (falseShowing : phantom → deceives)
    (truth : ¬ deceives) : (human → body) ∧ (salvation → ¬ phantom) ∧ ¬ phantom :=
  ⟨hasBody, fun h p => appearanceOnly p (savingDeath h), fun p => truth (falseShowing p)⟩

/-- III.5.1 ad 1, 3. One figure can faithfully signify an embodied person
    while lacking that person's bodily reality. Likeness of species can also
    hold between two genuinely embodied individuals. -/
theorem likeness_has_two_distinct_uses :
    ∃ (bodied : Nat → Prop) (figures sameSpecies : Nat → Nat → Prop),
      figures 0 1 ∧ ¬ bodied 0 ∧ bodied 1 ∧ sameSpecies 1 2 ∧ bodied 2 ∧
      ¬ (∀ x y, figures x y → (bodied x ↔ bodied y)) := by
  let body := fun x : Nat => x ≠ 0
  refine ⟨body, fun x y => x = 0 ∧ y = 1, fun x y => body x ∧ body y,
    ⟨rfl, rfl⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun h => h rfl
  · change (_ : Nat) ≠ 0
    decide
  · change (_ : Nat) ≠ 0
    decide
  · change (_ : Nat) ≠ 0
    decide
  · change (_ : Nat) ≠ 0
    decide
  · intro h
    exact (h 0 1 ⟨rfl, rfl⟩).mpr (by decide) rfl

/-- III.5.2. Reconstruct the three tests using Aquinas's premises about
    natural form, celestial matter, passibility, and a truthful showing. -/
theorem heavenly_matter_fails_three_tests
    (human flesh celestial suffers incapable showsFlesh deceives : Prop)
    (matter : human → flesh) (differentMatter : celestial → ¬ flesh)
    (impassible : celestial → incapable) (cannotSuffer : incapable → ¬ suffers)
    (misrepresents : showsFlesh → ¬ flesh → deceives) :
    (human → ¬ celestial) ∧ (suffers → ¬ celestial) ∧
      (showsFlesh → ¬ deceives → ¬ celestial) :=
  ⟨fun h c => differentMatter c (matter h), fun s c => cannotSuffer (impassible c) s,
    fun shown honest c => honest (misrepresents shown (differentMatter c))⟩

/-- III.5.2 ad 1–2. Heavenly efficient cause and earthly matter can coincide;
    absence of guilt and temporary passibility likewise can coincide. -/
theorem origin_by_power_does_not_fix_material
    : ∃ (formedFrom formedBy : Bool → Bool → Prop) (guilty penal : Bool → Prop),
        formedFrom true false ∧ formedBy true true ∧ ¬ formedFrom true true ∧
        ¬ guilty true ∧ penal true ∧ ¬ penal false :=
  ⟨fun _ m => m = false, fun _ c => c = true, fun _ => False, fun t => t = true,
    rfl, rfl, Bool.noConfusion, id, rfl, Bool.noConfusion⟩

/-- III.5.3. A figure of prophecy transfers a term. The narrative argument
    requires the additional premise that a human affection is narrated of
    Christ in its proper sense. A merely figurative use supplies no instance. -/
theorem narrative_affection_requires_a_soul {Report Subject : Type} (christ : Subject)
    (history predicated affection : Report → Prop) (about : Report → Subject → Prop)
    (experienced : Subject → Report → Prop) (hasSoul : Subject → Prop)
    (readHistory : ∀ r p, history r → about r p → predicated r → experienced p r)
    (needsSubject : ∀ r p, affection r → experienced p r → hasSoul p)
    (gospel : ∃ r, history r ∧ about r christ ∧ predicated r ∧ affection r) : hasSoul christ := by
  obtain ⟨r, h, subject, said, kind⟩ := gospel
  exact needsSubject r christ kind (readHistory r christ h subject said)

/-- III.5.3, co. Augustine's four alternatives for omitting the soul.
    The premises exclude innocence, estrangement from the Creator, inability
    to heal, and contempt for the rational creature. -/
inductive Omission where | innocent | alien | incurable | despised

theorem the_four_grounds_for_omitting_the_soul_fail (omitted : Prop) (ground : Omission → Prop)
    (exhaustive : omitted → ∃ g, ground g)
    (transgression : ¬ ground .innocent) (madeByGod : ¬ ground .alien)
    (power : ¬ ground .incurable) (wisdom : ¬ ground .despised) : ¬ omitted := by
  intro h
  obtain ⟨g, hg⟩ := exhaustive h
  cases g with
  | innocent => exact transgression hg
  | alien => exact madeByGod hg
  | incurable => exact power hg
  | despised => exact wisdom hg

/-- III.5.3 ad 1–2. Naming the visible part can designate an entire human.
    The efficient source's activity is consistent with a distinct intrinsic
    principle of life and, on the stated causal premise, produces it. -/
theorem naming_flesh_and_the_cause_of_its_life {Part : Type} (body soul : Part)
    (named belongs : Part → Prop) (wordVivifies : Prop) (visible : named body)
    (omission : ¬ named soul) (source : wordVivifies)
    (givesForm : wordVivifies → belongs soul) :
    belongs soul ∧ named body ∧ ¬ (∀ p, belongs p → named p) :=
  ⟨givesForm source, visible, fun all => omission (all soul (givesForm source))⟩

/-- III.5.4. Wonder is manifested in a narrated act. The wonderer observes
    an effect, seeks its unknown cause, and exercises a rational capacity.
    A second argument proceeds from the subject of justifying grace. -/
theorem wonder_and_healing_require_the_mind {Agent Effect : Type} (p : Agent)
    (wonders inquires : Agent → Effect → Prop) (rational justified : Agent → Prop)
    (wonder : ∃ e, wonders p e) (inquiry : ∀ a e, wonders a e → inquires a e)
    (reason : ∀ a e, inquires a e → rational a)
    (recipient : ∀ a, justified a → rational a) :
    rational p ∧ ∀ a, ¬ rational a → ¬ justified a := by
  obtain ⟨e, marvel⟩ := wonder
  exact ⟨reason p e (inquiry p e marvel), fun a lacks receives => lacks (recipient a receives)⟩

/-- III.5.4 ad 1–2. A source's presence can make its image unnecessary
    as a substitute and simultaneously perfect it as its recipient. -/
theorem a_present_exemplar_can_perfect_its_image :
    ∃ (present substitute perfected : Bool → Prop),
      present true ∧ ¬ substitute true ∧ perfected true ∧
      (∀ t, present t → perfected t) ∧ (∀ t, substitute t → ¬ present t) :=
  ⟨fun t => t = true, fun t => t = false, fun t => t = true,
    rfl, Bool.noConfusion, rfl, fun _ h => h, by rintro _ rfl; exact Bool.noConfusion⟩

/-- III.5.3–4. In the human composite the received form accounts for the
    species of the flesh. A human soul's intellectual power is distinct from
    the bodily organ it informs through its essence (a. 4 ad 3). -/
theorem specifically_human_flesh_requires_a_rational_soul {Body Soul : Type}
    (b : Body) (humanFlesh : Body → Prop) (forms : Soul → Body → Prop)
    (humanSoul rational : Soul → Prop) (flesh : humanFlesh b)
    (specification : ∀ x, humanFlesh x → ∃ s, forms s x ∧ humanSoul s)
    (difference : ∀ s, humanSoul s → rational s) :
    ∃ s, forms s b ∧ rational s := by
  obtain ⟨s, form, human⟩ := specification b flesh
  exact ⟨s, form, difference s human⟩

end Aquinas.IntegralHumanity
