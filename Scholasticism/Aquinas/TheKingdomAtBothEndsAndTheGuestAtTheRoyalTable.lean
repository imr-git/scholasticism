import Scholasticism.Aquinas.MoralBeatitudes
import Scholasticism.Aquinas.TheObjectOfJeremiahsPromiseAndTheKingdomAtBothEnds

namespace Aquinas.TheKingdomAtBothEndsAndTheGuestAtTheRoyalTable

/-- I-II.69.4 arg. 1 and ad 1. Identity of the ultimate object does not identify the relations under which a promise fits a work. A witness with two distinct explanatory relations defeats uniqueness of description. -/
theorem distinct_descriptions_can_refer_to_one_reward_and_explain_different_merits : ∃ (denotes : Bool → Unit) (fits : Bool → Bool → Prop),
    denotes true = denotes false ∧ fits true true ∧ fits false false ∧ ¬ fits true false ∧
      ¬ (∀ a b, denotes a = denotes b → ∀ work, fits a work ↔ fits b work) := by
  refine ⟨fun _ => (), fun word work => word = work, rfl, rfl, rfl, Bool.noConfusion, ?_⟩
  intro all
  exact Bool.noConfusion ((all true false rfl true).1 rfl)

/-- I-II.69.4 arg. 2. Augustine identifies the recurring promise in the first and eighth sayings. At least one distinct intervening reward supplies a test of the objector's inference. -/
theorem repetition_of_the_kingdom_at_the_ends_does_not_imply_verbal_repetition_at_every_stage : TheObjectOfJeremiahsPromiseAndTheKingdomAtBothEnds.kingdomAt 0 ∧ TheObjectOfJeremiahsPromiseAndTheKingdomAtBothEnds.kingdomAt 7 ∧ ¬ TheObjectOfJeremiahsPromiseAndTheKingdomAtBothEnds.kingdomAt 1 ∧ ¬ (∀ i : Fin 8, TheObjectOfJeremiahsPromiseAndTheKingdomAtBothEnds.kingdomAt i) := by
  have middle : ¬ TheObjectOfJeremiahsPromiseAndTheKingdomAtBothEnds.kingdomAt 1 := by
    unfold TheObjectOfJeremiahsPromiseAndTheKingdomAtBothEnds.kingdomAt
    decide
  exact ⟨Or.inl rfl, Or.inr rfl, middle, fun all => middle (all 1)⟩

/-- I-II.69.4 arg. 3 and ad 3. A good can be possessed insecurely or securely in sorrow. These two witnesses establish distinct additional conditions in the progressive description of one kingdom. -/
theorem a_secure_possession_adds_something_to_having_and_consolation_adds_something_to_possession
    {P : Type} (has secure joyful : P → Prop) (disputed sorrowful : P)
    (first : has disputed ∧ ¬ secure disputed) (second : secure sorrowful ∧ ¬ joyful sorrowful)
    (foundation : ∀ p, secure p → has p) :
    (∃ p, has p ∧ ¬ secure p) ∧ (∃ p, has p ∧ secure p ∧ ¬ joyful p) ∧ disputed ≠ sorrowful :=
  ⟨⟨disputed, first⟩, ⟨sorrowful, foundation _ second.1, second⟩, fun eq => first.2 (eq.symm ▸ second.1)⟩

/-- I-II.69.4 s.c. and co. The authority of the promiser supplies the assignment. It does not by itself select the particular explanatory relation a subsequent argument must establish. -/
theorem the_lords_promise_and_its_explanation_have_distinct_roles_in_the_argument : ∃ (promised explained : Bool → Prop),
    (∀ p, promised p) ∧ explained true ∧ ¬ explained false ∧ ¬ (∀ p, promised p → explained p) :=
  ⟨fun _ => True, fun p => p = true, fun _ => trivial, rfl, Bool.noConfusion,
    fun all => Bool.noConfusion (all false trivial)⟩

/-- I-II.69.4 co. A common aim of security does not require the same means to it. Receiving peaceful possession is compatible with forgoing attempts to destroy an enemy. -/
theorem the_end_promised_to_the_meek_is_security_without_the_harm_used_to_seek_it
    {A : Type} (secure peaceful harms : A → Prop) (inheritance : A)
    (quiet : peaceful inheritance) (safety : ∀ a, peaceful a → secure a)
    (peace : ∀ a, peaceful a → ¬ harms a) :
    (secure inheritance ∧ ¬ harms inheritance) ∧ ¬ (∀ a, secure a → harms a) :=
  ⟨⟨safety _ quiet, peace _ quiet⟩, fun req => peace _ quiet (req _ (safety _ quiet))⟩

/-- I-II.69.4 co. Adoption from conformity to the God of unity has a different ground from natural generation. The derivation from peacemaking goes through resemblance to the exemplar. -/
theorem the_peacemakers_likeness_can_explain_filiation_without_an_inference_to_natural_sonship
    {P : Type} (makesPeace imitates fitting naturallyBegotten : P → Prop) (p : P)
    (acts : makesPeace p) (exemplar : ∀ x, makesPeace x → imitates x)
    (likeness : ∀ x, imitates x → fitting x) (created : ¬ naturallyBegotten p) :
    (fitting p ∧ ¬ naturallyBegotten p) ∧ ¬ (∀ x, fitting x → naturallyBegotten x) := by
  have filial := MoralBeatitudes.the_peacemakers_reward_fits_imitation_of_god makesPeace imitates fitting p acts exemplar likeness
  exact ⟨⟨filial, created⟩, fun rule => created (rule _ filial)⟩

/-- I-II.69.4 ad 2. Ambrose's proposed comparison concerns release from the body and being with Christ after resurrection. The same kingdom can be involved while bodily participation distinguishes the states. -/
theorem the_same_kingdom_can_be_promised_to_a_separated_soul_and_to_a_resurrected_person
    {S R : Type} (kingdom : S → R) (bodily : S → Prop) (separated reunited : S)
    (one : kingdom separated = kingdom reunited) (apart : ¬ bodily separated) (restored : bodily reunited) :
    (kingdom separated = kingdom reunited ∧ separated ≠ reunited) ∧
      ¬ (∀ x y, kingdom x = kingdom y → (bodily x ↔ bodily y)) :=
  ⟨⟨one, fun eq => apart (eq.symm ▸ restored)⟩, fun all => apart ((all _ _ one).2 restored)⟩

/-- I-II.69.4 ad 3. The comparison in the royal house distinguishes dining, seeing the king and enjoying the dignity of a son. The higher condition can include privileges shared with a lower one without being implied by them. -/
theorem admission_to_the_royal_table_and_sight_of_the_king_do_not_alone_establish_the_status_of_a_son : ∃ (dines sees filial : Nat → Prop), dines 0 ∧ ¬ sees 0 ∧ dines 1 ∧ sees 1 ∧ ¬ filial 1 ∧
    (dines 2 ∧ sees 2 ∧ filial 2) ∧ ¬ (∀ g, dines g → sees g → filial g) := by
  refine ⟨fun _ => True, fun g => 1 ≤ g, fun g => 2 ≤ g, trivial, by decide, trivial, by decide, by decide,
    ⟨trivial, by decide, by decide⟩, ?_⟩
  intro inherit
  exact (by decide : ¬ (2 : Nat) ≤ 1) (inherit 1 trivial (by decide))


/-- I-II.69.4 ad 2. If perseverance under trial confirms the earlier goods and each earlier good carries its promised reward, the eighth saying can gather all these rewards without naming them again. -/
theorem firmness_in_the_preceding_works_transmits_their_rewards_to_the_eighth_saying
    {G R : Type} (earlier held : G → Prop) (promised : G → R → Prop) (due : R → Prop)
    (firm : Prop) (confirmed : firm → ∀ g, earlier g → held g)
    (promise : ∀ g r, held g → promised g r → due r) :
    firm → ∀ r, (∃ g, earlier g ∧ promised g r) → due r := by
  intro stable r source
  obtain ⟨g, previous, assigned⟩ := source
  exact promise g r (confirmed stable g previous) assigned

/-- I-II.69.4 co. Satiation and the removal of misery are desired ends. Their being promised to the just and merciful undercuts the claim that one must withhold payment or aid in order to attain them. -/
theorem the_goods_that_tempt_someone_to_withhold_justice_or_mercy_can_be_promised_to_the_just_and_merciful
    {P : Type} (just merciful satisfaction relief : P → Prop) (p : P)
    (works : just p ∧ merciful p) (first : ∀ x, just x → satisfaction x)
    (second : ∀ x, merciful x → relief x) :
    (satisfaction p ∧ relief p) ∧ ¬ (∀ x, satisfaction x → ¬ just x) ∧
      ¬ (∀ x, relief x → ¬ merciful x) :=
  ⟨⟨first _ works.1, second _ works.2⟩,
    fun all => all p (first _ works.1) works.1, fun all => all p (second _ works.2) works.2⟩

end Aquinas.TheKingdomAtBothEndsAndTheGuestAtTheRoyalTable
