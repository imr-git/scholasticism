import Scholasticism.Aquinas.IntellectPassionAndSelfMotion

namespace Aquinas.ExteriorSourcesOfVolition

/-- The route records actual explanatory links, including the empty route
    at a starting act. -/
inductive Route (leads : Nat → Nat → Prop) : Nat → Nat → Prop where
  | here (n) : Route leads n n
  | extend {r k n} : Route leads r k → leads k n → Route leads r n

/-- I–II.9.4 co. Rank represents the well-founded order presupposed by the
    argument against an infinite regress of deliberations. A first source
    is found along the actual dependencies of the volition in question. -/
theorem a_well_founded_series_of_deliberations_has_an_externally_moved_ancestor
    (willed external : Nat → Prop) (leads : Nat → Nat → Prop)
    (explanation : ∀ n, willed n →
      external n ∨ ∃ k, k < n ∧ willed k ∧ leads k n) :
    ∀ n, willed n → ∃ r, external r ∧ willed r ∧ Route leads r n := by
  intro n
  refine Nat.strongInductionOn (motive := fun j => willed j → ∃ r, external r ∧ willed r ∧ Route leads r j) n ?_
  intro j earlier act
  rcases explanation j act with first | ⟨k, descent, prior, link⟩
  · exact ⟨j, first, act, .here j⟩
  · obtain ⟨r, first, original, route⟩ := earlier k descent prior
    exact ⟨r, first, original, .extend route link⟩

/-- I–II.9.4 arg. 1 and 3, co., ad 1 and 3. The voluntary requires a proximate interior principle. Earlier self-motion by counsel cannot supply the origin of the first volition. -/
theorem an_intrinsic_proximate_source_can_act_under_an_exterior_first_mover {Act : Type}
    (first : Act)
    (prior : Act → Act → Prop)
    (selfMoved external proximate : Act → Prop)
    (beginning : ∀ x, ¬ prior x first)
    (mediation : ∀ x, selfMoved x → ∃ y, prior y x)
    (alternative : selfMoved first ∨ external first)
    (interior : proximate first) :
    external first ∧ proximate first ∧ ¬ (∀ x, proximate x → ¬ external x) := by
  have outside := Aquinas.MoralMovers.first_volition_needs_an_exterior_mover prior selfMoved external first beginning mediation alternative
  exact ⟨outside, interior, fun h => h _ interior outside⟩

/-- I–II.9.4 arg. 2, s.c. and ad 2. An object can come from outside. Violence additionally requires absence of the recipient’s contribution. Anti-volitional coercion of that very willing would make the same agent will and not will in the same respect. -/
theorem an_exterior_proposal_and_a_voluntary_contribution_exclude_violence_in_the_same_act {Act : Type}
    (a : Act)
    (presentedOutside contributes wills violent contrary : Act → Prop)
    (object : presentedOutside a)
    (own : wills a)
    (participation : ∀ x, wills x → contributes x)
    (violence : ∀ x, violent x → ¬ contributes x)
    (opposite : ∀ x, contrary x → ¬ wills x) :
    presentedOutside a ∧ ¬ violent a ∧ ¬ contrary a ∧ ¬ (∀ x, presentedOutside x → violent x) := by
  have no := fun h => violence _ h (participation _ own)
  exact ⟨object, no, fun h => opposite _ h own, fun h => no (h _ object)⟩

/-- I–II.9.5 arg. 1 and ad 1. Even granting a uniform cause, it must be superior in the relevant order. Adding this premise rules out identifying it with a body. -/
theorem one_uniform_source_for_varied_acts_need_not_be_a_celestial_body {Entity : Type}
    (source star : Entity)
    (uniform superior body : Entity → Prop)
    (one : uniform source)
    (higher : superior source)
    (celestial : body star)
    (limit : ∀ x, body x → ¬ superior x) :
    uniform source ∧ source ≠ star ∧ ¬ (∀ x, uniform x → body x) := by
  have noBody : ¬ body source := fun h => limit _ h higher
  exact ⟨one, fun e => noBody (e ▸ celestial), fun h => noBody (h _ one)⟩

/-- I–II.9.5 arg. 2, s.c., co. and ad 2. In Aquinas’s cosmology, bodily conditions can affect a sensory organ or the sensible object. Cold gives a person a reason to light a fire. The proposed direct bodily cause has a separate condition. -/
theorem bodily_disposition_can_affect_an_option_without_directly_moving_immaterial_will {Entity : Type}
    (star will organ : Entity)
    (body immaterial : Entity → Prop)
    (direct presents : Entity → Entity → Prop)
    (heaven : body star)
    (rational : immaterial will)
    (bound : ∀ x y, body x → direct x y → body y)
    (disjoint : ∀ x, immaterial x → ¬ body x)
    (physical : direct star organ)
    (sensible : presents organ will) :
    (∃ y, direct star y ∧ presents y will) ∧ ¬ direct star will ∧ organ ≠ will := by
  have no := Aquinas.MoralMovers.bodily_causes_cannot_directly_move_will body immaterial direct star will heaven rational bound disjoint
  exact ⟨⟨organ, physical, sensible⟩, no, fun eq => no (eq ▸ physical)⟩

/-- I–II.9.5 arg. 3 and ad 3. A finite interpretation of the objection distinguishes frequent agreement with predictions from an exceptionless determination of choice. It asserts no empirical accuracy for astrology. -/
theorem correct_predictions_on_two_cases_leave_a_third_agent_free_to_resist
    (follows prediction : Nat → Prop)
    (similar : ∀ n, prediction n)
    (first : follows 0)
    (second : follows 1)
    (resists : ¬ follows 2) :
    (prediction 0 ∧ follows 0) ∧ (prediction 1 ∧ follows 1) ∧ (prediction 2 ∧ ¬ follows 2) ∧ ¬ (∀ n, prediction n → follows n) := by
  exact ⟨⟨similar _, first⟩, ⟨similar _, second⟩, ⟨similar _, resists⟩, fun h => resists (h _ (similar _))⟩

/-- I–II.9.6 arg. 1 and 2, s.c., co., ad 1 and 2. The angel can present an intelligible object. Originating voluntary inclination as such requires causality over the rational nature. Philippians 2 supplies the biblical attribution to God. -/
theorem superiority_and_illumination_do_not_make_an_angel_the_origin_of_the_will {Agent : Type}
    (god angel : Agent)
    (movesWithin causesWill createsSoul illuminates superior : Agent → Prop)
    (higher : superior angel)
    (light : illuminates angel)
    (distinct : angel ≠ god)
    (intrinsic : ∀ x, movesWithin x → causesWill x)
    (faculty : ∀ x, causesWill x → createsSoul x)
    (creation : ∀ x, createsSoul x → x = god) :
    superior angel ∧ illuminates angel ∧ ¬ movesWithin angel ∧ ¬ (∀ x, illuminates x → movesWithin x) := by
  have excludes : ¬ movesWithin angel := fun h => distinct (Aquinas.MoralMovers.creator_alone_moves_will_from_within movesWithin causesWill createsSoul god angel intrinsic faculty creation h)
  exact ⟨higher, light, excludes, fun h => excludes (h _ light)⟩

/-- I–II.9.6 co. The second route to the cause of will rests on the universal range of its object. The limitation on particular causes is a distinct metaphysical premise from the creation of the rational soul. -/
theorem a_particular_participated_good_cannot_originate_an_inclination_to_universal_good_on_its_own {Agent : Type}
    (god mover : Agent)
    (particular causesUniversal : Agent → Prop)
    (participated : ∀ x, x ≠ god → particular x)
    (bound : ∀ x, particular x → ¬ causesUniversal x)
    (universal : causesUniversal mover) :
    mover = god ∧ ¬ particular mover := by
  have no : ¬ particular mover := fun h => bound _ h universal
  exact ⟨Classical.byContradiction (fun h => no (participated _ h)), no⟩

/-- I–II.9.6 arg. 3 and ad 3. Genesis affirms goodness in divine causation. Aquinas distinguishes the general motion required for all willing, a person’s specification under apparent goodness, and special divine motion to a determinate good. -/
theorem motion_toward_good_in_general_does_not_make_every_particular_choice_really_good {Good Person : Type}
    (p : Person)
    (g : Good)
    (wills suitable apparent : Person → Good → Prop)
    (real : Good → Prop)
    (generallyMoved : Person → Prop)
    (speciallyMoved : Person → Good → Prop)
    (choice : wills p g)
    (mistaken : ¬ real g)
    (need : ∀ x y, wills x y → generallyMoved x)
    (appetite : ∀ x y, wills x y → suitable x y)
    (judges : ∀ x y, suitable x y → apparent x y)
    (grace : ∀ x y, speciallyMoved x y → real y) :
    generallyMoved p ∧ apparent p g ∧ ¬ speciallyMoved p g ∧ ¬ (∀ x y, generallyMoved x → wills x y → real y) := by
  obtain ⟨seen, wrong⟩ := Aquinas.MoralObjects.apparent_good_as_object wills suitable apparent real p g appetite judges choice mistaken
  have motion := need _ _ choice
  exact ⟨motion, seen, fun h => wrong (grace _ _ h), fun all => wrong (all _ _ motion choice)⟩

/-- I–II.9.5 ad 3. Aquinas records an alternative reading from Augustine
    about a hidden prompting of the forecaster. Successful forecasts alone
    cannot distinguish two causal accounts that agree on those forecasts. -/
theorem agreement_on_the_predictions_does_not_identify_the_source_of_a_prediction
    {Account Forecast : Type} (disposition hidden : Account)
    (reportsTrue : Account → Forecast → Prop) (ascribesPrompt : Account → Prop)
    (sameReports : reportsTrue disposition = reportsTrue hidden)
    (naturalCase : ¬ ascribesPrompt disposition) (alternative : ascribesPrompt hidden) :
    disposition ≠ hidden ∧ ¬ ∃ identify : (Forecast → Prop) → Prop,
      ∀ a, ascribesPrompt a ↔ identify (reportsTrue a) := by
  refine ⟨fun eq => naturalCase (eq ▸ alternative), ?_⟩
  rintro ⟨identify, h⟩
  have hiddenReport := (h hidden).mp alternative
  exact naturalCase ((h disposition).mpr (sameReports ▸ hiddenReport))

end Aquinas.ExteriorSourcesOfVolition
