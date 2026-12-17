import Scholasticism.Lombard.AngelicCreation
import Scholasticism.Lombard.CreativeGoodness

namespace Lombard.CreationAndAngelicTime

/-- II.1 c.3, the paragraph beginning Credamus igitur. Giving a share of
    an undiminished good can benefit a recipient without repairing a lack
    in the giver. Freedom of the gift is Lombard's theological premise. -/
theorem the_free_communication_of_beatitude_can_leave_the_giver_undiminished {S G : Type}
    (before after : S) (good : S → G) (participates : S → Prop)
    (constantGood : good before = good after) (gift : participates after) (noShareYet : ¬ participates before) :
    good before = good after ∧ participates after ∧ ¬ (∀ s t, good s = good t → (participates s ↔ participates t)) :=
  ⟨constantGood, gift, fun covariance => noShareYet ((covariance before after constantGood).mpr gift)⟩

/-- II.1 c.4. Understanding the supreme good makes possible the love
    through which it is possessed and enjoyed. Each further step is given
    for the ordered exercise envisaged by Lombard, not all intellectual acts. -/
theorem rational_enjoyment_requires_understanding_and_can_be_reached_through_ordered_love {P : Type}
    (understands loves possesses enjoys : P → Prop) (ordered : P → Prop)
    (necessary : ∀ p, enjoys p → understands p) (love : ∀ p, ordered p → understands p → loves p)
    (possession : ∀ p, ordered p → loves p → possesses p) (fruition : ∀ p, ordered p → possesses p → enjoys p) :
    ∀ p, ordered p → (enjoys p ↔ understands p) :=
  fun p hp => ⟨necessary p, fun hu => fruition p hp (possession p hp (love p hp hu))⟩

/-- II.1 c.4. What goes to the use of a servant can be called the
    servant's while dominion belongs to the master. This distinguishes
    the ministry of the angels from human ownership of them. -/
theorem ministry_for_another_need_not_confer_dominion_on_the_beneficiary {E : Type}
    (lord servant thing : E) (benefits owns : E → E → Prop)
    (distinct : lord ≠ servant) (use : benefits thing servant) (title : owns lord thing)
    (exclusive : ∀ a b x, owns a x → owns b x → a = b) :
    benefits thing servant ∧ ¬ owns servant thing :=
  ⟨use, fun h => distinct (exclusive lord servant thing title h)⟩

/-- II.1 c.4 §3. Lombard cites Augustine on our existing because God is
    good and on our goodness insofar as we exist. The restricted conclusion
    does not make every deed of an existing creature good. -/
theorem created_goodness_insofar_as_one_exists_leaves_open_a_defect_in_conduct {E : Type}
    (p : E) (created existsAs goodAsBeing goodInConduct : E → Prop)
    (creature : created p) (gift : ∀ x, created x → existsAs x)
    (augustine : ∀ x, existsAs x → goodAsBeing x) (fault : ¬ goodInConduct p) :
    goodAsBeing p ∧ ¬ (∀ x, goodAsBeing x → goodInConduct x) := by
  have ontic := augustine p (gift p creature)
  exact ⟨ontic, fun all => fault (all p ontic)⟩

/-- II.2 c.2. If time and both orders of creatures begin together, no
    temporal interval precedes them in which the Lord of time awaited his
    domain. Lordship at that first time is an additional stated premise. -/
theorem being_lord_when_time_begins_entails_no_preceding_time_without_lordship {T : Type}
    (first angel matter : T) (earlier : T → T → Prop) (lordOfTime : T → Prop)
    (initial : ∀ t, ¬ earlier t first) (spirit : angel = first) (body : matter = first)
    (augustine : lordOfTime first) :
    lordOfTime angel ∧ ¬ ∃ t, earlier t matter ∧ ¬ lordOfTime t := by
  obtain ⟨_, noEarlier⟩ := Lombard.angel_and_matter_have_no_precreation_interval first angel matter earlier initial spirit body
  exact ⟨spirit ▸ augustine, fun ⟨t, h, _⟩ => (noEarlier t).2 h⟩

/-- II.2 c.3. Lombard considers Jerome as reporting another's opinion.
    A report of a proposition and the reporter's endorsement of it can
    be separated without denying that the words were uttered. -/
theorem transmitting_an_opinion_does_not_entail_the_transmitters_assent :
    ∃ (reports endorses : Bool → Unit → Prop), reports false () ∧ endorses true () ∧ ¬ endorses false () :=
  ⟨fun _ _ => True, fun p _ => p = true, True.intro, rfl, Bool.noConfusion⟩

/-- II.2 c.4. Read the initial heaven as present at the first stage and
    the firmament as made at the second. The two names cannot pick out a
    single object with a single first instant. -/
theorem the_heaven_at_the_beginning_is_distinct_from_the_second_day_firmament {E T : Type}
    (first second : T) (empyrean firmament : E) (begins : E → T)
    (different : first ≠ second) (opening : begins empyrean = first) (dayTwo : begins firmament = second) :
    empyrean ≠ firmament :=
  fun eq => different (opening.symm.trans ((congrArg begins eq).trans dayTwo))

/-- II.2 c.4. Bede identifies the morning stars and sons of God in Job
    as angels. On that interpretation the praise is evidence of a living
    spiritual witness at the foundation, independently of the luminaires. -/
theorem the_praise_in_job_requires_an_angelic_witness_at_the_foundation {E T : Type}
    (foundation : T) (morningStar angel : E → Prop) (praises existsAt : E → T → Prop)
    (job : ∃ x, morningStar x ∧ praises x foundation) (bede : ∀ x, morningStar x → angel x)
    (witness : ∀ x t, praises x t → existsAt x t) : ∃ x, angel x ∧ existsAt x foundation := by
  obtain ⟨x, star, praise⟩ := job
  exact ⟨x, bede x star, witness x foundation praise⟩

/-- II.2 c.4. The fall reported in Luke entails prior presence for the
    one who falls. The universal initial habitation of the angels needs
    the further testimony concerning their common creation. -/
theorem one_angel_falling_from_heaven_does_not_prove_every_angel_previously_dwelt_there :
    ∃ (falls wasThere : Bool → Prop), falls true ∧ (∀ x, falls x → wasThere x) ∧
      (∃ x, wasThere x) ∧ ¬ (∀ x, wasThere x) := by
  refine ⟨fun x => x = true, fun x => x = true, rfl, fun _ h => h, ⟨true, rfl⟩, ?_⟩
  intro all
  exact Bool.noConfusion (all false)

/-- II.2 c.1 §2. Taking both firsts as strict temporal priority would
    require wisdom to precede heaven and earth, while Genesis on that
    reading rules out anything created before them. -/
theorem two_exclusive_temporal_readings_of_first_conflict {E : Type}
    (angel heavenEarth : E) (created : E → Prop) (earlier : E → E → Prop)
    (wisdomCreated : created angel) (worldCreated : created heavenEarth) (distinct : heavenEarth ≠ angel)
    (sirachTemporal : ∀ x, created x → x ≠ angel → earlier angel x) :
    ¬ (∀ x, created x → ¬ earlier x heavenEarth) :=
  fun genesisTemporal => genesisTemporal angel wisdomCreated (sirachTemporal heavenEarth worldCreated distinct)

end Lombard.CreationAndAngelicTime
