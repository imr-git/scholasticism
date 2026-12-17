import Scholasticism.Aquinas.MoralPassivity
import Scholasticism.Aquinas.VitalPowers

namespace Aquinas.PassionAndItsSubject

/-- I–II.22.1 arg. 1 and ad 1, using I.75.5. The faculty receives a form in a universal mode. The major about material subjects holds only for reception involving loss and physical alteration. -/
theorem universal_reception_gives_an_instance_of_passivity_without_material_composition {Form Subject : Type}
    (intellect : Subject)
    (form : Form)
    (composed : Subject → Prop)
    (received individuated universalMode : Subject → Form → Prop)
    (knowing : received intellect form)
    (universal : universalMode intellect form)
    (matter : ∀ x f, composed x → received x f → individuated x f)
    (restriction : ∀ x f, individuated x f → ¬ universalMode x f) :
    (∃ x, ∃ f, received x f ∧ ¬ composed x) ∧ ¬ (∀ x f, received x f → composed x) := by
  have simple := Aquinas.Prima.universal_reception_excludes_material_composition Subject Form intellect form composed received individuated universalMode knowing universal matter restriction
  exact ⟨⟨_, _, knowing, simple⟩, fun claim => simple (claim _ _ knowing)⟩

/-- I–II.22.1 co. Illumination without displacement, health displacing sickness and sickness displacing health test respectively reception, loss and the loss of a fitting condition. -/
theorem light_recovery_and_illness_separate_three_senses_of_being_affected {Change : Type}
    (light recovery illness : Change)
    (receives displaces : Change → Prop)
    (losesFitting gainsFitting : Change → Prop)
    (lightReceived : receives light)
    (noLoss : ¬ displaces light)
    (healing : receives recovery ∧ displaces recovery ∧ gainsFitting recovery)
    (retainsGood : ¬ losesFitting recovery)
    (worse : receives illness ∧ displaces illness ∧ losesFitting illness)
    (implication : ∀ e, losesFitting e → displaces e) :
    (∃ e, receives e ∧ ¬ displaces e) ∧ (∃ e, receives e ∧ displaces e ∧ gainsFitting e ∧ ¬ losesFitting e) ∧ (∃ e, receives e ∧ displaces e ∧ losesFitting e) ∧ ¬ (∀ e, displaces e ↔ losesFitting e) ∧ (∀ e, losesFitting e → displaces e) := by
  exact ⟨⟨_, lightReceived, noLoss⟩, ⟨_, healing.1, healing.2.1, healing.2.2, retainsGood⟩, ⟨_, worse⟩, fun claim => retainsGood ((claim _).mp healing.2.1), implication⟩

/-- I–II.22.1 arg. 2 and ad 2. The recipient of the organic alteration is the composite. Attribution through this subject does not give motion to its soul considered in itself. -/
theorem bodily_motion_belongs_to_the_soul_through_the_living_composite {Episode Subject : Type}
    (episode : Episode)
    (soul animal : Subject)
    (receives loses bodilyChange movesComposite : Episode → Prop)
    (isMotionOf isAttributedTo : Episode → Subject → Prop)
    (reception : receives episode)
    (loss : loses episode)
    (change : ∀ a, receives a → loses a → bodilyChange a)
    (subject : ∀ a, bodilyChange a → movesComposite a)
    (motion : ∀ a, movesComposite a → isMotionOf a animal)
    (participation : ∀ a, isMotionOf a animal → isAttributedTo a soul)
    (perSe : ¬ isMotionOf episode soul) :
    isMotionOf episode animal ∧ isAttributedTo episode soul ∧ animal ≠ soul ∧ ¬ (∀ a, isAttributedTo a soul → isMotionOf a soul) := by
  have pair := Aquinas.MoralPassivity.proper_passion_belongs_to_the_composite receives loses bodilyChange movesComposite episode ⟨reception, loss⟩ change subject
  have moved := motion _ pair.2
  have attributed := participation _ moved
  exact ⟨moved, attributed, fun eq => perSe (eq ▸ moved), fun claim => perSe (claim _ attributed)⟩

/-- I–II.22.1 arg. 3 and ad 3. Grant the maxim about an intensified change for the worse as applying to the subject that undergoes it in itself. The corruptible animal and its incorruptible soul then satisfy different instances. -/
theorem a_worsening_in_the_corruptible_subject_does_not_require_corruption_of_its_soul {Episode Subject : Type}
    (animal soul : Subject)
    (sorrow : Episode)
    (worsensIn attributedTo : Episode → Subject → Prop)
    (corruptible : Subject → Prop)
    (worse : worsensIn sorrow animal)
    (bearer : ∀ e x, worsensIn e x → corruptible x)
    (suffered : attributedTo sorrow soul)
    (enduring : ¬ corruptible soul) :
    corruptible animal ∧ ¬ worsensIn sorrow soul ∧ ¬ (∀ e x, attributedTo e x → corruptible x) := by
  exact ⟨bearer _ _ worse, fun h => enduring (bearer _ _ h), fun claim => enduring (claim _ _ suffered)⟩

/-- I–II.22.1 s.c., Romans 7:5. The verse supplies passions of sins at work in bodily members. Aquinas adds an attribution of the relevant sins to the soul and reads the passions in relation to them. -/
theorem the_members_in_which_a_passion_operates_do_not_exhaust_its_attribution {Member Passion Sin : Type}
    (stirring : Passion)
    (fault : Sin)
    (limb : Member)
    (worksIn : Passion → Member → Prop)
    (ofFault : Passion → Sin → Prop)
    (belongsToSoul : Sin → Prop)
    (ascribed : Passion → Prop)
    (members : worksIn stirring limb)
    (connection : ofFault stirring fault)
    (moralSubject : belongsToSoul fault)
    (reading : ∀ p s, ofFault p s → belongsToSoul s → ascribed p) :
    (∃ p, worksIn p limb ∧ ascribed p) ∧ ¬ (∀ p, worksIn p limb → ¬ ascribed p) := by
  have both := reading _ _ connection moralSubject
  exact ⟨⟨_, members, both⟩, fun excluded => excluded _ members both⟩

/-- I–II.22.1 co. Healing and worsening are both changes in the composite. Aquinas applies their difference in direction to joy and sadness when comparing their claim to the name passion. -/
theorem joy_and_sorrow_can_share_bodily_alteration_while_differing_in_the_direction_of_change {Episode : Type}
    (joy sorrow : Episode)
    (alters gainsFitting losesFitting : Episode → Prop)
    (moreProper : Episode → Episode → Prop)
    (gladness : alters joy ∧ gainsFitting joy)
    (saddening : alters sorrow ∧ losesFitting sorrow)
    (direction : ∀ a b, alters a → losesFitting a → alters b → gainsFitting b → moreProper a b)
    (ordered : ∀ x, ¬ moreProper x x) :
    moreProper sorrow joy ∧ sorrow ≠ joy ∧ ¬ (∀ x y, alters x → alters y → ¬ moreProper x y) := by
  have degree := direction _ _ saddening.1 saddening.2 gladness.1 gladness.2
  exact ⟨degree, fun eq => ordered _ (eq ▸ degree), fun claim => claim _ _ saddening.1 gladness.1 degree⟩

end Aquinas.PassionAndItsSubject
