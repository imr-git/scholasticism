import Scholasticism.Aquinas.SupplementDegreesOfPastoralGovernment

namespace Aquinas.Supplement

/-- ST Suppl. 40.7. Does a stronger duty inherit its sign? (objection 1). -/
theorem an_entirely_continent_ministry_would_inherit_the_earlier_garment_if_stronger_obligations_preserved_every_outward_sign
    (E F : Type)
    (old newRite : E)
    (garment : F)
    (stronger : E → E → Prop)
    (uses : E → F → Prop)
    (discipline : stronger newRite old)
    (earlierSign : uses old garment)
    (transfer : ∀ x y g, stronger x y → uses y g → uses x g)
    : uses newRite garment := transfer newRite old garment discipline earlierSign

/-- ST Suppl. 40.7. The dignity assigned to headwear (objection 2). -/
theorem transfer_of_the_mitre_requires_identifying_the_earlier_headwear_as_a_mark_of_priestly_dignity
    (E F : Type)
    (former present : E)
    (cap : F)
    (higher : E → E → Prop)
    (dignitySign : F → E → Prop)
    (higherPriesthood : higher present former)
    (oldReading : dignitySign cap former)
    (transfer : ∀ gar x y, dignitySign gar y → higher x y → dignitySign gar x)
    : dignitySign cap present := transfer cap present former oldReading higherPriesthood

/-- ST Suppl. 40.7. Closeness of rank and shared dress (objection 3). -/
theorem proximity_transfers_the_lower_ministers_garments_only_on_a_rule_about_the_source_of_their_use
    (E F : Type)
    (bishop priest : E)
    (tunic dalmatic : F)
    (closerToMinisters : E → E → Prop)
    (wears : E → F → Prop)
    (proximity : closerToMinisters priest bishop)
    (customary : wears bishop tunic ∧ wears bishop dalmatic)
    (transfer : ∀ x y g, closerToMinisters x y → wears y g → wears x g)
    : wears priest tunic ∧ wears priest dalmatic := ⟨transfer priest bishop tunic proximity customary.1, transfer priest bishop dalmatic proximity customary.2⟩

/-- ST Suppl. 40.7. The shoulder piece in Bede’s reading (objection 4). -/
theorem the_gospel_burden_would_require_the_earlier_shoulder_piece_if_no_other_sign_bore_its_meaning
    (E F : Type)
    (bishop : E)
    (shoulderPiece : F)
    (bearsGospel : E → Prop)
    (wears : E → F → Prop)
    (commission : bearsGospel bishop)
    (uniqueSign : ∀ x, bearsGospel x → wears x shoulderPiece)
    : wears bishop shoulderPiece := uniqueSign bishop commission

/-- ST Suppl. 40.7. Doctrine and truth (objection 5). -/
theorem the_breastpiece_argument_depends_on_transferring_a_sign_of_truth_with_its_increased_manifestation
    (E F : Type)
    (earlier laterLaw : E)
    (breastpiece : F)
    (manifestsMore : E → E → Prop)
    (properSign : F → E → Prop)
    (gospel : manifestsMore laterLaw earlier)
    (inscription : properSign breastpiece earlier)
    (transfer : ∀ x y s, manifestsMore x y → properSign s y → properSign s x)
    : properSign breastpiece laterLaw := transfer laterLaw earlier breastpiece gospel inscription

/-- ST Suppl. 40.7. The golden plate and the divine name (objection 6). -/
theorem the_divine_name_plate_has_a_claim_to_transfer_on_a_rule_preserving_the_highest_ranked_emblem
    (E : Type)
    (goldenPlate : E)
    (rank : E → Nat)
    (transferred : E → Prop)
    (highest : ∀ x, rank x ≤ rank goldenPlate)
    (preservation : ∀ x, (∀ y, rank y ≤ rank x) → transferred x)
    : transferred goldenPlate := preservation goldenPlate highest

/-- ST Suppl. 40.7. Equality in kind (objection 7). -/
theorem equality_in_kind_would_exclude_an_archiepiscopal_distinction_if_all_symbols_depended_only_on_kind
    (E F : Type)
    (bishop archbishop : E)
    (pallium : F)
    (sameKind : E → E → Prop)
    (wears : E → F → Prop)
    (equality : sameKind bishop archbishop)
    (ordinary : ¬ wears bishop pallium)
    (signRule : ∀ x y g, sameKind x y → (wears x g ↔ wears y g))
    : ¬ wears archbishop pallium := fun h => ordinary ((signRule bishop archbishop pallium equality).mpr h)

/-- ST Suppl. 40.7. A sign absent from the highest office (objection 8). -/
theorem the_absence_of_the_staff_at_the_highest_office_excludes_its_lower_use_only_if_the_highest_office_uses_every_lower_sign
    (E F : Type)
    (pope bishop : E)
    (staff : F)
    (superior : E → E → Prop)
    (bears : E → F → Prop)
    (plenitude : superior pope bishop)
    (absence : ¬ bears pope staff)
    (upward : ∀ x y g, superior x y → bears y g → bears x g)
    : ¬ bears bishop staff := fun h => absence (upward pope bishop staff plenitude h)

inductive EpiscopalGarmentSign where
  | stockings | sandals | succinctory | tunic | dalmatic | gloves | mitre | staff | ring
  deriving DecidableEq

inductive EpiscopalGarmentMeaning where
  | uprightSteps | detachmentFromEarthlyThings | loveOfProbity | perseverance | generosityInMercy | cautionInAction | knowledgeOfBothTestaments | pastoralCare | faithOfTheEcclesialSpouse
  deriving DecidableEq

def episcopalGarmentReading : EpiscopalGarmentSign → EpiscopalGarmentMeaning
  | .stockings => .uprightSteps
  | .sandals => .detachmentFromEarthlyThings
  | .succinctory => .loveOfProbity
  | .tunic => .perseverance
  | .dalmatic => .generosityInMercy
  | .gloves => .cautionInAction
  | .mitre => .knowledgeOfBothTestaments
  | .staff => .pastoralCare
  | .ring => .faithOfTheEcclesialSpouse

def episcopalGarmentReadingInverse : EpiscopalGarmentMeaning → EpiscopalGarmentSign
  | .uprightSteps => .stockings
  | .detachmentFromEarthlyThings => .sandals
  | .loveOfProbity => .succinctory
  | .perseverance => .tunic
  | .generosityInMercy => .dalmatic
  | .cautionInAction => .gloves
  | .knowledgeOfBothTestaments => .mitre
  | .pastoralCare => .staff
  | .faithOfTheEcclesialSpouse => .ring

/-- ST Suppl. 40.7. Nine ornaments interpreted by nine dispositions. -/
theorem the_nine_episcopal_ornaments_and_their_symbolic_readings_recover_one_another_in_the_second_enumeration (sign : EpiscopalGarmentSign) (meaning : EpiscopalGarmentMeaning) :
    episcopalGarmentReadingInverse (episcopalGarmentReading sign) = sign ∧ episcopalGarmentReading (episcopalGarmentReadingInverse meaning) = meaning := by
  exact ⟨by cases sign <;> rfl, by cases meaning <;> rfl⟩

/- The first explanation says that bishops can do nine things beyond priests. The Leonine Supplement lists ordination of clerics, blessing of virgins, dedication of churches, deposition of clerics, celebration of synods, preparation of chrism, and consecration of vestments and vessels. The Dominican English also lists consecrating bishops and imposing hands. Aquinas’s earlier commentary adds confirmation after preparation of chrism. The lists therefore do not establish a common item-by-item correspondence to the nine ornaments. -/

/-- ST Suppl. 40.7. Common and particular signs. -/
theorem different_requirements_for_common_and_specialized_duties_explain_common_and_specialized_signs
    (E F G : Type)
    (minister subdeacon deacon priest : E)
    (purity teaching distributing consecrating : F)
    (alb tunic dalmatic chasuble : G)
    (required : E → F → Prop)
    (signifies : G → F → Prop)
    (fitting : E → G → Prop)
    (universal : ∀ x, required x purity)
    (tasks : required subdeacon teaching ∧ required deacon distributing ∧ required priest consecrating)
    (signs : signifies alb purity ∧ signifies tunic teaching ∧ signifies dalmatic distributing ∧ signifies chasuble consecrating)
    (interpretation : ∀ x t g, required x t → signifies g t → fitting x g)
    : fitting minister alb ∧ fitting subdeacon tunic ∧ fitting deacon dalmatic ∧ fitting priest chasuble := ⟨interpretation minister purity alb (universal minister) signs.1, interpretation subdeacon teaching tunic tasks.1 signs.2.1, interpretation deacon distributing dalmatic tasks.2.1 signs.2.2.1, interpretation priest consecrating chasuble tasks.2.2 signs.2.2.2⟩

/-- ST Suppl. 40.7. What the sacrificial undergarments marked (reply 1). -/
theorem a_sign_marking_a_temporary_restriction_need_not_mark_a_continuous_obligation
    (E F : Type)
    (oldPriest newMinister : E)
    (service otherTime : F)
    (bound : E → F → Prop)
    (earlier : bound oldPriest service ∧ ¬ bound oldPriest otherTime)
    (continuous : ∀ t, bound newMinister t)
    : ¬ ((bound oldPriest service ∧ ¬ bound oldPriest otherTime) ↔ (bound newMinister service ∧ ¬ bound newMinister otherTime)) := fun h => ((h.mp earlier).2) (continuous otherTime)

/-- ST Suppl. 40.7. The cap and the distinctive turban (reply 2). -/
theorem shared_headwear_cannot_make_every_wearer_a_high_priest_when_the_distinctive_turban_is_reserved
    (E : Type)
    (ordinary highPriest : E)
    (wearsCap wearsDistinctiveTurban : E → Prop)
    (usual : wearsCap ordinary)
    (reservedMark : wearsDistinctiveTurban highPriest ∧ ¬ wearsDistinctiveTurban ordinary)
    : (∃ x, wearsCap x ∧ ¬ wearsDistinctiveTurban x) ∧ (∃ x, wearsDistinctiveTurban x) := ⟨⟨ordinary, usual, reservedMark.2⟩, ⟨highPriest, reservedMark.1⟩⟩

/-- ST Suppl. 40.7. Source of the lower powers (reply 3). -/
theorem being_the_source_of_minor_orders_distinguishes_bishops_from_priests_even_where_the_priest_is_closer_in_rank
    (E F : Type)
    (bishop priest : E)
    (lowerOrder : F)
    (confers : E → F → Prop)
    (closerToLower : E → E → Prop)
    (proximity : closerToLower priest bishop)
    (episcopalSource : confers bishop lowerOrder)
    (ordinaryPriest : ¬ confers priest lowerOrder)
    : ¬ (∀ x y g, closerToLower x y → confers y g → confers x g) := fun h => ordinaryPriest (h priest bishop lowerOrder proximity episcopalSource)

/-- ST Suppl. 40.7. The stole as successor sign (reply 4). -/
theorem the_shoulder_piece_and_stole_can_represent_one_burden_without_being_one_garment
    (E F : Type)
    (shoulderPiece stole : E)
    (gospelBurden : F)
    (signifies : E → F → Prop)
    (oldSign : signifies shoulderPiece gospelBurden)
    (replacement : ∀ t, signifies shoulderPiece t → signifies stole t)
    (distinction : shoulderPiece ≠ stole)
    : ∃ x y, x ≠ y ∧ signifies x gospelBurden ∧ signifies y gospelBurden := ⟨shoulderPiece, stole, distinction, oldSign, replacement gospelBurden oldSign⟩

/-- ST Suppl. 40.7. The pallium and the breastpiece (reply 5). -/
theorem the_old_breastpiece_can_receive_a_new_ritual_counterpart_without_preserving_its_material
    (E F : Type)
    (breastpiece pallium : E)
    (oldRite newRite : F)
    (serves : E → F → Prop)
    (succeeds : E → E → Prop)
    (earlier : serves breastpiece oldRite)
    (correspondence : succeeds pallium breastpiece)
    (transfer : ∀ x y, succeeds x y → serves y oldRite → serves x newRite)
    : serves pallium newRite := transfer pallium breastpiece correspondence earlier

inductive PontificalCorrespondenceSign where
  | goldenPlate | undergarments | linenGarment | girdle | longRobe | ephod | breastpiece | highPriestlyTurban
  deriving DecidableEq

inductive PontificalCorrespondenceMeaning where
  | cross | sandals | alb | cincture | tunic | amice | pallium | mitre
  deriving DecidableEq

def pontificalSuccessor : PontificalCorrespondenceSign → PontificalCorrespondenceMeaning
  | .goldenPlate => .cross
  | .undergarments => .sandals
  | .linenGarment => .alb
  | .girdle => .cincture
  | .longRobe => .tunic
  | .ephod => .amice
  | .breastpiece => .pallium
  | .highPriestlyTurban => .mitre

def pontificalSuccessorInverse : PontificalCorrespondenceMeaning → PontificalCorrespondenceSign
  | .cross => .goldenPlate
  | .sandals => .undergarments
  | .alb => .linenGarment
  | .cincture => .girdle
  | .tunic => .longRobe
  | .amice => .ephod
  | .pallium => .breastpiece
  | .mitre => .highPriestlyTurban

/-- ST Suppl. 40.7. The eight correspondences in Innocent’s reading. -/
theorem the_eight_ritual_correspondences_attributed_to_innocent_are_reversible_within_the_sixth_reply (sign : PontificalCorrespondenceSign) (meaning : PontificalCorrespondenceMeaning) :
    pontificalSuccessorInverse (pontificalSuccessor sign) = sign ∧ pontificalSuccessor (pontificalSuccessorInverse meaning) = meaning := by
  exact ⟨by cases sign <;> rfl, by cases meaning <;> rfl⟩

/-- ST Suppl. 40.7. What the encircling pallium signifies (reply 7). -/
theorem a_strictly_wider_jurisdiction_gives_a_subject_distinguishing_two_offices_of_the_same_kind
    (E F : Type)
    (bishop archbishop : E)
    (additionalSubject : F)
    (sameKind : E → E → Prop)
    (governs : E → F → Prop)
    (oneKind : sameKind bishop archbishop)
    (inclusion : ∀ t, governs bishop t → governs archbishop t)
    (witness : governs archbishop additionalSubject ∧ ¬ governs bishop additionalSubject)
    : sameKind bishop archbishop ∧ (∀ t, governs bishop t → governs archbishop t) ∧ ¬ (∀ t, governs archbishop t → governs bishop t) := ⟨oneKind, inclusion, fun h => witness.2 (h additionalSubject witness.1)⟩

/-- ST Suppl. 40.7. Two explanations of the Roman practice (reply 8). -/
theorem the_trier_exception_and_an_alternative_symbolic_explanation_each_undercut_the_objection_from_the_pope
    (E F : Type)
    (trier elsewhere : E)
    (pope bishop : F)
    (carriesThere : F → E → Prop)
    (limited : F → Prop)
    (reportedCustom : carriesThere pope trier ∧ ¬ carriesThere pope elsewhere)
    (jurisdictions : ¬ limited pope ∧ limited bishop)
    : ¬ (∀ p, ¬ carriesThere pope p) ∧ ¬ (∀ x y, limited x ↔ limited y) := ⟨fun h => h trier reportedCustom.1, fun h => jurisdictions.1 ((h pope bishop).mpr jurisdictions.2)⟩

end Aquinas.Supplement
