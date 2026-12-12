theory Aquinas_SupplementPastoralDressAndSigns
  imports Aquinas_SupplementDegreesOfPastoralGovernment
begin

lemma an_entirely_continent_ministry_would_inherit_the_earlier_garment_if_stronger_obligations_preserved_every_outward_sign:
  fixes old newRite :: "'e"
    and garment :: "'f"
    and stronger :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and uses :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "stronger newRite old"
      "uses old garment"
      "(\<forall> x y g. stronger x y \<longrightarrow> uses y g \<longrightarrow> uses x g)"
  shows "uses newRite garment"
  using assms by blast

lemma transfer_of_the_mitre_requires_identifying_the_earlier_headwear_as_a_mark_of_priestly_dignity:
  fixes former present :: "'e"
    and cap :: "'f"
    and higher :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and dignitySign :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "higher present former"
      "dignitySign cap former"
      "(\<forall> gar x y. dignitySign gar y \<longrightarrow> higher x y \<longrightarrow> dignitySign gar x)"
  shows "dignitySign cap present"
  using assms by blast

lemma proximity_transfers_the_lower_ministers_garments_only_on_a_rule_about_the_source_of_their_use:
  fixes bishop priest :: "'e"
    and tunic dalmatic :: "'f"
    and closerToMinisters :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and wears :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "closerToMinisters priest bishop"
      "wears bishop tunic \<and> wears bishop dalmatic"
      "(\<forall> x y g. closerToMinisters x y \<longrightarrow> wears y g \<longrightarrow> wears x g)"
  shows "wears priest tunic \<and> wears priest dalmatic"
  using assms by blast

lemma the_gospel_burden_would_require_the_earlier_shoulder_piece_if_no_other_sign_bore_its_meaning:
  fixes bishop :: "'e"
    and shoulderPiece :: "'f"
    and bearsGospel :: "'e \<Rightarrow> bool"
    and wears :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "bearsGospel bishop"
      "(\<forall> x. bearsGospel x \<longrightarrow> wears x shoulderPiece)"
  shows "wears bishop shoulderPiece"
  using assms by blast

lemma the_breastpiece_argument_depends_on_transferring_a_sign_of_truth_with_its_increased_manifestation:
  fixes earlier laterLaw :: "'e"
    and breastpiece :: "'f"
    and manifestsMore :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and properSign :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "manifestsMore laterLaw earlier"
      "properSign breastpiece earlier"
      "(\<forall> x y s. manifestsMore x y \<longrightarrow> properSign s y \<longrightarrow> properSign s x)"
  shows "properSign breastpiece laterLaw"
  using assms by blast

lemma the_divine_name_plate_has_a_claim_to_transfer_on_a_rule_preserving_the_highest_ranked_emblem:
  fixes goldenPlate :: "'e"
    and rank :: "'e \<Rightarrow> nat"
    and transferred :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. rank x \<le> rank goldenPlate)"
      "(\<forall> x. ((\<forall> y. rank y \<le> rank x)) \<longrightarrow> transferred x)"
  shows "transferred goldenPlate"
  using assms by blast

lemma equality_in_kind_would_exclude_an_archiepiscopal_distinction_if_all_symbols_depended_only_on_kind:
  fixes bishop archbishop :: "'e"
    and pallium :: "'f"
    and sameKind :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and wears :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "sameKind bishop archbishop"
      "\<not> wears bishop pallium"
      "(\<forall> x y g. sameKind x y \<longrightarrow> (wears x g \<longleftrightarrow> wears y g))"
  shows "\<not> wears archbishop pallium"
  using assms by blast

lemma the_absence_of_the_staff_at_the_highest_office_excludes_its_lower_use_only_if_the_highest_office_uses_every_lower_sign:
  fixes pope bishop :: "'e"
    and staff :: "'f"
    and superior :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and bears :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "superior pope bishop"
      "\<not> bears pope staff"
      "(\<forall> x y g. superior x y \<longrightarrow> bears y g \<longrightarrow> bears x g)"
  shows "\<not> bears bishop staff"
  using assms by blast

datatype episcopalgarment_sign = EpiscopalGarmentStockings | EpiscopalGarmentSandals | EpiscopalGarmentSuccinctory | EpiscopalGarmentTunic | EpiscopalGarmentDalmatic | EpiscopalGarmentGloves | EpiscopalGarmentMitre | EpiscopalGarmentStaff | EpiscopalGarmentRing
datatype episcopalgarment_meaning = EpiscopalGarmentUprightSteps | EpiscopalGarmentDetachmentFromEarthlyThings | EpiscopalGarmentLoveOfProbity | EpiscopalGarmentPerseverance | EpiscopalGarmentGenerosityInMercy | EpiscopalGarmentCautionInAction | EpiscopalGarmentKnowledgeOfBothTestaments | EpiscopalGarmentPastoralCare | EpiscopalGarmentFaithOfTheEcclesialSpouse

fun episcopalgarmentreading :: "episcopalgarment_sign \<Rightarrow> episcopalgarment_meaning" where
  "episcopalgarmentreading EpiscopalGarmentStockings = EpiscopalGarmentUprightSteps" |
  "episcopalgarmentreading EpiscopalGarmentSandals = EpiscopalGarmentDetachmentFromEarthlyThings" |
  "episcopalgarmentreading EpiscopalGarmentSuccinctory = EpiscopalGarmentLoveOfProbity" |
  "episcopalgarmentreading EpiscopalGarmentTunic = EpiscopalGarmentPerseverance" |
  "episcopalgarmentreading EpiscopalGarmentDalmatic = EpiscopalGarmentGenerosityInMercy" |
  "episcopalgarmentreading EpiscopalGarmentGloves = EpiscopalGarmentCautionInAction" |
  "episcopalgarmentreading EpiscopalGarmentMitre = EpiscopalGarmentKnowledgeOfBothTestaments" |
  "episcopalgarmentreading EpiscopalGarmentStaff = EpiscopalGarmentPastoralCare" |
  "episcopalgarmentreading EpiscopalGarmentRing = EpiscopalGarmentFaithOfTheEcclesialSpouse"
fun episcopalgarmentreading_inverse :: "episcopalgarment_meaning \<Rightarrow> episcopalgarment_sign" where
  "episcopalgarmentreading_inverse EpiscopalGarmentUprightSteps = EpiscopalGarmentStockings" |
  "episcopalgarmentreading_inverse EpiscopalGarmentDetachmentFromEarthlyThings = EpiscopalGarmentSandals" |
  "episcopalgarmentreading_inverse EpiscopalGarmentLoveOfProbity = EpiscopalGarmentSuccinctory" |
  "episcopalgarmentreading_inverse EpiscopalGarmentPerseverance = EpiscopalGarmentTunic" |
  "episcopalgarmentreading_inverse EpiscopalGarmentGenerosityInMercy = EpiscopalGarmentDalmatic" |
  "episcopalgarmentreading_inverse EpiscopalGarmentCautionInAction = EpiscopalGarmentGloves" |
  "episcopalgarmentreading_inverse EpiscopalGarmentKnowledgeOfBothTestaments = EpiscopalGarmentMitre" |
  "episcopalgarmentreading_inverse EpiscopalGarmentPastoralCare = EpiscopalGarmentStaff" |
  "episcopalgarmentreading_inverse EpiscopalGarmentFaithOfTheEcclesialSpouse = EpiscopalGarmentRing"

lemma the_nine_episcopal_ornaments_and_their_symbolic_readings_recover_one_another_in_the_second_enumeration:
  "episcopalgarmentreading_inverse (episcopalgarmentreading sign) = sign \<and> episcopalgarmentreading (episcopalgarmentreading_inverse meaning) = meaning"
  by (cases sign; cases meaning) simp_all

(* The first explanation says that bishops can do nine things beyond priests. The Leonine Supplement lists ordination of clerics, blessing of virgins, dedication of churches, deposition of clerics, celebration of synods, preparation of chrism, and consecration of vestments and vessels. The Dominican English also lists consecrating bishops and imposing hands. Aquinas’s earlier commentary adds confirmation after preparation of chrism. The lists therefore do not establish a common item-by-item correspondence to the nine ornaments. *)

lemma different_requirements_for_common_and_specialized_duties_explain_common_and_specialized_signs:
  fixes minister subdeacon deacon priest :: "'e"
    and purity teaching distributing consecrating :: "'f"
    and alb tunic dalmatic chasuble :: "'g"
    and required :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and signifies :: "'g \<Rightarrow> 'f \<Rightarrow> bool"
    and fitting :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "(\<forall> x. required x purity)"
      "required subdeacon teaching \<and> required deacon distributing \<and> required priest consecrating"
      "signifies alb purity \<and> signifies tunic teaching \<and> signifies dalmatic distributing \<and> signifies chasuble consecrating"
      "(\<forall> x t g. required x t \<longrightarrow> signifies g t \<longrightarrow> fitting x g)"
  shows "fitting minister alb \<and> fitting subdeacon tunic \<and> fitting deacon dalmatic \<and> fitting priest chasuble"
  using assms by blast

lemma a_sign_marking_a_temporary_restriction_need_not_mark_a_continuous_obligation:
  fixes oldPriest newMinister :: "'e"
    and service otherTime :: "'f"
    and bound :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "bound oldPriest service \<and> \<not> bound oldPriest otherTime"
      "(\<forall> t. bound newMinister t)"
  shows "\<not> ((bound oldPriest service \<and> \<not> bound oldPriest otherTime) \<longleftrightarrow> (bound newMinister service \<and> \<not> bound newMinister otherTime))"
  using assms by blast

lemma shared_headwear_cannot_make_every_wearer_a_high_priest_when_the_distinctive_turban_is_reserved:
  fixes ordinary highPriest :: "'e"
    and wearsCap wearsDistinctiveTurban :: "'e \<Rightarrow> bool"
  assumes "wearsCap ordinary"
      "wearsDistinctiveTurban highPriest \<and> \<not> wearsDistinctiveTurban ordinary"
  shows "((\<exists> x. wearsCap x \<and> \<not> wearsDistinctiveTurban x)) \<and> ((\<exists> x. wearsDistinctiveTurban x))"
  using assms by blast

lemma being_the_source_of_minor_orders_distinguishes_bishops_from_priests_even_where_the_priest_is_closer_in_rank:
  fixes bishop priest :: "'e"
    and lowerOrder :: "'f"
    and confers :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and closerToLower :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "closerToLower priest bishop"
      "confers bishop lowerOrder"
      "\<not> confers priest lowerOrder"
  shows "\<not> ((\<forall> x y g. closerToLower x y \<longrightarrow> confers y g \<longrightarrow> confers x g))"
  using assms by blast

lemma the_shoulder_piece_and_stole_can_represent_one_burden_without_being_one_garment:
  fixes shoulderPiece stole :: "'e"
    and gospelBurden :: "'f"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "signifies shoulderPiece gospelBurden"
      "(\<forall> t. signifies shoulderPiece t \<longrightarrow> signifies stole t)"
      "shoulderPiece \<noteq> stole"
  shows "(\<exists> x y. x \<noteq> y \<and> signifies x gospelBurden \<and> signifies y gospelBurden)"
  using assms by blast

lemma the_old_breastpiece_can_receive_a_new_ritual_counterpart_without_preserving_its_material:
  fixes breastpiece pallium :: "'e"
    and oldRite newRite :: "'f"
    and serves :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and succeeds :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "serves breastpiece oldRite"
      "succeeds pallium breastpiece"
      "(\<forall> x y. succeeds x y \<longrightarrow> serves y oldRite \<longrightarrow> serves x newRite)"
  shows "serves pallium newRite"
  using assms by blast

datatype pontificalcorrespondence_sign = PontificalCorrespondenceGoldenPlate | PontificalCorrespondenceUndergarments | PontificalCorrespondenceLinenGarment | PontificalCorrespondenceGirdle | PontificalCorrespondenceLongRobe | PontificalCorrespondenceEphod | PontificalCorrespondenceBreastpiece | PontificalCorrespondenceHighPriestlyTurban
datatype pontificalcorrespondence_meaning = PontificalCorrespondenceCross | PontificalCorrespondenceSandals | PontificalCorrespondenceAlb | PontificalCorrespondenceCincture | PontificalCorrespondenceTunic | PontificalCorrespondenceAmice | PontificalCorrespondencePallium | PontificalCorrespondenceMitre

fun pontificalsuccessor :: "pontificalcorrespondence_sign \<Rightarrow> pontificalcorrespondence_meaning" where
  "pontificalsuccessor PontificalCorrespondenceGoldenPlate = PontificalCorrespondenceCross" |
  "pontificalsuccessor PontificalCorrespondenceUndergarments = PontificalCorrespondenceSandals" |
  "pontificalsuccessor PontificalCorrespondenceLinenGarment = PontificalCorrespondenceAlb" |
  "pontificalsuccessor PontificalCorrespondenceGirdle = PontificalCorrespondenceCincture" |
  "pontificalsuccessor PontificalCorrespondenceLongRobe = PontificalCorrespondenceTunic" |
  "pontificalsuccessor PontificalCorrespondenceEphod = PontificalCorrespondenceAmice" |
  "pontificalsuccessor PontificalCorrespondenceBreastpiece = PontificalCorrespondencePallium" |
  "pontificalsuccessor PontificalCorrespondenceHighPriestlyTurban = PontificalCorrespondenceMitre"
fun pontificalsuccessor_inverse :: "pontificalcorrespondence_meaning \<Rightarrow> pontificalcorrespondence_sign" where
  "pontificalsuccessor_inverse PontificalCorrespondenceCross = PontificalCorrespondenceGoldenPlate" |
  "pontificalsuccessor_inverse PontificalCorrespondenceSandals = PontificalCorrespondenceUndergarments" |
  "pontificalsuccessor_inverse PontificalCorrespondenceAlb = PontificalCorrespondenceLinenGarment" |
  "pontificalsuccessor_inverse PontificalCorrespondenceCincture = PontificalCorrespondenceGirdle" |
  "pontificalsuccessor_inverse PontificalCorrespondenceTunic = PontificalCorrespondenceLongRobe" |
  "pontificalsuccessor_inverse PontificalCorrespondenceAmice = PontificalCorrespondenceEphod" |
  "pontificalsuccessor_inverse PontificalCorrespondencePallium = PontificalCorrespondenceBreastpiece" |
  "pontificalsuccessor_inverse PontificalCorrespondenceMitre = PontificalCorrespondenceHighPriestlyTurban"

lemma the_eight_ritual_correspondences_attributed_to_innocent_are_reversible_within_the_sixth_reply:
  "pontificalsuccessor_inverse (pontificalsuccessor sign) = sign \<and> pontificalsuccessor (pontificalsuccessor_inverse meaning) = meaning"
  by (cases sign; cases meaning) simp_all

lemma a_strictly_wider_jurisdiction_gives_a_subject_distinguishing_two_offices_of_the_same_kind:
  fixes bishop archbishop :: "'e"
    and additionalSubject :: "'f"
    and sameKind :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and governs :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "sameKind bishop archbishop"
      "(\<forall> t. governs bishop t \<longrightarrow> governs archbishop t)"
      "governs archbishop additionalSubject \<and> \<not> governs bishop additionalSubject"
  shows "sameKind bishop archbishop \<and> ((\<forall> t. governs bishop t \<longrightarrow> governs archbishop t)) \<and> \<not> ((\<forall> t. governs archbishop t \<longrightarrow> governs bishop t))"
  using assms by blast

lemma the_trier_exception_and_an_alternative_symbolic_explanation_each_undercut_the_objection_from_the_pope:
  fixes trier elsewhere :: "'e"
    and pope bishop :: "'f"
    and carriesThere :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and limited :: "'f \<Rightarrow> bool"
  assumes "carriesThere pope trier \<and> \<not> carriesThere pope elsewhere"
      "\<not> limited pope \<and> limited bishop"
  shows "\<not> ((\<forall> p. \<not> carriesThere pope p)) \<and> \<not> ((\<forall> x y. limited x \<longleftrightarrow> limited y))"
  using assms by blast

end
