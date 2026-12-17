theory Episcopal_Office
  imports Charity_And_The_State_Of_Perfection
begin

lemma desiring_pastoral_service_and_desiring_its_honor_have_different_objects:
  fixes wantsService wantsRank wantsEveryAccompaniment :: "'p \<Rightarrow> bool"
    and candidate :: "'p"
  assumes "wantsService candidate"
    "\<not> wantsRank candidate"
    "\<forall> p. wantsEveryAccompaniment p \<longrightarrow> wantsRank p"
  shows "\<exists> p. wantsService p \<and> \<not> wantsEveryAccompaniment p"
  using assms by blast

lemma a_duty_to_accept_can_arise_from_anothers_authorized_command:
  fixes summoned beneficial oughtToAccept selfSeeking :: "'p \<Rightarrow> bool"
    and candidate :: "'p"
  assumes "summoned candidate"
    "beneficial candidate"
    "\<not> selfSeeking candidate"
    "\<forall> p. summoned p \<longrightarrow> beneficial p \<longrightarrow> oughtToAccept p"
  shows "oughtToAccept candidate \<and> \<not> selfSeeking candidate"
  using assms by blast

lemma fitness_for_a_particular_church_need_not_follow_the_order_of_absolute_holiness:
  fixes holier betterForChurch :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "holier first second"
    "betterForChurch second first"
    "\<forall> a b. betterForChurch a b \<longrightarrow> \<not> betterForChurch b a"
  shows "\<not> (\<forall> a b. holier a b \<longrightarrow> betterForChurch a b)"
  using assms by blast

lemma desire_for_contemplative_quiet_does_not_cancel_a_binding_pastoral_charge:
  fixes wishesQuiet stillBound mayDepart :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "wishesQuiet bishop"
    "stillBound bishop"
    "\<forall> p. mayDepart p \<longrightarrow> \<not> stillBound p"
  shows "\<exists> p. wishesQuiet p \<and> \<not> mayDepart p"
  using assms by blast

lemma leaving_a_flock_depends_on_whether_its_care_can_be_supplied:
  fixes needsPersonalPresence sufficientlyCoveredAtAbsence lawfulAbsence :: "'c \<Rightarrow> bool"
    and crisis :: "'c"
  assumes "needsPersonalPresence crisis"
    "\<forall> c. needsPersonalPresence c \<longrightarrow> \<not> sufficientlyCoveredAtAbsence c"
    "\<forall> c. lawfulAbsence c \<longrightarrow> sufficientlyCoveredAtAbsence c"
  shows "\<not> lawfulAbsence crisis"
  using assms by blast

lemma an_episcopal_undertaking_does_not_of_itself_include_a_vow_of_poverty:
  fixes vowedPoverty officeRequiresPoverty obligedToRenounce :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "\<not> vowedPoverty bishop"
    "\<not> officeRequiresPoverty bishop"
    "\<forall> p. obligedToRenounce p \<longrightarrow> vowedPoverty p \<or> officeRequiresPoverty p"
  shows "\<not> obligedToRenounce bishop"
  using assms by blast

lemma administration_of_ecclesiastical_goods_differs_from_ownership_of_private_goods:
  fixes entrusted privatelyOwned freelyDisposable :: "'g \<Rightarrow> bool"
    and churchFund personalGood :: "'g"
  assumes "entrusted churchFund"
    "privatelyOwned personalGood"
    "\<forall> g. entrusted g \<longrightarrow> \<not> freelyDisposable g"
  shows "privatelyOwned personalGood \<and> \<not> freelyDisposable churchFund"
  using assms by blast

lemma compatible_religious_observances_can_survive_an_appointment_to_episcopal_office:
  fixes formerlyBound compatible retained :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "formerlyBound practice"
    "compatible practice"
    "\<forall> a. formerlyBound a \<longrightarrow> compatible a \<longrightarrow> retained a"
  shows "\<exists> a. formerlyBound a \<and> retained a"
  using assms by blast

end
