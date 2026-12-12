theory Further_Moral_Precepts_And_The_Meanings_Of_Justification
  imports Knowing_Choosing_And_The_Command_Of_Charity
begin

lemma the_dependence_of_the_whole_law_on_love_would_make_further_moral_instruction_superfluous_only_if_the_ten_words_exhausted_every_explanation:
  fixes additional :: "'p"
    and servesLove fullyExpressedInTen needsFurtherFormulation :: "'p \<Rightarrow> bool"
  assumes "servesLove additional"
    "\<forall> p. servesLove p \<longrightarrow> fullyExpressedInTen p"
    "\<forall> p. fullyExpressedInTen p \<longrightarrow> \<not> needsFurtherFormulation p"
  shows "\<not> needsFurtherFormulation additional"
  using assms by blast

lemma different_degrees_of_evidence_can_belong_to_duties_directed_to_the_same_love:
  fixes neighbor elder :: "'p"
    and servesLove clearDebt :: "'p \<Rightarrow> bool"
  assumes "servesLove neighbor \<and> servesLove elder"
    "clearDebt neighbor \<and> \<not> clearDebt elder"
  shows "(servesLove elder \<and> \<not> clearDebt elder) \<and> neighbor \<noteq> elder \<and> \<not> (\<forall> p. servesLove p \<longrightarrow> clearDebt p)"
  using assms by metis

lemma the_objection_excludes_an_additional_moral_determination_by_assigning_every_determination_to_ceremony_or_judgment:
  fixes candidate :: "'p"
    and specific judicial ceremonial moral :: "'p \<Rightarrow> bool"
  assumes "specific candidate"
    "\<forall> p. specific p \<longrightarrow> judicial p \<or> ceremonial p"
    "\<forall> p. judicial p \<or> ceremonial p \<longrightarrow> \<not> moral p"
  shows "\<not> moral candidate"
  using assms by blast

lemma a_specific_duty_can_have_force_by_natural_reason_before_legislation_while_an_instituted_observance_receives_its_force_by_enactment:
  fixes naturalCase positiveCase :: "'p"
    and determinate bindsBeforeEnactment :: "'p \<Rightarrow> bool"
  assumes "determinate naturalCase \<and> determinate positiveCase"
    "bindsBeforeEnactment naturalCase"
    "\<not> bindsBeforeEnactment positiveCase"
  shows "(determinate naturalCase \<and> bindsBeforeEnactment naturalCase) \<and> (determinate positiveCase \<and> \<not> bindsBeforeEnactment positiveCase) \<and> \<not> (\<forall> p. determinate p \<longrightarrow> \<not> bindsBeforeEnactment p)"
  using assms by blast

lemma placing_liberality_and_mercy_directly_in_the_law_would_require_identical_treatment_of_every_virtue_only_under_uniform_explicit_treatment:
  fixes liberality fortitude sobriety :: "'v"
    and virtue directFormulation :: "'v \<Rightarrow> bool"
  assumes "virtue liberality \<and> virtue fortitude \<and> virtue sobriety"
    "directFormulation liberality"
    "\<forall> x y. virtue x \<longrightarrow> directFormulation x \<longrightarrow> virtue y \<longrightarrow> directFormulation y"
  shows "directFormulation fortitude \<and> directFormulation sobriety"
  using assms by blast

lemma the_priestly_exhortation_in_deuteronomy_twenty_and_the_parental_admonition_in_twenty_one_exemplify_moral_instruction_through_different_offices:
  fixes priest parent :: "'o"
    and courage sobriety :: "'d"
    and teaches :: "'o \<Rightarrow> 'd \<Rightarrow> bool"
    and publicGathering household :: "'d \<Rightarrow> bool"
  assumes "teaches priest courage \<and> publicGathering courage"
    "teaches parent sobriety \<and> household sobriety"
    "\<not> household courage"
  shows "(\<exists> d. teaches priest d \<and> publicGathering d) \<and> (\<exists> d. teaches parent d \<and> household d) \<and> courage \<noteq> sobriety"
  using assms by metis

lemma the_psalms_two_effects_of_the_law_supply_a_reason_for_including_further_purifying_and_converting_precepts:
  fixes further :: "'p"
    and preservesFromFault converts fitsLaw :: "'p \<Rightarrow> bool"
  assumes "preservesFromFault further \<and> converts further"
    "\<forall> p. preservesFromFault p \<longrightarrow> converts p \<longrightarrow> fitsLaw p"
  shows "fitsLaw further"
  using assms by blast

datatype moral_addition = AdditionDivination | AdditionBlasphemy | AdditionFalseTeaching | AdditionCeremonialWorship | AdditionRespectForElders | AdditionBenefitingOthers | AdditionHatredOfBrother | AdditionInjuryToNeighbor | AdditionSexualMisconduct | AdditionUsury | AdditionUnequalWeights | AdditionFalseVerdict | AdditionLying | AdditionDetraction
fun belongs_under :: "moral_addition \<Rightarrow> decalogue_command" where
  "belongs_under AdditionDivination = OneGod"
| "belongs_under AdditionBlasphemy = DivineName"
| "belongs_under AdditionFalseTeaching = DivineName"
| "belongs_under AdditionCeremonialWorship = Sabbath"
| "belongs_under AdditionRespectForElders = Parents"
| "belongs_under AdditionBenefitingOthers = Parents"
| "belongs_under AdditionHatredOfBrother = Life"
| "belongs_under AdditionInjuryToNeighbor = Life"
| "belongs_under AdditionSexualMisconduct = Marriage"
| "belongs_under AdditionUsury = Property"
| "belongs_under AdditionUnequalWeights = Property"
| "belongs_under AdditionFalseVerdict = Testimony"
| "belongs_under AdditionLying = Testimony"
| "belongs_under AdditionDetraction = Testimony"

lemma the_examples_attached_to_the_first_eight_commands_leave_the_last_two_prohibitions_of_desire_without_a_separate_addition:
  "map belongs_under [AdditionDivination, AdditionBlasphemy, AdditionCeremonialWorship, AdditionRespectForElders, AdditionHatredOfBrother, AdditionSexualMisconduct, AdditionUsury, AdditionFalseVerdict] =
    [OneGod, DivineName, Sabbath, Parents, Life, Marriage, Property, Testimony] \<and> (\<forall>a. belongs_under a \<noteq> CovetSpouse \<and> belongs_under a \<noteq> CovetGoods)"
proof -
  have every: "\<And>a. belongs_under a \<noteq> CovetSpouse \<and> belongs_under a \<noteq> CovetGoods" by (case_tac a; simp)
  show ?thesis using every by simp
qed

lemma the_doers_and_hearers_in_romans_give_justification_of_doers_without_yet_specifying_the_efficient_cause_of_their_justice:
  fixes obedient :: "'p"
    and fulfills doer calledJustified :: "'p \<Rightarrow> bool"
  assumes "fulfills obedient"
    "\<forall> p. fulfills p \<longrightarrow> doer p"
    "\<forall> p. doer p \<longrightarrow> calledJustified p"
  shows "doer obedient \<and> calledJustified obedient"
  using assms by blast

lemma interpreting_justification_as_doing_justice_in_romans_leaves_the_source_of_the_habit_a_separate_question:
  fixes doer :: "'p"
    and performsJust justifiedAsDoing habitFromLetter :: "'p \<Rightarrow> bool"
  assumes "performsJust doer"
    "\<forall> p. performsJust p \<longrightarrow> justifiedAsDoing p"
    "\<not> habitFromLetter doer"
  shows "justifiedAsDoing doer \<and> \<not> (\<forall> p. justifiedAsDoing p \<longrightarrow> habitFromLetter p)"
  using assms by blast

lemma leviticuss_promise_of_life_proves_spiritual_justice_only_if_life_in_the_ordinances_is_read_as_spiritual_life:
  fixes observer :: "'p"
    and keeps livesInThem spiritualLife just :: "'p \<Rightarrow> bool"
  assumes "keeps observer"
    "\<forall> p. keeps p \<longrightarrow> livesInThem p"
    "\<forall> p. livesInThem p \<longrightarrow> spiritualLife p"
    "\<forall> p. spiritualLife p \<longrightarrow> just p"
  shows "just observer"
  using assms by blast

lemma the_life_promised_in_leviticus_can_be_read_as_exemption_from_the_laws_penalty_without_inference_to_infused_justice:
  fixes observer :: "'p"
    and obeys incursPenalty lifeInThisSense :: "'p \<Rightarrow> bool"
  assumes "obeys observer"
    "\<forall> p. incursPenalty p \<longrightarrow> \<not> obeys p"
    "\<forall> p. \<not> incursPenalty p \<longrightarrow> lifeInThisSense p"
  shows "\<not> incursPenalty observer \<and> lifeInThisSense observer"
  using assms by blast

lemma an_a_fortiori_argument_from_the_human_laws_effect_requires_the_same_sense_of_justification_on_both_sides:
  fixes human divine :: "'l"
    and effect :: "'g"
    and stronger :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and produces :: "'l \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "stronger divine human"
    "produces human effect"
    "\<forall> x y g. stronger x y \<longrightarrow> produces y g \<longrightarrow> produces x g"
  shows "produces divine effect"
  using assms by blast

lemma the_acquired_justice_of_civic_habituation_and_the_infused_justice_at_issue_before_god_do_not_have_the_same_source:
  fixes acquired infused :: "'g"
    and proceedsFromPractice giftOfGrace :: "'g \<Rightarrow> bool"
  assumes "proceedsFromPractice acquired"
    "giftOfGrace infused"
    "\<not> proceedsFromPractice infused"
  shows "(proceedsFromPractice acquired \<and> giftOfGrace infused) \<and> acquired \<noteq> infused \<and> \<not> (\<forall> g. giftOfGrace g \<longrightarrow> proceedsFromPractice g)"
  using assms by metis

lemma the_prohibition_of_coveting_in_the_stone_tables_places_a_moral_command_within_pauls_letter_under_augustines_reading:
  fixes coveting :: "'p"
    and inTables letter moral ceremonialOnly :: "'p \<Rightarrow> bool"
  assumes "inTables coveting \<and> moral coveting"
    "\<forall> p. inTables p \<longrightarrow> letter p"
    "\<forall> p. moral p \<longrightarrow> \<not> ceremonialOnly p"
  shows "(letter coveting \<and> moral coveting) \<and> \<not> (\<forall> p. letter p \<longrightarrow> ceremonialOnly p)"
  using assms by blast

lemma a_precept_can_anticipate_christs_grace_direct_just_action_and_prepare_its_observer_without_conveying_infused_justice_by_its_own_power:
  fixes precept :: "'p"
    and prescribes directs confersGrace causesInfused signifies disposes :: "'p \<Rightarrow> bool"
  assumes "prescribes precept"
    "\<forall> p. prescribes p \<longrightarrow> directs p"
    "\<not> confersGrace precept"
    "\<forall> p. causesInfused p \<longrightarrow> confersGrace p"
    "signifies precept"
    "disposes precept"
  shows "(directs precept \<and> signifies precept \<and> disposes precept \<and> \<not> causesInfused precept) \<and> \<not> (\<forall> p. signifies p \<longrightarrow> disposes p \<longrightarrow> causesInfused p)"
proof -
  note scope = doing_what_is_just_differs_from_being_made_just[where prescribesDue=prescribes and directsJustice=directs and confersGrace=confersGrace and justifiesEfficiently=causesInfused and p=precept, OF assms(1-4)]
  from scope assms(5,6) show ?thesis by blast
qed

end
