theory Jerome_On_Before_Until_Firstborn_And_Brethren
  imports Lombard_Consent_Error_And_Nuptial_Goods_Arguments The_Language_Of_Birth_And_The_Sign_Of_Two_Natures
begin

lemma the_inference_from_before_they_came_together_presupposes_fulfillment_of_the_anticipated_event:
  fixes anticipated realized :: "'e \<Rightarrow> bool"
    and union :: "'e"
  assumes "anticipated union"
    "\<forall> e. anticipated e \<longrightarrow> realized e"
  shows "realized union"
  using assms by blast

lemma jeromes_departure_from_port_defeats_the_claim_that_every_event_anticipated_by_before_must_occur:
  fixes anticipated prevented realized :: "'e \<Rightarrow> bool"
    and meal :: "'e"
  assumes "anticipated meal"
    "prevented meal"
    "\<forall> e. prevented e \<longrightarrow> \<not> realized e"
  shows "(anticipated meal \<and> \<not> realized meal) \<and> \<not> (\<forall> e. anticipated e \<longrightarrow> realized e)"
  using assms by blast

lemma the_title_spouse_establishes_subsequent_union_only_if_every_valid_marriage_is_consummated:
  fixes isSpouse married consummated :: "'u \<Rightarrow> bool"
    and household :: "'u"
  assumes "isSpouse household"
    "\<forall> u. isSpouse u \<longrightarrow> married u"
    "\<forall> u. married u \<longrightarrow> consummated u"
  shows "consummated household"
  using assms by blast

lemma the_marriage_attested_by_initial_troth_can_be_holy_and_valid_before_any_claim_about_full_bodily_signification:
  fixes marian :: "'u"
    and pledged married charity bodily fullFigure holy :: "'u \<Rightarrow> bool"
  assumes "pledged marian"
    "\<forall> u. pledged u \<longrightarrow> married u"
    "charity marian"
    "\<not> bodily marian"
    "\<forall> u. fullFigure u \<longrightarrow> bodily u"
    "holy marian"
  shows "(married marian \<and> holy marian \<and> \<not> fullFigure marian) \<and> \<not> (\<forall> u. pledged u \<longrightarrow> bodily u)"
proof -
  have formed: "married marian" using assms(1,2) by blast
  have earlier: "(married marian \<and> holy marian \<and> \<not> fullFigure marian) \<and> \<not> (\<forall>u. married u \<longrightarrow> fullFigure u)"
    by (rule ambroses_bodily_perfection_of_marriage_can_be_read_as_perfection_of_its_signification[where marian=marian and married=married and charity=charity and bodily=bodily and fullFigure=fullFigure and holy=holy, OF formed assms(3-6)])
  from earlier assms(1,4) show ?thesis by blast
qed

lemma a_boundary_in_the_report_implies_a_later_reversal_only_with_an_extra_rule_about_until:
  fixes absenceUpTo changesAfter :: "'e \<Rightarrow> bool"
    and birth :: "'e"
  assumes "absenceUpTo birth"
    "\<forall> e. absenceUpTo e \<longrightarrow> changesAfter e"
  shows "changesAfter birth"
  using assms by blast

lemma the_psalms_look_toward_god_after_mercy_refutes_a_universal_reversal_at_until:
  fixes heldUpTo continuesAfter reversesAfter :: "'e \<Rightarrow> bool"
    and mercy :: "'e"
  assumes "heldUpTo mercy \<and> continuesAfter mercy"
    "\<forall> e. continuesAfter e \<longrightarrow> \<not> reversesAfter e"
  shows "(heldUpTo mercy \<and> \<not> reversesAfter mercy) \<and> \<not> (\<forall> e. heldUpTo e \<longrightarrow> reversesAfter e)"
  using assms by blast

lemma the_many_brethren_in_romans_supply_a_case_of_firstborn_with_brethren_but_no_universal_definition:
  fixes firstborn brethren :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "firstborn christ \<and> brethren christ"
  shows "\<exists> p. firstborn p \<and> brethren p"
  using assms by blast

lemma the_redemption_already_due_for_the_firstborn_cannot_await_the_arrival_of_a_second_child:
  fixes redeemable firstborn secondBorn :: "'t \<Rightarrow> bool"
    and atMonth :: "'t"
  assumes "redeemable atMonth"
    "\<forall> t. redeemable t \<longrightarrow> firstborn t"
    "\<not> secondBorn atMonth"
  shows "(firstborn atMonth \<and> \<not> secondBorn atMonth) \<and> \<not> (\<forall> t. firstborn t \<longrightarrow> secondBorn t)"
  using assms by blast

lemma johns_report_of_brethren_requires_a_narrow_rule_of_kinship_to_yield_another_son_of_mary:
  fixes calledBrother sameMother :: "'p \<Rightarrow> bool"
    and kinsman :: "'p"
  assumes "calledBrother kinsman"
    "\<forall> p. calledBrother p \<longrightarrow> sameMother p"
  shows "\<exists> p. calledBrother p \<and> sameMother p"
  using assms by blast

lemma the_kinship_use_of_brother_explains_the_designation_without_requiring_a_second_son_of_the_same_mother:
  fixes cousin calledBrother sameMother :: "'p \<Rightarrow> bool"
    and relative :: "'p"
  assumes "cousin relative \<and> \<not> sameMother relative"
    "\<forall> p. cousin p \<longrightarrow> calledBrother p"
  shows "calledBrother relative \<and> \<not> (\<forall> p. calledBrother p \<longrightarrow> sameMother p)"
  using assms by blast

lemma a_second_mary_at_the_cross_blocks_identification_from_place_and_name_alone:
  fixes motherOfJames atCross :: "'p \<Rightarrow> bool"
    and maryOfJames maryOfJesus :: "'p"
  assumes "motherOfJames maryOfJames"
    "atCross maryOfJames \<and> atCross maryOfJesus"
  shows "(maryOfJames = maryOfJesus \<longrightarrow> motherOfJames maryOfJesus) \<and> atCross maryOfJesus"
  using assms by auto

lemma distinguishing_the_wife_of_alphaeus_from_the_mother_of_jesus_prevents_transfer_of_the_maternal_identification:
  fixes motherOfJames atCross :: "'p \<Rightarrow> bool"
    and wifeOfAlphaeus motherOfJesus :: "'p"
  assumes "motherOfJames wifeOfAlphaeus"
    "\<forall> p. motherOfJames p \<longrightarrow> p = wifeOfAlphaeus"
    "motherOfJesus \<noteq> wifeOfAlphaeus"
    "atCross motherOfJesus"
  shows "(motherOfJames wifeOfAlphaeus \<and> atCross motherOfJesus) \<and> \<not> motherOfJames motherOfJesus"
  using assms by blast

lemma the_closed_gate_figure_supports_all_three_temporal_claims_only_under_the_received_typology:
  fixes before during after :: "'t"
    and closed virgin :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. closed t"
    "\<forall> t. closed t \<longrightarrow> virgin t"
  shows "virgin before \<and> virgin during \<and> virgin after"
  using assms by blast

end
