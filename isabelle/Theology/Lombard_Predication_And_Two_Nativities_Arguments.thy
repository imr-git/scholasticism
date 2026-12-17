theory Lombard_Predication_And_Two_Nativities_Arguments
  imports Lombard_Three_Incarnation_Accounts_Arguments
begin

lemma a_new_predicate_of_the_humanity_can_coexist_with_continuous_divinity:
  fixes early late :: "'time"
    and divine human :: "'time \<Rightarrow> bool"
  assumes eternal: "\<forall>t. divine t"
    and prior: "\<not> human early"
    and nowHuman: "human late"
  shows "(divine early \<and> \<not> human early) \<and> (divine late \<and> human late) \<and> early \<noteq> late"
  using assms by metis

lemma the_preexistent_person_is_not_a_new_whole_first_constituted_from_parts:
  fixes word :: "'person"
    and subsistsBefore inTwo ordinaryWhole :: "'person \<Rightarrow> bool"
  assumes prior: "subsistsBefore word"
    and union: "inTwo word"
    and firstConstituted: "\<forall>p. ordinaryWhole p \<longrightarrow> \<not> subsistsBefore p"
  shows "inTwo word \<and> \<not> ordinaryWhole word"
  using assms by metis

lemma predestination_of_a_temporal_human_state_does_not_make_the_eternal_sonship_begin:
  fixes now :: "'time"
    and son human :: "'time \<Rightarrow> bool"
    and appointed begins :: "bool"
  assumes eternal: "\<forall>t. son t"
    and newStatus: "begins \<longrightarrow> (\<exists>t. \<not> son t)"
    and humanState: "human now"
    and decree: "appointed"
  shows "(appointed \<and> \<not> begins) \<and> human now \<and> son now"
proof -
  have result: "appointed \<and> \<not> begins"
    by (rule appointment_as_man_does_not_begin_divine_sonship[where isSon=son and beginsSonship=begins and predestinedAsHuman=appointed, OF eternal newStatus decree])
  show ?thesis using result humanState eternal by blast
qed

lemma a_nature_united_in_the_son_is_not_thereby_the_eternally_begotten_subject:
  fixes paternal filial :: "'nature"
    and generates :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
    and united :: "'nature \<Rightarrow> bool"
  assumes one: "paternal = filial"
    and assumption: "united filial"
    and noSelf: "\<forall>n. \<not> generates n n"
  shows "united filial \<and> \<not> generates paternal filial"
proof (rule conjI)
  show "united filial" by (rule assumption)
  show "\<not> generates paternal filial"
    by (rule substituting_the_same_reality_for_its_begetter_would_give_self_generation[where subject=paternal and object=filial and generates=generates, OF one noSelf])
qed

lemma eternal_and_temporal_nativities_of_one_subject_are_two_births:
  fixes eternal temporal :: "'birth"
    and son :: "'person"
    and subject :: "'birth \<Rightarrow> 'person"
    and inTime :: "'birth \<Rightarrow> bool"
  assumes father: "subject eternal = son"
    and mother: "subject temporal = son"
    and beforeTime: "\<not> inTime eternal"
    and inHistory: "inTime temporal"
  shows "eternal \<noteq> temporal \<and> subject eternal = subject temporal"
  using assms by metis

lemma natural_difference_and_a_single_personal_bearer_reconcile_the_two_formulations:
  fixes divine human :: "'nature"
    and word :: "'person"
    and united :: "'person \<Rightarrow> 'nature \<Rightarrow> 'nature \<Rightarrow> bool"
    and divineBearer humanBearer :: "'person"
  assumes union: "united word divine human"
    and distinct: "divine \<noteq> human"
    and eternal: "divineBearer = word"
    and temporal: "humanBearer = word"
  shows "divineBearer = humanBearer \<and> \<not> (\<forall>p x y. united p x y \<longrightarrow> x = y)"
  using union_of_natures_in_one_person_does_not_require_conversion_of_either_nature[where divine=divine and human=human and word=word and united=united, OF union distinct] eternal temporal by blast

lemma being_united_in_the_womb_does_not_assign_every_term_the_filiation_of_the_son:
  fixes son commonNature :: "'term"
    and unitedInWomb bornFromFather bornFromMother :: "'term \<Rightarrow> bool"
  assumes union: "unitedInWomb commonNature"
    and notBegotten: "\<not> bornFromFather commonNature"
    and oneFiliation: "\<forall>x. bornFromMother x \<longrightarrow> bornFromFather x"
    and nativity: "bornFromMother son"
  shows "\<not> (\<forall>x. unitedInWomb x \<longrightarrow> bornFromMother x) \<and> son \<noteq> commonNature"
  using assms by metis

lemma a_single_new_composite_nature_would_lose_consubstantiality_with_both_father_and_mother:
  fixes christ :: "'person"
    and paternal maternal :: "'nature"
    and fused :: "bool"
    and sharesNature :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes divinity: "sharesNature christ paternal"
    and humanity: "sharesNature christ maternal"
    and composition: "fused \<longrightarrow> \<not> sharesNature christ paternal \<and> \<not> sharesNature christ maternal"
  shows "\<not> fused \<and> (sharesNature christ paternal \<and> sharesNature christ maternal)"
  using assms by metis

lemma the_personal_reading_of_god_in_the_parts_objection_excludes_self_parthood:
  fixes word calledGod :: "'person"
    and properPart :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and subsistsBefore inTwo ordinaryWhole :: "'person \<Rightarrow> bool"
  assumes reading: "calledGod = word"
    and part: "\<forall>x. \<not> properPart x x"
    and priorExistence: "subsistsBefore word"
    and twoNatures: "inTwo word"
    and composition: "\<forall>p. ordinaryWhole p \<longrightarrow> \<not> subsistsBefore p"
  shows "\<not> properPart calledGod word \<and> inTwo word \<and> \<not> ordinaryWhole word"
proof -
 have whole: "inTwo word \<and> \<not> ordinaryWhole word"
   by (rule the_preexistent_person_is_not_a_new_whole_first_constituted_from_parts[where word=word and subsistsBefore=subsistsBefore and inTwo=inTwo and ordinaryWhole=ordinaryWhole, OF priorExistence twoNatures composition])
 show ?thesis using whole reading part by blast
qed

lemma augustines_retraction_allows_a_defensible_expression_to_be_dispreferred:
  fixes manIsGod lordsMan :: "'formula"
    and defensible usedByCatholic commended :: "'formula \<Rightarrow> bool"
  assumes confession: "commended manIsGod"
    and defense: "defensible lordsMan"
    and precedent: "usedByCatholic lordsMan"
    and retraction: "\<not> commended lordsMan"
  shows "manIsGod \<noteq> lordsMan \<and> (\<exists>f. defensible f \<and> usedByCatholic f \<and> \<not> commended f) \<and> \<not> (\<forall>f. defensible f \<longrightarrow> usedByCatholic f \<longrightarrow> commended f)"
  using assms by metis

lemma the_prior_divine_subject_and_the_absence_of_a_separately_subsisting_man_explain_the_direction_of_assumption:
  fixes word flesh :: "'title"
    and son :: "'person"
    and early late :: "'stage"
    and names :: "'title \<Rightarrow> 'person"
    and divineAs humanAs :: "'person \<Rightarrow> 'stage \<Rightarrow> bool"
    and subjectOfUnion :: "'person \<Rightarrow> bool"
  assumes wordNames: "names word = son"
    and fleshNames: "names flesh = son"
    and divinity: "\<forall>t. divineAs son t"
    and prior: "\<not> humanAs son early"
    and incarnation: "humanAs son late"
    and union: "subjectOfUnion son"
    and unique: "\<forall>p. subjectOfUnion p \<longrightarrow> p = son"
  shows "(\<exists>p. subjectOfUnion p \<and> divineAs p early \<and> humanAs p late) \<and> \<not> (\<exists>p. subjectOfUnion p \<and> humanAs p early) \<and> names word = names flesh"
proof -
 have temporal: "names word = names flesh \<and> (divineAs (names flesh) early \<and> \<not> humanAs (names flesh) early) \<and> (divineAs (names word) late \<and> humanAs (names word) late) \<and> early \<noteq> late"
  by (rule the_human_and_divine_titles_name_one_son_despite_their_different_temporal_conditions[where word=word and flesh=flesh and son=son and early=early and late=late and names=names and divineAs=divineAs and humanAs=humanAs, OF wordNames fleshNames divinity prior incarnation])
 show ?thesis using temporal unique union wordNames fleshNames by metis
qed

lemma inequality_through_the_assumed_condition_and_equality_by_nature_do_not_divide_the_person:
  fixes divine human :: "'nature"
    and son father :: "'person"
    and equalAs lessAs :: "'person \<Rightarrow> 'person \<Rightarrow> 'nature \<Rightarrow> bool"
    and assumed :: "'person \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes equality: "equalAs son father divine"
    and servant: "assumed son human"
    and lowRule: "\<forall>p. assumed p human \<longrightarrow> lessAs p father human"
    and strict: "\<forall>n. lessAs son father n \<longrightarrow> \<not> equalAs son father n"
  shows "divine \<noteq> human \<and> (\<exists>p. equalAs p father divine \<and> lessAs p father human) \<and> \<not> (\<forall>n. lessAs son father n \<longrightarrow> equalAs son father n)"
proof -
 have lesser: "lessAs son father human" using lowRule servant by blast
 have indexed: "divine \<noteq> human \<and> (\<exists>p. equalAs p father divine \<and> lessAs p father human)"
  by (rule the_sons_equality_and_inferiority_are_indexed_to_distinct_natures[where divine=divine and human=human and son=son and father=father and equalAs=equalAs and lessAs=lessAs, OF equality lesser strict])
 show ?thesis using indexed lesser strict by blast
qed

lemma the_one_in_whom_god_is_glorified_can_be_called_son_of_man_and_son_of_god_without_confusing_the_natures:
  fixes divine human :: "'nature"
    and word sonOfGod sonOfMan :: "'person"
    and united :: "'person \<Rightarrow> 'nature \<Rightarrow> 'nature \<Rightarrow> bool"
    and glorifiedIn :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and god :: "'person"
  assumes union: "united word divine human"
    and distinct: "divine \<noteq> human"
    and divineTitle: "sonOfGod = word"
    and humanTitle: "sonOfMan = word"
    and verse: "glorifiedIn god sonOfMan"
  shows "sonOfMan = sonOfGod \<and> (glorifiedIn god sonOfMan \<and> glorifiedIn god sonOfGod) \<and> \<not> (\<forall>p x y. united p x y \<longrightarrow> x = y)"
proof -
 have earlier: "sonOfGod = sonOfMan \<and> \<not> (\<forall>p x y. united p x y \<longrightarrow> x = y)"
  by (rule natural_difference_and_a_single_personal_bearer_reconcile_the_two_formulations[where divine=divine and human=human and word=word and united=united and divineBearer=sonOfGod and humanBearer=sonOfMan, OF union distinct divineTitle humanTitle])
 show ?thesis using earlier verse by metis
qed

lemma the_third_schools_two_modes_allow_a_newly_adhering_humanity_in_one_continuously_divine_subject:
  fixes divinity humanity :: "'nature"
    and early late :: "'time"
    and intrinsic adheres :: "'nature \<Rightarrow> 'time \<Rightarrow> bool"
  assumes divine: "\<forall>t. intrinsic divinity t"
    and precedence: "\<not> adheres humanity early"
    and assumed: "adheres humanity late"
    and humanMode: "\<forall>t. adheres humanity t \<longrightarrow> \<not> intrinsic humanity t"
  shows "(intrinsic divinity early \<and> \<not> adheres humanity early) \<and> (intrinsic divinity late \<and> adheres humanity late) \<and> divinity \<noteq> humanity \<and> \<not> (\<forall>n. adheres n late \<longrightarrow> intrinsic n late)"
proof -
 note history = a_new_predicate_of_the_humanity_can_coexist_with_continuous_divinity[where early=early and late=late and divine="intrinsic divinity" and human="adheres humanity", OF divine precedence assumed]
 show ?thesis using history humanMode by metis
qed

lemma gennadiuss_preservation_of_both_substances_excludes_conversion_in_either_direction:
  fixes divinity humanity :: "'nature"
    and survives diminished :: "'nature \<Rightarrow> bool"
    and converted :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
  assumes both: "survives divinity \<and> survives humanity"
    and loss: "\<forall>x y. converted x y \<longrightarrow> diminished x \<and> \<not> survives x"
  shows "(\<not> converted divinity humanity \<and> \<not> converted humanity divinity) \<and> (\<forall>x y. survives x \<longrightarrow> \<not> converted x y) \<and> (\<forall>x y. converted x y \<longrightarrow> diminished x)"
  using assms by metis

lemma upholding_the_two_natures_leaves_open_the_masters_question_about_the_mode_of_personal_union:
  fixes second third :: "'account"
    and one composite preservesBoth :: "'account \<Rightarrow> bool"
  assumes unity: "one second \<and> one third"
    and composition: "composite second"
    and clothing: "\<not> composite third"
    and confession: "preservesBoth second \<and> preservesBoth third"
  shows "second \<noteq> third \<and> \<not> (\<forall>x. one x \<longrightarrow> preservesBoth x \<longrightarrow> composite x) \<and> \<not> (\<forall>x. one x \<longrightarrow> preservesBoth x \<longrightarrow> \<not> composite x)"
proof -
 note alternatives = agreement_on_personal_unity_leaves_the_reported_accounts_of_composition_distinct[where second=second and third=third and one=one and composite=composite, OF unity composition clothing]
 show ?thesis using alternatives unity composition clothing confession by blast
qed

lemma the_title_available_to_a_member_of_the_lords_household_cannot_identify_its_bearer_as_the_lord:
  fixes christ disciple :: "'person"
    and lord household mayUseDerivative :: "'person \<Rightarrow> bool"
  assumes mediator: "lord christ"
    and servant: "household disciple"
    and member: "\<forall>p. household p \<longrightarrow> mayUseDerivative p"
    and subordinate: "\<not> lord disciple"
  shows "christ \<noteq> disciple \<and> (\<exists>p. mayUseDerivative p \<and> \<not> lord p) \<and> \<not> (\<forall>p. mayUseDerivative p \<longrightarrow> lord p)"
  using assms by metis

lemma a_temporal_beginning_of_the_joint_description_does_not_give_the_incarnate_subject_a_beginning_of_divinity:
  fixes priorStage incarnation :: "'stage"
    and son :: "'person"
    and humanity :: "'nature"
    and divine human :: "'stage \<Rightarrow> bool"
    and receives :: "'person \<Rightarrow> 'nature \<Rightarrow> 'stage \<Rightarrow> bool"
    and isAssumed :: "'nature \<Rightarrow> 'person \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes eternity: "\<forall>t. divine t"
    and before: "\<not> human priorStage"
    and after: "human incarnation"
    and union: "receives son humanity incarnation"
    and passiveVoice: "\<forall>p n t. isAssumed n p t \<longleftrightarrow> receives p n t"
  shows "(\<not> (divine priorStage \<and> human priorStage) \<and> (divine incarnation \<and> human incarnation)) \<and> \<not> (\<not> divine priorStage \<and> divine incarnation) \<and> (receives son humanity incarnation \<and> isAssumed humanity son incarnation)"
proof -
 note stages = a_new_predicate_of_the_humanity_can_coexist_with_continuous_divinity[where early=priorStage and late=incarnation and divine=divine and human=human, OF eternity before after]
 show ?thesis using stages union passiveVoice by blast
qed

lemma the_lord_of_glory_can_be_crucified_and_the_son_of_man_can_judge_with_each_act_grounded_in_its_own_nature:
  fixes lordOfGlory sonOfMan :: "'person"
    and divinity humanity :: "'nature"
    and cross lastJudgment :: "'act"
    and groundedIn :: "'act \<Rightarrow> 'nature \<Rightarrow> bool"
    and acts :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
  assumes identity: "lordOfGlory = sonOfMan"
    and passion: "acts sonOfMan cross"
    and judge: "acts lordOfGlory lastJudgment"
    and flesh: "groundedIn cross humanity"
    and power: "groundedIn lastJudgment divinity"
    and proper: "\<forall>a x y. groundedIn a x \<longrightarrow> groundedIn a y \<longrightarrow> x = y"
    and different: "humanity \<noteq> divinity"
  shows "(acts lordOfGlory cross \<and> groundedIn cross humanity \<and> \<not> groundedIn cross divinity) \<and> (acts sonOfMan lastJudgment \<and> groundedIn lastJudgment divinity \<and> \<not> groundedIn lastJudgment humanity) \<and> \<not> (\<forall>a. acts lordOfGlory a \<longrightarrow> groundedIn a divinity)"
  using assms by metis

lemma both_titles_belong_to_the_one_incarnate_person_while_the_grounds_on_which_each_is_true_remain_distinct:
  fixes word divineBearer humanBearer :: "'person"
    and divinity humanity :: "'nature"
    and united :: "'person \<Rightarrow> 'nature \<Rightarrow> 'nature \<Rightarrow> bool"
    and groundsGod groundsMan :: "'nature \<Rightarrow> bool"
    and calledGod calledMan :: "'person \<Rightarrow> bool"
  assumes union: "united word divinity humanity"
    and different: "divinity \<noteq> humanity"
    and eternal: "divineBearer = word"
    and temporal: "humanBearer = word"
    and godGround: "\<forall>n. groundsGod n \<longleftrightarrow> n = divinity"
    and manGround: "\<forall>n. groundsMan n \<longleftrightarrow> n = humanity"
    and fromGod: "groundsGod divinity \<longrightarrow> calledGod divineBearer"
    and fromMan: "groundsMan humanity \<longrightarrow> calledMan humanBearer"
  shows "(calledGod humanBearer \<and> calledMan divineBearer) \<and> (groundsGod divinity \<and> \<not> groundsMan divinity) \<and> (groundsMan humanity \<and> \<not> groundsGod humanity) \<and> \<not> (\<forall>p x y. united p x y \<longrightarrow> x = y)"
proof -
 note one = natural_difference_and_a_single_personal_bearer_reconcile_the_two_formulations[where divine=divinity and human=humanity and word=word and united=united and divineBearer=divineBearer and humanBearer=humanBearer, OF union different eternal temporal]
 show ?thesis using one godGround manGround fromGod fromMan different by metis
qed

lemma counting_the_person_of_the_assumed_humanity_among_the_divine_persons_adds_no_fourth_to_the_three:
  fixes father word spirit humanBearer :: "'person"
    and inTrinity bearsAssumedHumanity :: "'person \<Rightarrow> bool"
  assumes three: "\<forall>p. inTrinity p \<longleftrightarrow> p = father \<or> p = word \<or> p = spirit"
    and personal: "humanBearer = word"
    and assumed: "bearsAssumedHumanity humanBearer"
    and only: "\<forall>p. bearsAssumedHumanity p \<longrightarrow> p = humanBearer"
    and distinct: "father \<noteq> word \<and> spirit \<noteq> word"
  shows "(inTrinity humanBearer \<and> bearsAssumedHumanity word) \<and> (\<not> bearsAssumedHumanity father \<and> \<not> bearsAssumedHumanity spirit) \<and> (\<forall>p. (inTrinity p \<or> bearsAssumedHumanity p) \<longleftrightarrow> inTrinity p)"
  using assms by metis

end
