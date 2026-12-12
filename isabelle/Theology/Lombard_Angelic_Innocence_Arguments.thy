theory Lombard_Angelic_Innocence_Arguments
  imports Lombard_First_Creation_Arguments
begin

lemma unequal_natural_facility_does_not_make_a_lesser_angel_act_by_necessity:
  fixes lesser higher :: "'angel"
    and facility :: "'angel \<Rightarrow> nat"
    and mayGood mayEvil fixedGood fixedEvil :: "'angel \<Rightarrow> bool"
  assumes lower: "facility lesser < facility higher"
    and canGood: "mayGood lesser"
    and canEvil: "mayEvil lesser"
    and constraintGood: "\<forall>p. fixedGood p \<longrightarrow> \<not> mayEvil p"
    and constraintEvil: "\<forall>p. fixedEvil p \<longrightarrow> \<not> mayGood p"
  shows "facility lesser < facility higher \<and> \<not> fixedGood lesser \<and> \<not> fixedEvil lesser"
  using assms by metis

lemma an_angel_who_falls_from_goodness_cannot_have_been_evil_throughout:
  fixes before after :: "'stage"
    and good evil :: "'stage \<Rightarrow> bool"
  assumes origin: "good before"
    and fall: "evil after"
    and opposition: "\<forall>t. good t \<longrightarrow> \<not> evil t"
  shows "before \<noteq> after \<and> \<not> (\<forall>t. evil t)"
  using assms by metis

lemma an_uncertain_innocent_angel_lacks_full_beatitude_without_being_miserable:
  fixes angel :: "'angel"
    and certain blessed guilty miserable :: "'angel \<Rightarrow> bool"
  assumes uncertain: "\<not> certain angel"
    and innocent: "\<not> guilty angel"
    and consummation: "\<forall>p. blessed p \<longrightarrow> certain p"
    and penalty: "\<forall>p. miserable p \<longrightarrow> guilty p"
  shows "\<not> blessed angel \<and> \<not> miserable angel"
  using assms by metis

lemma present_completeness_for_a_stage_does_not_imply_glorified_completeness:
  fixes glory :: "'good"
    and dueNow dueForGlory possessed :: "'good \<Rightarrow> bool"
  assumes complete: "\<forall>g. dueNow g \<longrightarrow> possessed g"
    and finalGood: "dueForGlory glory"
    and notYet: "\<not> possessed glory"
  shows "(\<forall>g. dueNow g \<longrightarrow> possessed g) \<and> \<not> (\<forall>g. dueForGlory g \<longrightarrow> possessed g)"
  using assms by metis

lemma natural_innocence_and_the_capacity_to_stand_can_precede_the_meritorious_exercise_of_virtue:
  fixes angel :: "'angel"
    and vicious innocent exercises activelyJust lovesNaturally canStand canFall meritsLife hasGrace :: "'angel \<Rightarrow> bool"
  assumes withoutVice: "\<not> vicious angel"
    and innocence: "\<forall>p. \<not> vicious p \<longrightarrow> innocent p"
    and exercise: "\<forall>p. activelyJust p \<longrightarrow> exercises p"
    and unexercised: "\<not> exercises angel"
    and love: "lovesNaturally angel"
    and alternatives: "canStand angel \<and> canFall angel"
    and initial: "\<not> hasGrace angel"
    and graceNeeded: "\<forall>p. meritsLife p \<longrightarrow> hasGrace p"
  shows "(innocent angel \<and> lovesNaturally angel \<and> \<not> activelyJust angel) \<and> (canStand angel \<and> canFall angel \<and> \<not> meritsLife angel) \<and> \<not> (\<forall>p. canStand p \<longrightarrow> meritsLife p)"
proof -
 note firstResult = angelic_innocence_precedes_exercised_virtue[where a=angel and vicious=vicious and innocent=innocent and exercises=exercises and activelyJust=activelyJust and lovesNaturally=lovesNaturally, OF withoutVice innocence exercise unexercised love]
 show ?thesis using firstResult alternatives initial graceNeeded by blast
qed

lemma a_first_good_will_cannot_originate_from_the_holy_angels_own_previously_good_or_evil_willing:
  fixes holy :: "'angel"
    and selfOrigin actsByWill alreadyGood formerlyEvil creatorGives :: "'angel \<Rightarrow> bool"
  assumes first: "\<not> alreadyGood holy"
    and agency: "\<forall>p. selfOrigin p \<longrightarrow> actsByWill p"
    and cases: "\<forall>p. selfOrigin p \<longrightarrow> actsByWill p \<longrightarrow> alreadyGood p \<or> formerlyEvil p"
    and noGoodFromEvil: "\<forall>p. formerlyEvil p \<longrightarrow> \<not> selfOrigin p"
    and source: " selfOrigin holy \<or> creatorGives holy"
  shows "\<not> selfOrigin holy \<and> creatorGives holy"
  using assms by metis

lemma augustines_two_accounts_of_the_fallen_leave_the_initial_measure_of_grace_open_while_agreeing_on_the_persevering_angels_further_good:
  fixes lesser equalStart :: "'account"
    and fallenGift holyGift :: "'account \<Rightarrow> nat"
    and perseveres receivesHelp :: "'account \<Rightarrow> bool"
  assumes difference: "fallenGift lesser < holyGift lesser"
    and equality: "fallenGift equalStart = holyGift equalStart"
    and steadfast: "perseveres lesser \<and> perseveres equalStart"
    and assistance: "receivesHelp equalStart"
  shows "(perseveres lesser \<and> fallenGift lesser \<noteq> holyGift lesser) \<and> (perseveres equalStart \<and> fallenGift equalStart = holyGift equalStart \<and> receivesHelp equalStart) \<and> lesser \<noteq> equalStart \<and> \<not> (\<forall>x. perseveres x \<longrightarrow> fallenGift x < holyGift x)"
proof -
 have unequal: "fallenGift lesser \<noteq> holyGift lesser" using difference by simp
 have separate: "lesser \<noteq> equalStart" using difference equality by auto
 show ?thesis using unequal separate steadfast equality assistance by auto
qed

lemma the_two_orders_of_angelic_rank_follow_the_apportionment_of_gifts_in_the_masters_comparison:
  fixes lower higher :: "'angel"
    and subtlety acuity :: "'angel \<Rightarrow> nat"
    and allotted :: "'angel \<Rightarrow> 'gift"
    and measure :: "'gift \<Rightarrow> nat"
    and dignity :: "'angel \<Rightarrow> nat"
  assumes natural: "subtlety lower < subtlety higher \<and> acuity lower < acuity higher"
    and apportionment: "\<forall>x y. subtlety x < subtlety y \<longrightarrow> acuity x < acuity y \<longrightarrow> measure (allotted x) < measure (allotted y)"
    and ranks: "\<forall>x y. measure (allotted x) < measure (allotted y) \<longrightarrow> dignity x < dignity y"
  shows "(measure (allotted lower) < measure (allotted higher) \<and> dignity lower < dignity higher) \<and> allotted lower \<noteq> allotted higher \<and> \<not> dignity higher < dignity lower"
proof -
 have gifts: "measure (allotted lower) < measure (allotted higher)" using natural apportionment by blast
 have orderRank: "dignity lower < dignity higher" using ranks gifts by blast
 have different: "allotted lower \<noteq> allotted higher" using gifts by auto
 show ?thesis using gifts orderRank different by auto
qed

lemma the_serpents_created_goodness_and_later_hostility_give_distinct_stages_without_fixing_the_measure_between_them:
  fixes creation fall :: "'stage"
    and good hostile :: "'stage \<Rightarrow> bool"
    and ticks :: "nat"
  assumes original: "good creation"
    and turned: "hostile fall"
    and opposed: "\<forall>t. good t \<longrightarrow> \<not> hostile t"
    and positive: "0 < ticks"
  shows "creation \<noteq> fall \<and> \<not> (\<forall>t. hostile t) \<and> (\<exists>clock::'stage \<Rightarrow> nat. clock creation = 0 \<and> clock fall = ticks \<and> clock creation < clock fall)"
proof -
 note onset = an_angel_who_falls_from_goodness_cannot_have_been_evil_throughout[where before=creation and after=fall and good=good and evil=hostile, OF original turned opposed]
 let ?clock = "\<lambda>t. if t = creation then 0 else ticks"
 have start: "?clock creation = 0" by simp
 have finish: "?clock fall = ticks" using onset by auto
 have ordered: "?clock creation < ?clock fall" using positive start finish by simp
 have example: "\<exists>clock. clock creation = 0 \<and> clock fall = ticks \<and> clock creation < clock fall"
   by (intro exI[of _ ?clock]) (use start finish ordered in blast)
 show ?thesis using onset example by blast
qed

lemma the_serpents_walk_after_the_curse_and_the_sin_of_the_first_humans_are_predicates_acquired_after_their_creation:
  fixes serpent humanPair :: "'creature"
    and created fell :: "'creature \<Rightarrow> 'stage"
    and hostile :: "'stage \<Rightarrow> bool"
    and sins creeps :: "'creature \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes first: "\<not> sins humanPair (created humanPair)"
    and humanFall: "sins humanPair (fell humanPair)"
    and beforeCurse: "\<not> creeps serpent (created serpent)"
    and afterCurse: "creeps serpent (fell serpent)"
    and laterHostile: "hostile (fell serpent)"
    and original: "\<not> hostile (created serpent)"
  shows "created humanPair \<noteq> fell humanPair \<and> created serpent \<noteq> fell serpent \<and> \<not> (\<forall>x t. creeps x t \<longrightarrow> creeps x (created x)) \<and> (hostile (fell serpent) \<and> \<not> (\<forall>t. hostile t))"
proof -
 have humans: "created humanPair \<noteq> fell humanPair" using first humanFall by auto
 have snake: "created serpent \<noteq> fell serpent" using beforeCurse afterCurse by auto
 show ?thesis using humans snake beforeCurse afterCurse laterHostile original by blast
qed

lemma having_every_angelic_endowment_in_common_leaves_open_equality_in_each_of_the_three_respects:
  fixes lower higher :: "'angel"
    and aspect :: "'aspect"
  assumes distinct: "lower \<noteq> higher"
  shows "(\<exists>measure::'angel \<Rightarrow> 'aspect \<Rightarrow> nat. (\<forall>p k. 0 < measure p k) \<and> (\<forall>p k. measure p k = measure lower k)) \<and> (\<exists>measure::'angel \<Rightarrow> 'aspect \<Rightarrow> nat. (\<forall>p k. 0 < measure p k) \<and> measure lower aspect < measure higher aspect \<and> (\<forall>p k. k \<noteq> aspect \<longrightarrow> measure p k = measure lower k))"
proof -
 have uniform: "\<exists>measure::'angel \<Rightarrow> 'aspect \<Rightarrow> nat. (\<forall>p k. 0 < measure p k) \<and> (\<forall>p k. measure p k = measure lower k)"
   by (intro exI[of _ "\<lambda>p k. 1"]) simp
 let ?scale = "\<lambda>p k. if p = higher \<and> k = aspect then 2::nat else 1"
 have varied: "(\<forall>p k. 0 < ?scale p k) \<and> ?scale lower aspect < ?scale higher aspect \<and> (\<forall>p k. k \<noteq> aspect \<longrightarrow> ?scale p k = ?scale lower k)"
   using distinct by simp
 show ?thesis
   apply (rule conjI[OF uniform])
   apply (rule exI[of _ ?scale])
   using varied by assumption
qed

lemma a_difference_of_facility_grounded_in_nature_and_knowledge_requires_a_difference_in_at_least_one_ground_without_compelling_either_choice:
  fixes lower higher :: "'angel"
    and vigor acuity facility :: "'angel \<Rightarrow> nat"
    and mayGood mayEvil fixedGood fixedEvil :: "'angel \<Rightarrow> bool"
  assumes measure: "\<forall>x y. vigor x = vigor y \<longrightarrow> acuity x = acuity y \<longrightarrow> facility x = facility y"
    and difference: "facility lower < facility higher"
    and canGood: "mayGood lower"
    and canEvil: "mayEvil lower"
    and constraintGood: "\<forall>p. fixedGood p \<longrightarrow> \<not> mayEvil p"
    and constraintEvil: "\<forall>p. fixedEvil p \<longrightarrow> \<not> mayGood p"
  shows "(vigor lower \<noteq> vigor higher \<or> acuity lower \<noteq> acuity higher) \<and> (\<not> fixedGood lower \<and> \<not> fixedEvil lower) \<and> \<not> (\<forall>x y. facility x < facility y \<longrightarrow> fixedGood x \<or> fixedEvil x)"
proof -
 note freedom = unequal_natural_facility_does_not_make_a_lesser_angel_act_by_necessity[where lesser=lower and higher=higher and facility=facility and mayGood=mayGood and mayEvil=mayEvil and fixedGood=fixedGood and fixedEvil=fixedEvil, OF difference canGood canEvil constraintGood constraintEvil]
 have distinct: "facility lower \<noteq> facility higher" using difference by simp
 have ground: "vigor lower \<noteq> vigor higher \<or> acuity lower \<noteq> acuity higher" using distinct measure by blast
 show ?thesis using freedom ground by blast
qed

lemma knowledge_of_the_order_of_created_endowments_does_not_determine_their_exact_measures:
  fixes sample :: "'angel"
    and amount :: "'angel \<Rightarrow> nat"
  assumes possessed: "\<forall>p. 0 < amount p"
  shows "\<exists>other::'angel \<Rightarrow> nat. (\<forall>p. 0 < amount p \<and> 0 < other p) \<and> (\<forall>x y. amount x < amount y \<longleftrightarrow> other x < other y) \<and> (\<forall>p. amount p \<noteq> other p) \<and> other sample \<noteq> amount sample"
proof -
 let ?other = "\<lambda>p. Suc (amount p)"
 have remain: "\<forall>p. 0 < amount p \<and> 0 < ?other p" using possessed by simp
 have same: "\<forall>x y. (amount x < amount y) = (?other x < ?other y)" by simp
 have distinct: "\<forall>p. amount p \<noteq> ?other p" by simp
 show ?thesis using remain same distinct by (intro exI[of _ ?other]) simp
qed

end
