theory Why_The_Act_Is_Willed_And_What_Its_Intention_Measures
  imports Moral_Good_Will
begin

lemma a_later_dedication_can_give_the_reason_for_a_renewed_willing_alone:
  fixes original newAim renewal :: "'stage"
    and before givesReason :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes sequence: "before original newAim"
    and causalOrder: "(\<forall> x y. givesReason x y \<longrightarrow> before x y)"
    and asymmetric: "(\<forall> x y. before x y \<longrightarrow> \<not> before y x)"
    and renewed: "givesReason newAim renewal"
  shows "\<not> givesReason newAim original \<and> givesReason newAim renewal \<and> original \<noteq> renewal"
proof -
  have h: "\<not> givesReason newAim original" by (rule later_intention_does_not_retroactively_inform[where before=before and givesReason=givesReason and original=original and later=newAim, OF sequence causalOrder asymmetric])
  show ?thesis using h renewed by auto
qed

lemma a_causally_prior_end_enters_the_description_under_which_fasting_is_willed:
  fixes devout vain :: "'choice"
    and fasting forGod forPraise :: "'choice \<Rightarrow> bool"
    and description :: "'choice \<Rightarrow> 'aspect"
  assumes work: "fasting devout \<and> fasting vain"
    and grounds: "forGod devout \<and> forPraise vain"
    and distinguish: "(\<forall> a b. forGod a \<longrightarrow> forPraise b \<longrightarrow> description a \<noteq> description b)"
  shows "(fasting devout \<and> fasting vain) \<and> description devout \<noteq> description vain \<and> \<not> ((\<forall> a b. fasting a \<longrightarrow> fasting b \<longrightarrow> description a = description b))"
using assms by blast

lemma a_good_end_and_a_good_deed_can_each_occur_in_a_defective_choice:
  fixes donor thief :: "'choice"
    and rightDeed rightAim rightWill :: "'choice \<Rightarrow> bool"
  assumes praise: "rightDeed donor \<and> \<not> rightAim donor"
    and alms: "\<not> rightDeed thief \<and> rightAim thief"
    and integrity: "(\<forall> c. rightWill c \<longleftrightarrow> rightDeed c \<and> rightAim c)"
  shows "(\<not> rightWill donor \<and> \<not> rightWill thief) \<and> \<not> ((\<forall> c. rightDeed c \<longrightarrow> rightWill c)) \<and> \<not> ((\<forall> c. rightAim c \<longrightarrow> rightWill c))"
using assms by blast

lemma reward_for_the_givers_intention_bears_on_the_goodness_of_the_willing:
  fixes gift :: "'deed"
    and motive :: "'end"
    and rewardsOnAccountOf goodInRespectOf :: "'deed \<Rightarrow> 'end \<Rightarrow> bool"
  assumes acknowledged: "rewardsOnAccountOf gift motive"
    and theological: "(\<forall> a e. rewardsOnAccountOf a e \<longrightarrow> goodInRespectOf a e)"
  shows "(\<exists> e. rewardsOnAccountOf gift e \<and> goodInRespectOf gift e)"
using assms by blast

lemma ten_pounds_do_not_meet_a_hundred_pound_price:
  "(10::nat) < 100 \<and> \<not> (\<exists>change::nat. 10 = 100 + change)"
  by arith

lemma an_impeded_road_to_rome_limits_execution_even_with_a_fitting_means:
  fixes route :: "'plan"
    and intends proportionate blocked arrives :: "'plan \<Rightarrow> bool"
  assumes destination: "intends route"
    and apt: "proportionate route"
    and obstacle: "blocked route"
    and prevents: "(\<forall> r. blocked r \<longrightarrow> \<not> arrives r)"
  shows "(intends route \<and> proportionate route \<and> \<not> arrives route) \<and> \<not> ((\<forall> r. intends r \<longrightarrow> arrives r))"
proof -
  have h: "\<not> (\<forall>r. intends r \<longrightarrow> arrives r)" by (rule intended_magnitude_does_not_ensure_execution[where intends=intends and obstructed=blocked and reaches=arrives and journey=route, OF destination obstacle prevents])
  show ?thesis using h destination apt prevents obstacle by blast
qed

lemma intense_desire_for_health_can_motivate_a_weaker_desire_to_take_the_medicine:
  fixes health medicine :: "'object"
    and strength :: "'object \<Rightarrow> nat"
    and moves :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes therapy: "moves health medicine"
    and reluctance: "strength medicine < strength health"
  shows "(moves health medicine \<and> strength medicine < strength health) \<and> \<not> ((\<forall> a b. moves a b \<longrightarrow> strength a \<le> strength b))"
using therapy reluctance by fastforce

lemma wanting_to_act_intensely_does_not_supply_the_intensity_that_measures_merit:
  fixes agent :: "'person"
    and intended exercised measureOfMerit :: "'person \<Rightarrow> nat"
  assumes fallsShort: "exercised agent < intended agent"
    and measure: "(\<forall> a. measureOfMerit a = exercised a)"
  shows "measureOfMerit agent < intended agent \<and> \<not> ((\<forall> a. measureOfMerit a = intended a))"
using fallsShort measure by fastforce

lemma the_intention_can_be_judged_even_when_the_good_it_aims_at_is_not_accomplished:
  fixes illChosen malicious :: "'choice"
    and goodAim acceptableMeans goodWill aimConsidered :: "'choice \<Rightarrow> bool"
  assumes caseOfMeans: "goodAim illChosen \<and> \<not> acceptableMeans illChosen"
    and caseOfAim: "\<not> goodAim malicious"
    and judges: "(\<forall> c. goodAim c \<longrightarrow> aimConsidered c)"
    and requiresBoth: "(\<forall> c. goodWill c \<longrightarrow> acceptableMeans c \<and> goodAim c)"
  shows "(aimConsidered illChosen \<and> \<not> goodWill illChosen) \<and> \<not> goodWill malicious \<and> \<not> ((\<forall> c. goodAim c \<longrightarrow> goodWill c))"
using assms by blast

end
