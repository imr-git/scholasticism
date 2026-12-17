theory Affection_Without_Organic_Alteration
  imports Moral_Passivity
begin

lemma loving_union_with_the_divine_can_ground_the_extended_name_of_passion:
  fixes hierotheus :: "'person"
    and divine :: "'good"
    and loves united :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and affection bodilyAlteration :: "'person \<Rightarrow> bool"
  assumes love: "loves hierotheus divine"
    and union: "(\<forall> p. loves p divine \<longrightarrow> united p divine)"
    and nameFromLove: "(\<forall> p. united p divine \<longrightarrow> affection p)"
    and incorporealMode: "\<not> bodilyAlteration hierotheus"
  shows "united hierotheus divine \<and> affection hierotheus \<and> \<not> ((\<forall> p. affection p \<longrightarrow> bodilyAlteration p))"
using assms by blast

lemma a_stronger_object_can_meet_a_less_susceptible_recipient:
  fixes strong weak highThreshold lowThreshold :: "nat"
  assumes firstStrength: "strong = 2"
    and secondStrength: "weak = 1"
    and firstThreshold: "highThreshold = 3"
    and secondThreshold: "lowThreshold = 1"
  shows "weak < strong \<and> lowThreshold \<le> weak \<and> \<not> highThreshold \<le> strong \<and> \<not> ((\<forall> (a::nat) b i j. a < b \<longrightarrow> i \<le> a \<longrightarrow> j \<le> b))"
proof -
  have fails: "\<not> (\<forall> (a::nat) b i j. a < b \<longrightarrow> i \<le> a \<longrightarrow> j \<le> b)"
  proof
    assume rule: "\<forall> (a::nat) b i j. a < b \<longrightarrow> i \<le> a \<longrightarrow> j \<le> b"
    from rule[rule_format, of 1 2 1 3] show False by simp
  qed
  show ?thesis using assms fails by simp
qed

lemma apprehending_an_apparent_good_can_move_sensitive_appetite_without_its_being_a_real_good:
  fixes apparent :: "'object"
    and looksGood actuallyGood :: "'object \<Rightarrow> bool"
    and desire :: "'episode"
    and movedBy :: "'episode \<Rightarrow> 'object \<Rightarrow> bool"
    and sensory :: "'episode \<Rightarrow> bool"
    and sensitivePassion :: "'episode \<Rightarrow> bool"
  assumes appearance: "looksGood apparent"
    and mistake: "\<not> actuallyGood apparent"
    and attraction: "movedBy desire apparent"
    and appetite: "sensory desire"
    and account: "(\<forall> e g. sensory e \<longrightarrow> movedBy e g \<longrightarrow> looksGood g \<longrightarrow> sensitivePassion e)"
  shows "sensitivePassion desire \<and> \<not> ((\<forall> e g. sensitivePassion e \<longrightarrow> movedBy e g \<longrightarrow> actuallyGood g))"
using assms by blast

lemma requiring_an_organic_change_and_happening_alongside_one_have_different_extensions:
  fixes will sensitive :: "'power"
    and act :: "'act"
    and organRequired properPassion :: "'power \<Rightarrow> bool"
    and exercise :: "'act \<Rightarrow> 'power \<Rightarrow> bool"
    and accompanied :: "'act \<Rightarrow> bool"
  assumes intellectual: "\<not> organRequired will"
    and organic: "organRequired sensitive"
    and proper: "(\<forall> f. properPassion f \<longrightarrow> organRequired f)"
    and volition: "exercise act will"
    and concurrent: "accompanied act"
  shows "organRequired sensitive \<and> \<not> properPassion will \<and> \<not> ((\<forall> a f. exercise a f \<longrightarrow> accompanied a \<longrightarrow> organRequired f))"
proof -
  have distinction: "organRequired sensitive \<and> \<not> properPassion will"
    by (rule proper_passion_requires_an_organic_change[where organChangeRequired=organRequired and properPassion=properPassion and will=will and sensitive=sensitive, OF intellectual organic proper])
  show ?thesis using distinction intellectual volition concurrent by blast
qed

lemma the_angel_can_bring_about_an_effect_named_from_human_passion_without_the_corresponding_distress:
  fixes angel :: "'agent"
    and punishes aids angry distressed :: "'agent \<Rightarrow> bool"
    and receivesAngerName receivesMercyName :: "'agent \<Rightarrow> bool"
  assumes sentence: "punishes angel"
    and aid: "aids angel"
    and withoutAnger: "\<not> angry angel"
    and withoutDistress: "\<not> distressed angel"
    and firstLikeness: "(\<forall> a. punishes a \<longrightarrow> receivesAngerName a)"
    and secondLikeness: "(\<forall> a. aids a \<longrightarrow> receivesMercyName a)"
  shows "(receivesAngerName angel \<and> receivesMercyName angel) \<and> \<not> ((\<forall> a. receivesAngerName a \<longrightarrow> angry a)) \<and> \<not> ((\<forall> a. receivesMercyName a \<longrightarrow> distressed a))"
using assms by blast

lemma doing_an_act_and_undergoing_an_affection_require_different_warrants:
  fixes performer mystic :: "'person"
    and performs experiences :: "'person \<Rightarrow> bool"
  assumes deed: "performs performer"
    and countercase: "\<not> experiences performer"
    and union: "experiences mystic"
  shows "((\<exists> p. performs p \<and> \<not> experiences p)) \<and> performer \<noteq> mystic \<and> \<not> ((\<forall> p. performs p \<longrightarrow> experiences p))"
using assms by blast

end
