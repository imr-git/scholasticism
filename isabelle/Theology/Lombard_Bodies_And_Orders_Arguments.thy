theory Lombard_Bodies_And_Orders_Arguments
  imports Lombard_Angelic_Grace_And_Power_Arguments
begin

lemma using_a_bodily_sign_does_not_establish_a_permanent_body_of_the_messenger:
  fixes angel :: "'messenger"
    and mission afterward :: "'time"
    and usesBody :: "'messenger \<Rightarrow> 'time \<Rightarrow> bool"
  assumes visible: "usesBody angel mission"
    and dismissed: "\<not> usesBody angel afterward"
  shows "\<not> (\<forall>a t. usesBody a t \<longrightarrow> (\<forall>u. usesBody a u))"
  using assms by metis

lemma operation_in_a_mind_does_not_imply_substantial_indwelling_by_a_fallen_spirit:
  fixes fallen :: "'agent"
    and soul :: "'soul"
    and influences fillsSubstantially :: "'agent \<Rightarrow> 'soul \<Rightarrow> bool"
    and creator :: "'agent \<Rightarrow> bool"
  assumes effect: "influences fallen soul"
    and created: "\<not> creator fallen"
    and exclusive: "\<forall>a x. fillsSubstantially a x \<longrightarrow> creator a"
  shows "influences fallen soul \<and> \<not> fillsSubstantially fallen soul"
  using assms by metis

lemma a_gift_that_names_one_order_can_belong_to_another_order:
  fixes cherub seraph :: "'order"
    and knowledge :: "'gift"
    and has namedFor :: "'order \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes name: "namedFor cherub knowledge"
    and share: "has seraph knowledge"
    and different: "seraph \<noteq> cherub"
  shows "namedFor cherub knowledge \<and> \<not> (\<forall>a. has a knowledge \<longrightarrow> a = cherub)"
  using assms by metis

lemma superiority_to_lower_orders_does_not_entail_superiority_to_every_order:
  fixes seraph cherub lower :: "nat"
  assumes superior: "cherub < seraph"
    and aboveLower: "lower < cherub"
  shows "lower < cherub \<and> \<not> (seraph \<le> cherub)"
  using assms by linarith

lemma one_heavenly_order_can_include_members_with_unequal_dignity:
  fixes first second :: "'spirit"
    and order :: "'spirit \<Rightarrow> 'order"
    and dignity :: "'spirit \<Rightarrow> nat"
  assumes shared: "order first = order second"
    and unequal: "dignity first < dignity second"
  shows "\<not> (\<forall>a b. order a = order b \<longrightarrow> dignity a = dignity b)"
proof
  assume equalized: "\<forall>a b. order a = order b \<longrightarrow> dignity a = dignity b"
  have "dignity first = dignity second" using equalized shared by blast
  with unequal show False by simp
qed

lemma restoring_within_existing_orders_need_not_add_a_tenth_order:
  fixes rank :: "'person \<Rightarrow> 'order"
    and ranksBefore :: "'order \<Rightarrow> bool"
    and enters :: "'person \<Rightarrow> bool"
  assumes distribution: "\<forall>p. enters p \<longrightarrow> ranksBefore (rank p)"
  shows "\<not> (\<exists>p. enters p \<and> \<not> ranksBefore (rank p))"
  using assms by metis

lemma freedom_from_numerical_loss_gives_a_lower_bound_without_an_exact_count_of_the_saved:
  fixes fallen replacement additional :: "nat"
  assumes restoration: "replacement = fallen"
  shows "fallen \<le> replacement + additional \<and> (replacement + additional = fallen \<longleftrightarrow> additional = 0)"
  using restoration by auto

lemma the_rank_assigned_to_cherubim_depends_on_the_priority_given_to_knowledge_over_judgment:
  fixes cherubim thrones :: "'order"
    and knowledge judgmentGift :: "'gift"
    and distinctive :: "'order \<Rightarrow> 'gift"
    and forms :: "'gift \<Rightarrow> 'gift \<Rightarrow> bool"
    and rank :: "'gift \<Rightarrow> nat"
  assumes wisdom: "distinctive cherubim = knowledge"
    and bench: "distinctive thrones = judgmentGift"
    and informs: "forms knowledge judgmentGift"
    and valuation: "\<forall>x y. forms x y \<longrightarrow> rank y < rank x"
  shows "rank (distinctive thrones) < rank (distinctive cherubim) \<and> cherubim \<noteq> thrones"
  using wisdom bench informs valuation by (metis less_irrefl)

lemma the_number_of_steadfast_angels_and_the_number_of_fallen_angels_determine_distinct_counting_rules:
  fixes remaining fallen saved :: "nat"
  assumes gregory: "saved = remaining"
  shows "(saved = fallen \<longleftrightarrow> remaining = fallen) \<and> remaining + saved = remaining + remaining \<and> (\<forall>extra. fallen \<le> fallen + extra \<and> (fallen + extra = fallen \<longleftrightarrow> extra = 0))"
proof -
  have rest: "\<forall>extra :: nat. fallen \<le> fallen + extra \<and> (fallen + extra = fallen \<longleftrightarrow> extra = 0)"
  proof
    fix extra :: nat
    show "fallen \<le> fallen + extra \<and> (fallen + extra = fallen \<longleftrightarrow> extra = 0)"
      by (rule freedom_from_numerical_loss_gives_a_lower_bound_without_an_exact_count_of_the_saved[where fallen=fallen and replacement=fallen and additional=extra]) simp
  qed
  show ?thesis using gregory rest by simp
qed

lemma the_corporeal_school_can_distinguish_a_persistent_subtle_body_from_a_temporary_visible_covering:
  fixes messenger :: "'spirit"
    and mission afterMission :: "'stage"
    and subtleBody wearsCover visible :: "'spirit \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes goodSpirit: "\<forall>t. subtleBody messenger t"
    and clothed: "wearsCover messenger mission"
    and removed: "\<not> wearsCover messenger afterMission"
    and appearance: "\<forall>t. visible messenger t \<longleftrightarrow> wearsCover messenger t"
  shows "(subtleBody messenger mission \<and> visible messenger mission) \<and> (subtleBody messenger afterMission \<and> \<not> visible messenger afterMission) \<and> \<not> (\<forall>a t. wearsCover a t \<longrightarrow> (\<forall>u. wearsCover a u))"
proof -
 have temporary: "\<not> (\<forall>a t. wearsCover a t \<longrightarrow> (\<forall>u. wearsCover a u))"
  by (rule using_a_bodily_sign_does_not_establish_a_permanent_body_of_the_messenger[where angel=messenger and mission=mission and afterward=afterMission and usesBody=wearsCover, OF clothed removed])
 show ?thesis using goodSpirit appearance clothed removed temporary by blast
qed

lemma augustines_conditional_accommodation_of_aerial_creatures_to_genesis_does_not_assert_the_hypothesis:
  fixes grant suspend :: "'reading"
    and acceptAerial birdsFromWater consistent :: "'reading \<Rightarrow> bool"
  assumes concession: "acceptAerial grant"
    and suspension: "\<not> acceptAerial suspend"
    and scripture: "\<forall>w. birdsFromWater w"
    and reconciliation: "\<forall>w. birdsFromWater w \<longrightarrow> acceptAerial w \<longrightarrow> consistent w"
  shows "(acceptAerial grant \<and> birdsFromWater grant \<and> consistent grant) \<and> (birdsFromWater suspend \<and> \<not> acceptAerial suspend) \<and> \<not> (\<forall>w. birdsFromWater w \<longrightarrow> (acceptAerial w \<longrightarrow> consistent w) \<longrightarrow> acceptAerial w)"
  using assms by metis

lemma expulsion_from_one_heart_need_not_end_influence_elsewhere_or_imply_substantial_entry:
  fixes fallen :: "'agent"
    and firstSoul otherSoul :: "'soul"
    and influences fillsSubstantially :: "'agent \<Rightarrow> 'soul \<Rightarrow> bool"
    and creator :: "'agent \<Rightarrow> bool"
    and permitted :: "'agent \<Rightarrow> 'soul \<Rightarrow> bool"
  assumes outside: "\<not> creator fallen"
    and guarded: "\<not> permitted fallen firstSoul"
    and condition: "\<forall>a x. influences a x \<longrightarrow> permitted a x"
    and otherEffect: "influences fallen otherSoul"
    and exclusive: "\<forall>a x. fillsSubstantially a x \<longrightarrow> creator a"
  shows "(\<not> influences fallen firstSoul \<and> influences fallen otherSoul) \<and> firstSoul \<noteq> otherSoul \<and> \<not> fillsSubstantially fallen otherSoul"
proof -
 have otherEffectPair: "influences fallen otherSoul \<and> \<not> fillsSubstantially fallen otherSoul"
  by (rule operation_in_a_mind_does_not_imply_substantial_indwelling_by_a_fallen_spirit[where fallen=fallen and soul=otherSoul and influences=influences and fillsSubstantially=fillsSubstantially and creator=creator, OF otherEffect outside exclusive])
 show ?thesis using otherEffectPair condition guarded by metis
qed

lemma the_title_lord_leaves_the_person_open_where_the_voice_naming_my_son_identifies_the_father:
  fixes father son spirit :: "'person"
    and utterance :: "'voice"
    and lord :: "'person \<Rightarrow> bool"
    and speaksAsFather makesVoice :: "'person \<Rightarrow> 'voice \<Rightarrow> bool"
  assumes common: "lord father \<and> lord son"
    and distinct: "father \<noteq> son"
    and message: "speaksAsFather father utterance"
    and relation: "\<forall>p. speaksAsFather p utterance \<longrightarrow> p = father"
    and cooperation: "makesVoice father utterance \<and> makesVoice son utterance \<and> makesVoice spirit utterance"
  shows "(lord father \<and> lord son \<and> father \<noteq> son) \<and> (speaksAsFather father utterance \<and> \<not> speaksAsFather son utterance) \<and> makesVoice spirit utterance \<and> \<not> (\<forall>p. makesVoice p utterance \<longrightarrow> speaksAsFather p utterance)"
  using assms by metis

lemma two_proposed_modes_of_an_angelic_appearance_presuppose_an_owned_body_without_deciding_between_them:
  fixes clothing transformation freshSign :: "'case"
    and takesCover changesOwn hasOwnBody realAppearance :: "'case \<Rightarrow> bool"
  assumes garment: "takesCover clothing \<and> \<not> changesOwn clothing"
    and change: "changesOwn transformation \<and> \<not> takesCover transformation"
    and preservation: "\<forall>x. takesCover x \<longrightarrow> hasOwnBody x"
    and alteration: "\<forall>x. changesOwn x \<longrightarrow> hasOwnBody x"
    and effects: "realAppearance clothing \<and> realAppearance transformation"
    and alternative: "realAppearance freshSign \<and> \<not> hasOwnBody freshSign"
  shows "(hasOwnBody clothing \<and> hasOwnBody transformation) \<and> (\<not> (\<forall>x. realAppearance x \<longrightarrow> takesCover x) \<and> \<not> (\<forall>x. realAppearance x \<longrightarrow> changesOwn x)) \<and> \<not> (\<forall>x. realAppearance x \<longrightarrow> hasOwnBody x)"
  using assms by metis

lemma the_immutability_of_divine_essence_distinguishes_it_from_the_visible_form_in_either_angelic_hypothesis:
  fixes garment transformed god :: "'reality"
    and visible mutable :: "'reality \<Rightarrow> bool"
  assumes first: "visible garment"
    and second: "visible transformed"
    and sensible: "\<forall>x. visible x \<longrightarrow> mutable x"
    and immutable: "\<not> mutable god"
  shows "(garment \<noteq> god \<and> transformed \<noteq> god) \<and> \<not> visible god \<and> \<not> (\<exists>x. visible x \<and> x = god)"
proof -
 have g: "garment \<noteq> god \<and> \<not> visible god"
   by (rule visible_form_is_distinct_from_divine_essence[where form=garment and god=god and visible=visible and mutable=mutable, OF first sensible immutable])
 have t: "transformed \<noteq> god \<and> \<not> visible god"
   by (rule visible_form_is_distinct_from_divine_essence[where form=transformed and god=god and visible=visible and mutable=mutable, OF second sensible immutable])
 show ?thesis using g t by blast
qed

lemma the_gospels_report_of_entry_into_a_person_does_not_itself_identify_substantial_entry_into_the_mind:
  fixes demon :: "'agent"
    and soul :: "'soul"
    and reportedEntry influences fillsSubstantially :: "'agent \<Rightarrow> 'soul \<Rightarrow> bool"
    and creator :: "'agent \<Rightarrow> bool"
  assumes account: "reportedEntry demon soul"
    and oppression: "influences demon soul"
    and creature: "\<not> creator demon"
    and exclusive: "\<forall>a x. fillsSubstantially a x \<longrightarrow> creator a"
  shows "(reportedEntry demon soul \<and> influences demon soul \<and> \<not> fillsSubstantially demon soul) \<and> \<not> (\<forall>a x. reportedEntry a x \<longrightarrow> fillsSubstantially a x)"
proof -
 have distinction: "influences demon soul \<and> \<not> fillsSubstantially demon soul"
   by (rule operation_in_a_mind_does_not_imply_substantial_indwelling_by_a_fallen_spirit[where fallen=demon and soul=soul and influences=influences and fillsSubstantially=fillsSubstantially and creator=creator, OF oppression creature exclusive])
 show ?thesis using distinction account by blast
qed

lemma bedes_readings_tempted_and_filled_converge_on_the_instigation_of_ananias:
  fixes ananias :: "'case"
    and tempted filled :: "'reading"
    and describes :: "'reading \<Rightarrow> 'case \<Rightarrow> bool"
    and instigated substantiallyFilled :: "'case \<Rightarrow> bool"
  assumes variants: "tempted \<noteq> filled"
    and deception: "instigated ananias"
    and first: "\<forall>x. instigated x \<longrightarrow> describes tempted x"
    and second: "\<forall>x. instigated x \<longrightarrow> describes filled x"
    and createdAgent: "\<not> substantiallyFilled ananias"
  shows "(tempted \<noteq> filled \<and> describes tempted ananias \<and> describes filled ananias) \<and> \<not> (\<forall>x. describes filled x \<longrightarrow> substantiallyFilled x)"
  using assms by metis

lemma an_attempt_to_impede_pauls_teaching_is_distinct_from_a_harmful_outcome_in_the_viper_figure:
  fixes viper :: "'case"
    and strikes handHarmed seeksToHinder teachingHindered :: "'case \<Rightarrow> bool"
  assumes assault: "strikes viper"
    and unhurt: "\<not> handHarmed viper"
    and figure: "\<forall>x. strikes x \<longrightarrow> seeksToHinder x"
    and completion: "\<forall>x. teachingHindered x \<longrightarrow> handHarmed x"
  shows "(seeksToHinder viper \<and> \<not> teachingHindered viper) \<and> \<not> (\<forall>x. seeksToHinder x \<longrightarrow> teachingHindered x)"
  using assms by metis

lemma the_argument_from_fallen_principalities_to_prior_orders_requires_a_rule_from_the_retained_name_to_prior_membership:
  fixes fallenPrince fallenPower :: "'spirit"
    and principality power :: "'order"
    and named wasMember :: "'spirit \<Rightarrow> 'order \<Rightarrow> bool"
    and existedBeforeFall :: "'order \<Rightarrow> bool"
  assumes pauline: "named fallenPrince principality \<and> named fallenPower power"
    and membership: "\<forall>x rankName. wasMember x rankName \<longrightarrow> existedBeforeFall rankName"
  shows "(\<forall>x rankName. named x rankName \<longrightarrow> wasMember x rankName) \<longrightarrow> existedBeforeFall principality \<and> existedBeforeFall power"
  using assms by blast

lemma the_counterfactual_grant_if_they_had_stood_explains_the_title_without_actual_prior_membership:
  fixes initial :: "'stage"
    and rebel :: "'spirit"
    and rank :: "'order"
    and suited commonGift orderEstablished :: "'stage \<Rightarrow> bool"
    and named wouldReceiveIfSteadfast actualMember :: "'spirit \<Rightarrow> 'order \<Rightarrow> bool"
  assumes nature: "suited initial"
    and beforeGrace: "\<not> commonGift initial"
    and constitution: "\<forall>t. orderEstablished t \<longrightarrow> commonGift t"
    and counterfactual: "wouldReceiveIfSteadfast rebel rank"
    and naming: "\<forall>x rankName. wouldReceiveIfSteadfast x rankName \<longrightarrow> named x rankName"
    and membership: "\<forall>x rankName. actualMember x rankName \<longrightarrow> orderEstablished initial"
  shows "(suited initial \<and> \<not> orderEstablished initial) \<and> (named rebel rank \<and> \<not> actualMember rebel rank) \<and> \<not> (\<forall>x rankName. named x rankName \<longrightarrow> actualMember x rankName)"
proof -
 note earlier = natural_fitness_precedes_the_gracious_order[where initial=initial and suited=suited and commonGift=commonGift and orderEstablished=orderEstablished, OF nature beforeGrace constitution]
 show ?thesis using earlier counterfactual naming membership by blast
qed

lemma both_natural_comparisons_in_the_fuller_text_can_precede_the_gracious_constitution_of_an_order:
  fixes higher lower :: "'spirit"
    and initial :: "'stage"
    and subtlety discernment :: "'spirit \<Rightarrow> nat"
    and suited commonGift orderEstablished :: "'stage \<Rightarrow> bool"
  assumes first: "subtlety lower < subtlety higher"
    and second: "discernment lower < discernment higher"
    and nature: "suited initial"
    and beforeGrace: "\<not> commonGift initial"
    and constitution: "\<forall>s. orderEstablished s \<longrightarrow> commonGift s"
  shows "(subtlety lower < subtlety higher \<and> discernment lower < discernment higher) \<and> higher \<noteq> lower \<and> \<not> (discernment higher \<le> discernment lower) \<and> \<not> orderEstablished initial"
proof -
 note ranks = natural_fitness_precedes_the_gracious_order[where initial=initial and suited=suited and commonGift=commonGift and orderEstablished=orderEstablished, OF nature beforeGrace constitution]
 have unequal: "higher \<noteq> lower" using first by auto
 show ?thesis using first second ranks unequal by auto
qed


datatype angelic_choir = Lombard_Seraphim | Lombard_Cherubim | Lombard_Thrones | Lombard_Dominations |
  Lombard_Principalities | Lombard_Powers | Lombard_Virtues | Lombard_Archangels | Lombard_Angels

definition masters_ranking :: "angelic_choir list" where
 "masters_ranking = [Lombard_Seraphim, Lombard_Cherubim, Lombard_Thrones, Lombard_Dominations, Lombard_Principalities,
    Lombard_Powers, Lombard_Virtues, Lombard_Archangels, Lombard_Angels]"

definition dionysian_ranking :: "angelic_choir list" where
 "dionysian_ranking = [Lombard_Seraphim, Lombard_Cherubim, Lombard_Thrones, Lombard_Dominations, Lombard_Virtues,
    Lombard_Powers, Lombard_Principalities, Lombard_Archangels, Lombard_Angels]"

fun exchange_middle_and_lower :: "angelic_choir \<Rightarrow> angelic_choir" where
 "exchange_middle_and_lower Lombard_Principalities = Lombard_Virtues"
| "exchange_middle_and_lower Lombard_Virtues = Lombard_Principalities"
| "exchange_middle_and_lower other = other"

lemma the_nine_named_orders_agree_in_membership_but_principalities_and_virtues_exchange_places_in_the_two_lists:
  "length masters_ranking = 9 \<and> length dionysian_ranking = 9 \<and>
   (\<forall>x. x \<in> set masters_ranking \<and> x \<in> set dionysian_ranking) \<and>
   map exchange_middle_and_lower masters_ranking = dionysian_ranking \<and>
   masters_ranking ! 4 = Lombard_Principalities \<and> dionysian_ranking ! 4 = Lombard_Virtues \<and>
   masters_ranking ! 6 = Lombard_Virtues \<and> dionysian_ranking ! 6 = Lombard_Principalities"
proof -
 have named: "\<And>x. x \<in> set masters_ranking \<and> x \<in> set dionysian_ranking"
 proof -
  fix x :: angelic_choir
  show "x \<in> set masters_ranking \<and> x \<in> set dionysian_ranking"
   by (cases x) (simp_all add: masters_ranking_def dionysian_ranking_def)
 qed
 have lists: "length masters_ranking = 9 \<and> length dionysian_ranking = 9 \<and>
   map exchange_middle_and_lower masters_ranking = dionysian_ranking \<and>
   masters_ranking ! 4 = Lombard_Principalities \<and> dionysian_ranking ! 4 = Lombard_Virtues \<and>
   masters_ranking ! 6 = Lombard_Virtues \<and> dionysian_ranking ! 6 = Lombard_Principalities"
   by (simp add: masters_ranking_def dionysian_ranking_def eval_nat_numeral)
 show ?thesis using named lists by blast
qed

end
