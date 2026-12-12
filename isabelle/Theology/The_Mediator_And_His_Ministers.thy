theory The_Mediator_And_His_Ministers
  imports Lombard_Captivity_And_Agents_Of_Redemption_Arguments Worship_And_Mediation Aquinas_TertiaRedemption
begin

lemma prophetic_prefiguration_and_sacramental_ministry_can_depend_on_one_complete_reconciliation:
  fixes christ moses priest :: "'person"
    and perfect assists mediator prefigures dispenses :: "'person \<Rightarrow> bool"
  assumes passion: "perfect christ"
    and unique: "(\<forall> x. perfect x \<longrightarrow> x = christ)"
    and old: "prefigures moses"
    and newOffice: "dispenses priest"
    and preparation: "(\<forall> x. prefigures x \<longrightarrow> assists x)"
    and ministry: "(\<forall> x. dispenses x \<longrightarrow> assists x)"
    and named: "(\<forall> x. perfect x \<or> assists x \<longrightarrow> mediator x)"
    and former: "moses \<noteq> christ"
    and latter: "priest \<noteq> christ"
  shows "mediator christ \<and> (mediator moses \<and> \<not> perfect moses) \<and> (mediator priest \<and> \<not> perfect priest) \<and> \<not> ((\<forall> x. mediator x \<longrightarrow> perfect x))"
proof -
  have m: "mediator christ \<and> mediator moses \<and> \<not> perfect moses" by (rule unique_perfect_mediation_admits_ministerial_cooperation[where christ=christ and completes=perfect and assists=assists and minister=moses]) (use passion unique preparation old named former in blast)+
  have p: "mediator christ \<and> mediator priest \<and> \<not> perfect priest" by (rule unique_perfect_mediation_admits_ministerial_cooperation[where christ=christ and completes=perfect and assists=assists and minister=priest]) (use passion unique ministry newOffice named latter in blast)+
  with m show ?thesis by blast
qed

lemma an_angel_can_be_intermediate_in_rank_without_sharing_the_mortality_or_misery_of_the_humans_it_serves:
  fixes human angel divine :: "'profile"
    and rank :: "'profile \<Rightarrow> nat"
    and mortal blessed serves :: "'profile \<Rightarrow> bool"
  assumes below: "rank human < rank angel"
    and above: "rank angel < rank divine"
    and humanState: "mortal human \<and> \<not> blessed human"
    and angelState: "\<not> mortal angel \<and> blessed angel"
    and divineState: "\<not> mortal divine \<and> blessed divine"
    and ministry: "serves angel"
  shows "(rank human < rank angel \<and> rank angel < rank divine \<and> serves angel) \<and> ((mortal angel \<longleftrightarrow> mortal divine) \<and> (blessed angel \<longleftrightarrow> blessed divine)) \<and> \<not> ((mortal angel \<longleftrightarrow> mortal human) \<or> (blessed angel \<longleftrightarrow> blessed human))"
using assms by blast

lemma the_two_mixed_profiles_can_point_toward_opposite_ends:
  fixes fallen pilgrim passion risen god :: "'profile"
    and mortal blessed :: "'profile \<Rightarrow> bool"
  assumes fromHumans: "mortal pilgrim \<and> \<not> blessed pilgrim"
    and divine: "\<not> mortal god \<and> blessed god"
    and demon: "\<not> mortal fallen \<and> \<not> blessed fallen"
    and incarnate: "mortal passion \<and> blessed passion"
    and resurrection: "\<not> mortal risen \<and> blessed risen"
  shows "((mortal passion \<longleftrightarrow> mortal pilgrim) \<and> (blessed passion \<longleftrightarrow> blessed god)) \<and> ((mortal fallen \<longleftrightarrow> mortal god) \<and> (blessed fallen \<longleftrightarrow> blessed pilgrim)) \<and> passion \<noteq> risen \<and> risen \<noteq> fallen \<and> (blessed risen \<and> \<not> mortal risen)"
using assms by auto

lemma causing_the_faithful_to_intercede_does_not_make_the_spirit_a_middle_term_in_divine_rank:
  fixes spirit father believer :: "'person"
    and prayer :: "'act"
    and speaker :: "'act \<Rightarrow> 'person"
    and moves :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
    and degree :: "'person \<Rightarrow> 'rank"
    and between :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes groaning: "speaker prayer = believer"
    and gift: "moves spirit prayer"
    and persons: "believer \<noteq> spirit"
    and equal: "degree spirit = degree father"
    and interval: "(\<forall> a b. between a b \<longrightarrow> degree a \<noteq> degree b)"
  shows "((\<exists> a. moves spirit a \<and> speaker a \<noteq> spirit)) \<and> \<not> between spirit father \<and> \<not> ((\<forall> a x. moves x a \<longrightarrow> speaker a = x))"
using assms by metis

lemma the_self_offering_named_after_the_one_mediator_identifies_what_the_minister_does_not_supply:
  fixes christ father minister :: "'person"
    and offers :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and restores serves :: "'person \<Rightarrow> bool"
  assumes selfGift: "offers christ christ father"
    and efficacy: "(\<forall> x. offers x x father \<longrightarrow> restores x)"
    and proper: "(\<forall> x. restores x \<longrightarrow> x = christ)"
    and distinct: "minister \<noteq> christ"
    and ministry: "serves minister"
  shows "((\<exists> x y. x = y \<and> offers x y father \<and> restores x)) \<and> (serves minister \<and> \<not> offers minister minister father)"
proof -
  obtain x y where eq: "x = y" and gift: "offers x y father" using the_one_offerer_can_also_be_the_offering[where christ=christ and father=father and offersTo=offers, OF selfGift] by blast
  with efficacy proper distinct ministry show ?thesis by metis
qed

lemma one_divine_nature_and_one_domain_of_possessions_exclude_transmitting_a_good_as_foreign_to_the_word:
  fixes father spirit word :: "'person"
    and divinity :: "'person \<Rightarrow> 'nature"
    and middle :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"
    and hasGift :: "'person \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes one: "divinity father = divinity word"
    and three: "divinity spirit = divinity word"
    and distinct: "(\<forall> a b. middle a b \<longrightarrow> a \<noteq> b)"
    and common: "(\<forall> a b g. divinity a = divinity b \<longrightarrow> hasGift a g \<longrightarrow> hasGift b g)"
  shows "(\<not> middle (divinity word) (divinity father) \<and> \<not> middle (divinity spirit) (divinity word)) \<and> \<not> ((\<exists> g. (hasGift father g \<or> hasGift spirit g) \<and> \<not> hasGift word g))"
proof -
  have f: "\<not> middle (divinity word) (divinity father) \<and> \<not> middle (divinity father) (divinity word)" by (rule the_words_identity_of_divinity_with_the_father_excludes_a_mediation_between_two_distinct_deities[where father=father and word=word and divinity=divinity and mediatesBetween=middle, OF one distinct])
  have s: "\<not> middle (divinity word) (divinity spirit) \<and> \<not> middle (divinity spirit) (divinity word)" by (rule the_words_identity_of_divinity_with_the_father_excludes_a_mediation_between_two_distinct_deities[where father=spirit and word=word and divinity=divinity and mediatesBetween=middle, OF three distinct])
  with f one three common show ?thesis by blast
qed

lemma sharing_human_nature_leaves_a_distinction_in_grace_and_a_two_way_work_of_mediation:
  fixes christ god people :: "'subject"
    and nature :: "'subject \<Rightarrow> 'nature"
    and dignity :: "'subject \<Rightarrow> 'degree"
    and transmits :: "'subject \<Rightarrow> 'subject \<Rightarrow> 'subject \<Rightarrow> bool"
    and priest :: "'subject \<Rightarrow> bool"
  assumes human: "nature christ = nature people"
    and created: "nature christ \<noteq> nature god"
    and preeminence: "dignity christ \<noteq> dignity people"
    and gives: "transmits christ god people"
    and returns: "transmits christ people god"
    and office: "(\<forall> x. transmits x god people \<longrightarrow> transmits x people god \<longrightarrow> priest x)"
  shows "(priest christ \<and> (god,people) \<noteq> (people,god)) \<and> (christ \<noteq> god \<and> christ \<noteq> people) \<and> \<not> ((\<forall> a b. nature a = nature b \<longrightarrow> dignity a = dignity b))"
proof -
  have h: "(nature christ = nature people \<and> christ \<noteq> god \<and> christ \<noteq> people) \<and> (priest christ \<and> (god,people) \<noteq> (people,god))" by (rule human_mediation_combines_distinct_respects_and_two_directions[where christ=christ and god=god and people=people and nature=nature and degree=dignity and mediates=transmits]) (use human created preeminence gives returns office in blast)+
  with preeminence show ?thesis by blast
qed

lemma dependence_of_the_singular_fullness_on_the_union_preserves_the_human_ground_of_the_office:
  fixes joined unjoined :: "'case"
    and union fullness preeminence office humanAct :: "'case \<Rightarrow> bool"
  assumes actual: "office joined"
    and apart: "\<not> union unjoined"
    and service: "(\<forall> c. office c \<longrightarrow> humanAct c \<and> preeminence c)"
    and gift: "(\<forall> c. preeminence c \<longrightarrow> fullness c)"
    and sonship: "(\<forall> c. fullness c \<longrightarrow> union c)"
  shows "(humanAct joined \<and> union joined) \<and> (\<not> fullness unjoined \<and> \<not> office unjoined) \<and> ((\<forall> c. office c \<longrightarrow> union c))"
using assms by blast

lemma authoritative_remission_and_human_satisfaction_can_contribute_to_one_reconciliation:
  fixes divinity humanity peace :: "'term"
    and moves produces :: "'term \<Rightarrow> 'term \<Rightarrow> bool"
    and byAuthority satisfies :: "'term \<Rightarrow> bool"
  assumes instrument: "moves divinity humanity"
    and satisfaction: "satisfies humanity"
    and effect: "(\<forall> x. satisfies x \<longrightarrow> produces x peace)"
    and principal: "(\<forall> x y e. moves x y \<longrightarrow> produces y e \<longrightarrow> produces x e)"
    and authority: "byAuthority divinity"
    and human: "\<not> byAuthority humanity"
  shows "(produces divinity peace \<and> produces humanity peace) \<and> (byAuthority divinity \<and> satisfies humanity) \<and> \<not> ((\<forall> x. produces x peace \<longrightarrow> byAuthority x))"
proof -
  have w: "produces humanity peace" using effect satisfaction by blast
  have both: "produces divinity peace \<and> produces humanity peace" by (rule an_instrumental_saving_effect_depends_on_the_principal_agent[where divinity=divinity and humanity=humanity and salvation=peace, OF instrument w principal])
  with authority satisfaction human show ?thesis by blast
qed

lemma leading_to_immortality_does_not_by_itself_distinguish_the_reconciler_from_the_separator:
  fixes reconciler separator :: "'agent"
    and endOf :: "'agent \<Rightarrow> 'state"
    and immortal blessed :: "'state \<Rightarrow> bool"
    and unites :: "'agent \<Rightarrow> bool"
  assumes resurrection: "immortal (endOf reconciler) \<and> blessed (endOf reconciler)"
    and misery: "immortal (endOf separator) \<and> \<not> blessed (endOf separator)"
    and success: "unites reconciler"
    and criterion: "(\<forall> x. unites x \<longrightarrow> blessed (endOf x))"
  shows "endOf reconciler \<noteq> endOf separator \<and> (unites reconciler \<and> \<not> unites separator) \<and> \<not> ((\<forall> x. immortal (endOf x) \<longrightarrow> unites x))"
using assms by metis

end
