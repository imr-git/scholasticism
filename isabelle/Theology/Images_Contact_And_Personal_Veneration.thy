theory Images_Contact_And_Personal_Veneration
  imports Worship_And_Mediation Aquinas_TertiaRedemption
begin

lemma the_reference_of_an_image_distinguishes_christian_honor_from_the_two_idolatrous_uses:
  fixes icon idol :: "'image"
    and christ creature :: "'person"
    and prototype :: "'image \<Rightarrow> 'person"
    and latria :: "'person \<Rightarrow> bool"
    and relative intrinsic :: "'image \<Rightarrow> bool"
  assumes word: "prototype icon = christ"
    and other: "prototype idol = creature"
    and worship: "latria christ"
    and notGod: "\<not> latria creature"
    and refers: "(\<forall> i. relative i \<longleftrightarrow> latria (prototype i))"
    and wood: "\<not> intrinsic icon"
  shows "(relative icon \<and> \<not> intrinsic icon) \<and> \<not> relative idol \<and> \<not> ((\<forall> i. relative i \<longrightarrow> intrinsic i))"
proof -
  have holy: "relative icon \<and> \<not> intrinsic icon" by (rule relative_honour_of_an_image_follows_its_prototype[where represents=prototype and christ=christ and latria=latria and icon=icon and relative=relative and intrinsic=intrinsic]) (use word worship refers wood in blast)+
  with refers other notGod show ?thesis by auto
qed

lemma a_visible_human_likeness_of_the_word_does_not_require_a_bodily_likeness_of_divinity:
  fixes likeness :: "'image"
    and humanity divinity :: "'nature"
    and christ :: "'person"
    and visible :: "'nature \<Rightarrow> bool"
    and portrays :: "'image \<Rightarrow> 'nature \<Rightarrow> bool"
    and assumedBy :: "'nature \<Rightarrow> 'person \<Rightarrow> bool"
    and imageOf :: "'image \<Rightarrow> 'person \<Rightarrow> bool"
  assumes seen: "portrays likeness humanity"
    and incarnate: "assumedBy humanity christ"
    and incorporeal: "\<not> visible divinity"
    and limit: "(\<forall> i n. portrays i n \<longrightarrow> visible n)"
    and personal: "(\<forall> i n a. portrays i n \<longrightarrow> assumedBy n a \<longrightarrow> imageOf i a)"
  shows "imageOf likeness christ \<and> \<not> portrays likeness divinity \<and> humanity \<noteq> divinity"
using assms by blast

lemma a_rational_likeness_has_a_possible_personal_reference_absent_from_a_painted_surface:
  fixes person panel :: "'bearer"
    and likeness ownGround rational :: "'bearer \<Rightarrow> bool"
  assumes rImage: "likeness person"
    and pImage: "likeness panel"
    and personal: "ownGround person"
    and inert: "\<not> rational panel"
    and eligibility: "(\<forall> b. ownGround b \<longrightarrow> rational b)"
  shows "((\<exists> b. likeness b \<and> ownGround b)) \<and> ((\<exists> b. likeness b \<and> \<not> ownGround b)) \<and> person \<noteq> panel"
using assms by blast

lemma the_apostolic_rule_on_oral_teaching_requires_a_further_premise_identifying_the_practice:
  fixes images other :: "'practice"
    and written oral received binding :: "'practice \<Rightarrow> bool"
  assumes handedOn: "oral images"
    and unwritten: "\<not> written images"
    and paul: "(\<forall> x. written x \<or> oral x \<longrightarrow> received x)"
    and hold: "(\<forall> x. received x \<longrightarrow> binding x)"
    and comparison: "\<not> written other \<and> \<not> binding other"
  shows "binding images \<and> \<not> ((\<forall> x. binding x \<longrightarrow> written x)) \<and> \<not> ((\<forall> x. \<not> written x \<longrightarrow> binding x))"
using assms by blast

lemma the_cross_and_the_nails_separate_representation_from_historical_contact:
  fixes cross sign nail copyOfNail :: "'object"
    and depicts touched revered :: "'object \<Rightarrow> bool"
  assumes shape: "depicts cross"
    and passion: "touched cross"
    and effigy: "depicts sign"
    and later: "\<not> touched sign"
    and originalNail: "touched nail"
    and noShape: "\<not> depicts nail"
    and copy: "\<not> depicts copyOfNail \<and> \<not> touched copyOfNail"
    and grounds: "(\<forall> x. revered x \<longleftrightarrow> depicts x \<or> touched x)"
  shows "(revered cross \<and> revered sign \<and> cross \<noteq> sign) \<and> revered nail \<and> \<not> revered copyOfNail \<and> \<not> ((\<forall> x. revered x \<longrightarrow> depicts x))"
proof -
  have c: "(depicts cross \<and> touched cross) \<and> revered cross \<and> revered sign \<and> cross \<noteq> sign"
    by (rule a_replica_can_share_representation_without_sharing_contact[where original=cross and replica=sign, OF shape passion effigy later]) (use grounds in blast)
  with originalNail noShape copy grounds show ?thesis by blast
qed

lemma intending_the_shame_of_the_cross_and_honoring_its_saving_effect_concern_different_respects:
  fixes cross :: "'instrument"
    and disgrace victory :: "'respect"
    and intended accomplished :: "'instrument \<Rightarrow> 'respect \<Rightarrow> bool"
    and abhorrent praised :: "'respect \<Rightarrow> bool"
  assumes intention: "intended cross disgrace"
    and effect: "accomplished cross victory"
    and shame: "abhorrent disgrace"
    and triumph: "praised victory"
    and opposites: "(\<forall> r. abhorrent r \<longrightarrow> \<not> praised r)"
  shows "(intended cross disgrace \<and> \<not> praised disgrace) \<and> (accomplished cross victory \<and> praised victory) \<and> disgrace \<noteq> victory"
using assms by blast

lemma addressing_the_cross_in_the_hymn_can_direct_the_prayer_to_the_crucified:
  fixes petition :: "'prayer"
    and cross :: "'sign"
    and christ :: "'person"
    and address :: "'prayer \<Rightarrow> 'sign"
    and signifies :: "'sign \<Rightarrow> 'person"
    and recipient :: "'prayer \<Rightarrow> 'person"
    and trusted :: "'person \<Rightarrow> bool"
    and hypostaticallyUnited :: "'sign \<Rightarrow> bool"
  assumes hymn: "address petition = cross"
    and figure: "signifies cross = christ"
    and personal: "(\<forall> p. recipient p = signifies (address p))"
    and hope: "trusted christ"
    and noUnion: "\<not> hypostaticallyUnited cross"
  shows "recipient petition = christ \<and> trusted (recipient petition) \<and> \<not> hypostaticallyUnited (address petition)"
using assms by simp

lemma similar_royal_honors_need_not_be_equal_in_degree_or_in_kind:
  fixes king mother :: "'person"
    and rank :: "'person \<Rightarrow> nat"
    and enthroned :: "'person \<Rightarrow> bool"
  assumes seats: "enthroned king \<and> enthroned mother"
    and degrees: "rank mother < rank king"
  shows "((\<exists> x y. enthroned x \<and> enthroned y \<and> rank x \<noteq> rank y)) \<and> \<not> ((\<forall> x y. enthroned x \<longrightarrow> enthroned y \<longrightarrow> rank x = rank y))"
using assms by force

lemma filial_reference_need_not_transfer_the_kind_of_worship_due_to_the_son:
  fixes mary son :: "'person"
    and divine latria mother hyperdulia :: "'person \<Rightarrow> bool"
    and becauseOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes created: "\<not> divine mary"
    and reserved: "(\<forall> a. latria a \<longrightarrow> divine a)"
    and maternity: "mother mary"
    and preeminence: "(\<forall> a. mother a \<longrightarrow> hyperdulia a)"
    and filial: "becauseOf mary son"
    and word: "latria son"
  shows "hyperdulia mary \<and> \<not> latria mary \<and> \<not> ((\<forall> a b. becauseOf a b \<longrightarrow> latria b \<longrightarrow> latria a))"
proof -
  have "hyperdulia mary \<and> \<not> latria mary"
    by (rule preeminent_honour_for_mary_preserves_the_limit_of_latria[where mary=mary and divine=divine and mother=mother and latria=latria and hyperdulia=hyperdulia]) (use created reserved maternity preeminence in blast)+
  with filial word show ?thesis by blast
qed

lemma memorial_honor_of_a_saints_body_has_no_need_of_sensation_in_the_remains:
  fixes saint :: "'person"
    and body :: "'object"
    and esteemed :: "'person \<Rightarrow> bool"
    and relic remembers :: "'object \<Rightarrow> 'person \<Rightarrow> bool"
    and honored raised feels :: "'object \<Rightarrow> bool"
  assumes affection: "esteemed saint"
    and remains: "relic body saint"
    and memorial: "(\<forall> i a. relic i a \<longrightarrow> remembers i a)"
    and extension: "(\<forall> i a. esteemed a \<longrightarrow> remembers i a \<longrightarrow> honored i)"
    and promise: "raised body"
    and dead: "\<not> feels body"
  shows "(remembers body saint \<and> honored body \<and> raised body) \<and> \<not> ((\<forall> i. honored i \<longrightarrow> feels i))"
proof -
  have b: "(remembers body saint \<and> honored body) \<and> raised body"
    by (rule honour_in_memory_of_a_saint_can_extend_to_the_body[where body=body and saint=saint and esteemed=esteemed and relic=relic and remembers=remembers and honoured=honored and raised=raised]) (use affection remains memorial extension promise in blast)+
  with dead show ?thesis by blast
qed

lemma outwardly_similar_acts_at_a_tomb_can_differ_in_the_recipient_of_divine_worship:
  fixes christian pagan :: "'act"
    and martyr god :: "'person"
    and gesture :: "'act \<Rightarrow> 'gesture"
    and ultimate :: "'act \<Rightarrow> 'person"
    and honors :: "'act \<Rightarrow> 'person \<Rightarrow> bool"
  assumes outward: "gesture christian = gesture pagan"
    and commemorates: "honors christian martyr"
    and worship: "ultimate christian = god"
    and deifies: "ultimate pagan = martyr"
    and creature: "god \<noteq> martyr"
  shows "(honors christian martyr \<and> ultimate christian \<noteq> martyr) \<and> \<not> ((\<forall> x y. gesture x = gesture y \<longrightarrow> ultimate x = ultimate y))"
using assms by auto

lemma material_continuity_through_death_is_compatible_with_loss_of_the_living_form:
  fixes alive dead risen :: "'state"
    and matter :: "'state \<Rightarrow> 'matter"
    and animated :: "'state \<Rightarrow> bool"
  assumes continuity: "matter alive = matter dead"
    and restored: "matter dead = matter risen"
    and before: "animated alive"
    and loss: "\<not> animated dead"
    and after: "animated risen"
  shows "(matter alive = matter risen \<and> animated alive \<and> animated risen) \<and> dead \<noteq> alive \<and> dead \<noteq> risen \<and> \<not> ((\<forall> x y. matter x = matter y \<longrightarrow> (animated x \<longleftrightarrow> animated y)))"
using assms by auto

lemma the_relic_comparison_with_christ_requires_a_further_premise_about_personal_subsistence:
  fixes christAlive christDead saintAlive saintDead :: "'state"
    and subject :: "'state \<Rightarrow> 'bearer"
    and matter :: "'state \<Rightarrow> 'matter"
    and animated :: "'state \<Rightarrow> bool"
  assumes word: "subject christAlive = subject christDead"
    and living: "animated christAlive"
    and died: "\<not> animated christDead"
    and sameMatter: "matter saintAlive = matter saintDead"
    and humanLife: "animated saintAlive"
    and humanDeath: "\<not> animated saintDead"
  shows "(subject christAlive = subject christDead \<and> christAlive \<noteq> christDead) \<and> (matter saintAlive = matter saintDead \<and> saintAlive \<noteq> saintDead) \<and> \<not> ((\<forall> x y. subject x = subject y \<longrightarrow> (animated x \<longleftrightarrow> animated y)))"
proof -
  have hyp: "subject christAlive = subject christDead \<and> christAlive \<noteq> christDead" by (rule one_hypostasis_can_persist_across_the_loss_of_living_organization[where living=christAlive and dead=christDead and hypostasis=subject and animated=animated, OF word living died])
  with living died sameMatter humanLife humanDeath show ?thesis by auto
qed

lemma a_miracle_at_the_relics_and_the_agent_to_whom_the_source_ascribes_the_act:
  fixes sign :: "'event"
    and relic :: "'site"
    and god :: "'person"
    and place :: "'event \<Rightarrow> 'site"
    and agent :: "'event \<Rightarrow> 'person"
    and attests :: "'event \<Rightarrow> 'site \<Rightarrow> bool"
    and inItsOwnPower :: "'site \<Rightarrow> bool"
  assumes presence: "place sign = relic"
    and divineAction: "agent sign = god"
    and witness: "(\<forall> e. agent e = god \<longrightarrow> attests e (place e))"
    and material: "\<not> inItsOwnPower relic"
  shows "((\<exists> e. place e = relic \<and> agent e = god \<and> attests e relic)) \<and> \<not> ((\<forall> e s. attests e s \<longrightarrow> inItsOwnPower s))"
using assms by metis

end
