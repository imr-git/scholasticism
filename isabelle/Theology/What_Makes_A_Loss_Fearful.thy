theory What_Makes_A_Loss_Fearful
  imports Moral_Fear_Causes Moral_Hope Lombard_Cardinal_Virtues_And_Fear_Arguments
begin

lemma a_single_present_good_can_delight_one_subject_and_leave_another_unmoved:
  fixes good :: "'g \<Rightarrow> bool" and joined fitting appears enjoys :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "joined one g \<and> joined other g" "good g" "fitting one g \<and> appears one g \<and> \<not> fitting other g"
    "\<forall>p x. enjoys p x \<longleftrightarrow> good x \<and> joined p x \<and> fitting p x \<and> appears p x"
  shows "(enjoys one g \<and> \<not> enjoys other g) \<and> one \<noteq> other \<and> \<not> (\<forall>p x. good x \<longrightarrow> joined p x \<longrightarrow> enjoys p x)"
  using assms by blast

lemma love_can_dispose_the_subject_to_fear_an_impending_loss_without_producing_the_loss:
  fixes loves :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and deprives :: "'e \<Rightarrow> 'g \<Rightarrow> bool" and appears fears canInflict :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and impending :: "'e \<Rightarrow> bool"
  assumes love: "loves p g" and privation: "deprives e g" and approach: "impending e"
    and disposition: "\<forall>x y z. loves x y \<longrightarrow> deprives z y \<longrightarrow> appears x z" and threat: "\<forall>x z. appears x z \<longrightarrow> impending z \<longrightarrow> fears x z"
    and agency: "canInflict source e \<and> \<not> canInflict p e"
  shows "(fears p e \<and> loves p g \<and> \<not> canInflict p e) \<and> canInflict source e \<and> source \<noteq> p"
  using love_disposes_agent_to_fear_loss[where loves=loves and deprives=deprives and appearsHarmful=appears and fears=fears and impending=impending, OF love privation approach disposition threat] love agency by blast

lemma a_loved_good_underlies_each_feared_loss_while_a_secure_attachment_can_remain_without_fear:
  fixes loves held hoped :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and fears :: "'p \<Rightarrow> 'e \<Rightarrow> bool" and removes frustrates :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<forall>x e. fears x e \<longrightarrow> (\<exists>g. loves x g \<and> ((held x g \<and> removes e g) \<or> (hoped x g \<and> frustrates e g)))"
    "loves p secure" "\<forall>e. \<not> removes e secure \<and> \<not> frustrates e secure"
  shows "(\<forall>x e. fears x e \<longrightarrow> (\<exists>g. loves x g \<and> (removes e g \<or> frustrates e g))) \<and> \<not> (\<forall>x g. loves x g \<longrightarrow> (\<exists>e. fears x e \<and> (removes e g \<or> frustrates e g)))"
  using assms by blast

lemma fear_of_punishment_can_introduce_love_for_the_helper_through_obedience_and_hope:
  fixes fearsPenalty keepsCommands :: "'p \<Rightarrow> bool" and hopesFor lovesGood :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and relies lovesHelper :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and expectsAid :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes fear: "fearsPenalty p" and obeys: "fearsPenalty p \<longrightarrow> keepsCommands p" and begins: "keepsCommands p \<longrightarrow> hopesFor p g"
    and trust: "expectsAid p god g" and attachment: "\<forall>x y. hopesFor x y \<longrightarrow> lovesGood x y"
    and via: "\<forall>x z y. hopesFor x y \<longrightarrow> expectsAid x z y \<longrightarrow> relies x z" and love: "\<forall>x z. relies x z \<longrightarrow> lovesHelper x z"
  shows "keepsCommands p \<and> hopesFor p g \<and> lovesGood p g \<and> lovesHelper p god"
proof -
  have kept: "keepsCommands p" using fear obeys by blast
  have expectation: "hopesFor p g" using begins kept by blast
  show ?thesis using loved_good_and_trusted_helper[where hopesFor=hopesFor and lovesGood=lovesGood and hopesThrough=relies and lovesHelper=lovesHelper and expectsAid=expectsAid, OF expectation trust attachment via love] kept expectation by blast
qed

lemma later_love_for_a_person_previous_fear_and_prior_love_for_the_endangered_good_can_coexist:
  fixes valuedAt :: "nat \<Rightarrow> 'g \<Rightarrow> bool" and dreads hates hopesFrom lovesAt :: "nat \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "early < late" "valuedAt early g" "dreads early source" "\<forall>t s. dreads t s \<longrightarrow> hates t s"
    "hopesFrom late source" "\<forall>t s. hopesFrom t s \<longrightarrow> lovesAt t s"
  shows "valuedAt early g \<and> (dreads early source \<and> hates early source) \<and> lovesAt late source \<and> early \<noteq> late"
  using assms by auto

lemma the_departure_of_preparatory_fear_need_not_end_the_chaste_fear_of_losing_the_beloved_good:
  shows "\<exists>(preparatory :: bool \<Rightarrow> bool) (charity :: bool \<Rightarrow> bool) (chaste :: bool \<Rightarrow> bool).
    (preparatory False \<and> \<not> charity False) \<and> (\<not> preparatory True \<and> charity True \<and> chaste True) \<and> \<not> (\<forall>t. charity t \<longrightarrow> \<not> chaste t)"
  by (rule exI[of _ "\<lambda>t. \<not> t"], rule exI[of _ "\<lambda>t. t"], rule exI[of _ "\<lambda>t. t"], auto)

lemma the_holy_fear_sustained_by_love_can_endure_after_the_introductory_fear_has_ceased:
  fixes persists :: "'p \<Rightarrow> 'f \<Rightarrow> bool" and concernsPenalty seeksCommunion fromHolyLove :: "'f \<Rightarrow> bool"
  assumes penalty: "concernsPenalty penal" and communion: "seeksCommunion holy"
    and perfected: "\<not> persists lover penal" and psalm: "persists lover holy" and origin: "fromHolyLove holy"
  shows "(concernsPenalty penal \<and> \<not> persists lover penal) \<and> (fromHolyLove holy \<and> seeksCommunion holy \<and> persists lover holy) \<and>
    penal \<noteq> holy \<and> \<not> (\<forall>f. fromHolyLove f \<longrightarrow> \<not> persists lover f)"
  using the_fear_of_punishment_excluded_by_perfect_charity_and_the_chaste_fear_praised_by_the_psalm_have_different_objects[where persists=persists and concernsPenalty=concernsPenalty and seeksCommunion=seeksCommunion, OF penalty communion perfected psalm] origin by blast

end
