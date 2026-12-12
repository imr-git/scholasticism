theory Passion_And_Its_Subject
  imports Moral_Passivity Aquinas_VitalPowers
begin

lemma universal_reception_gives_an_instance_of_passivity_without_material_composition:
  fixes intellect :: "'subject"
    and form :: "'form"
    and composed :: "'subject \<Rightarrow> bool"
    and received individuated universalMode :: "'subject \<Rightarrow> 'form \<Rightarrow> bool"
  assumes knowing: "received intellect form"
    and universal: "universalMode intellect form"
    and matter: "(\<forall> x f. composed x \<longrightarrow> received x f \<longrightarrow> individuated x f)"
    and restriction: "(\<forall> x f. individuated x f \<longrightarrow> \<not> universalMode x f)"
  shows "((\<exists> x. (\<exists> f. received x f \<and> \<not> composed x))) \<and> \<not> ((\<forall> x f. received x f \<longrightarrow> composed x))"
proof -
  have simple: "\<not> composed intellect" by (rule universal_reception_excludes_material_composition[where intellect=intellect and stoneForm=form and composed=composed and received=received and individuated=individuated and universalMode=universalMode, OF knowing universal matter restriction])
  show ?thesis using knowing simple by blast
qed

lemma light_recovery_and_illness_separate_three_senses_of_being_affected:
  fixes light recovery illness :: "'change"
    and receives displaces :: "'change \<Rightarrow> bool"
    and losesFitting gainsFitting :: "'change \<Rightarrow> bool"
  assumes lightReceived: "receives light"
    and noLoss: "\<not> displaces light"
    and healing: "receives recovery \<and> displaces recovery \<and> gainsFitting recovery"
    and retainsGood: "\<not> losesFitting recovery"
    and worse: "receives illness \<and> displaces illness \<and> losesFitting illness"
    and implication: "(\<forall> e. losesFitting e \<longrightarrow> displaces e)"
  shows "((\<exists> e. receives e \<and> \<not> displaces e)) \<and> ((\<exists> e. receives e \<and> displaces e \<and> gainsFitting e \<and> \<not> losesFitting e)) \<and> ((\<exists> e. receives e \<and> displaces e \<and> losesFitting e)) \<and> \<not> ((\<forall> e. displaces e \<longleftrightarrow> losesFitting e)) \<and> ((\<forall> e. losesFitting e \<longrightarrow> displaces e))"
using assms by blast

lemma bodily_motion_belongs_to_the_soul_through_the_living_composite:
  fixes episode :: "'episode"
    and soul animal :: "'subject"
    and receives loses bodilyChange movesComposite :: "'episode \<Rightarrow> bool"
    and isMotionOf isAttributedTo :: "'episode \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes reception: "receives episode"
    and loss: "loses episode"
    and change: "(\<forall> a. receives a \<longrightarrow> loses a \<longrightarrow> bodilyChange a)"
    and subject: "(\<forall> a. bodilyChange a \<longrightarrow> movesComposite a)"
    and motion: "(\<forall> a. movesComposite a \<longrightarrow> isMotionOf a animal)"
    and participation: "(\<forall> a. isMotionOf a animal \<longrightarrow> isAttributedTo a soul)"
    and perSe: "\<not> isMotionOf episode soul"
  shows "isMotionOf episode animal \<and> isAttributedTo episode soul \<and> animal \<noteq> soul \<and> \<not> ((\<forall> a. isAttributedTo a soul \<longrightarrow> isMotionOf a soul))"
proof -
  have both: "bodilyChange episode \<and> movesComposite episode"
    by (rule proper_passion_belongs_to_the_composite[where receives=receives and loses=loses and bodilyChange=bodilyChange and compositeAffected=movesComposite and x=episode, OF conjI[OF reception loss] change subject])
  show ?thesis using both motion participation perSe by blast
qed

lemma a_worsening_in_the_corruptible_subject_does_not_require_corruption_of_its_soul:
  fixes animal soul :: "'subject"
    and sorrow :: "'episode"
    and worsensIn attributedTo :: "'episode \<Rightarrow> 'subject \<Rightarrow> bool"
    and corruptible :: "'subject \<Rightarrow> bool"
  assumes worse: "worsensIn sorrow animal"
    and bearer: "(\<forall> e x. worsensIn e x \<longrightarrow> corruptible x)"
    and suffered: "attributedTo sorrow soul"
    and enduring: "\<not> corruptible soul"
  shows "corruptible animal \<and> \<not> worsensIn sorrow soul \<and> \<not> ((\<forall> e x. attributedTo e x \<longrightarrow> corruptible x))"
using assms by blast

lemma the_members_in_which_a_passion_operates_do_not_exhaust_its_attribution:
  fixes stirring :: "'passion"
    and fault :: "'sin"
    and limb :: "'member"
    and worksIn :: "'passion \<Rightarrow> 'member \<Rightarrow> bool"
    and ofFault :: "'passion \<Rightarrow> 'sin \<Rightarrow> bool"
    and belongsToSoul :: "'sin \<Rightarrow> bool"
    and ascribed :: "'passion \<Rightarrow> bool"
  assumes members: "worksIn stirring limb"
    and connection: "ofFault stirring fault"
    and moralSubject: "belongsToSoul fault"
    and reading: "(\<forall> p s. ofFault p s \<longrightarrow> belongsToSoul s \<longrightarrow> ascribed p)"
  shows "((\<exists> p. worksIn p limb \<and> ascribed p)) \<and> \<not> ((\<forall> p. worksIn p limb \<longrightarrow> \<not> ascribed p))"
using assms by blast

lemma joy_and_sorrow_can_share_bodily_alteration_while_differing_in_the_direction_of_change:
  fixes joy sorrow :: "'episode"
    and alters gainsFitting losesFitting :: "'episode \<Rightarrow> bool"
    and moreProper :: "'episode \<Rightarrow> 'episode \<Rightarrow> bool"
  assumes gladness: "alters joy \<and> gainsFitting joy"
    and saddening: "alters sorrow \<and> losesFitting sorrow"
    and direction: "(\<forall> a b. alters a \<longrightarrow> losesFitting a \<longrightarrow> alters b \<longrightarrow> gainsFitting b \<longrightarrow> morebooler a b)"
    and ordered: "(\<forall> x. \<not> morebooler x x)"
  shows "morebooler sorrow joy \<and> sorrow \<noteq> joy \<and> \<not> ((\<forall> x y. alters x \<longrightarrow> alters y \<longrightarrow> \<not> morebooler x y))"
using assms by blast

end
