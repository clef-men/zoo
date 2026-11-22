Require Import zoo.prelude.
Require Import zoo.common.gmultiset.
Require Import zoo.iris.base_logic.lib.auth_gmultiset.
Require Import zoo.iris.base_logic.lib.mono_gmultiset.
Require Import zoo.iris.base_logic.lib.subprops.
Require Import zoo.iris.base_logic.lib.twins.
Require Import zoo.base.
Require Import zoo_std.option.
Require Export zoo_parabs.base.
Require Export zoo_parabs.vertex__code.
Require Import zoo_parabs.vertex__types.
Require Import zoo.options.

Implicit Type b finished : bool.
Implicit Type preds : nat.
Implicit Type task ctx : val.
Implicit Type own : ownership.

Variant state :=
  | Init
  | Released
  | Ready
  | Finished.
Implicit Type state : state.

#[local] Please derive Inhabited for state.
#[local] Please derive EqDecision for state.

Zoo name :=
  { self : location
  ; successors : val
  ; state : gname
  ; iteration : gname
  ; predecessors : gname
  ; output : gname
  }.
Implicit Type δ π succ : vertex۰name.

Implicit Type Δ Π : gmultiset vertex۰name.

Definition vertex۰iteration :=
  gname.
Implicit Type iter : vertex۰iteration.

Zoo global ⟨pool⟩ :=
  { stack : stack_mpmc_2
  ; state : twins (leibnizO state)
  ; iteration : twins (leibnizO vertex۰iteration)
  ; dependencies : mono_gmultiset vertex۰name
  ; predecessors : auth_gmultiset vertex۰name
  ; output : subprops
  }.

Section vertex۰G.
  Context `{vertex۰G : VertexG Σ}.

  Implicit Type P Q R : iProp Σ.

  #[local] Definition state₁' γ_state own state :=
    twins۰twin₁ (twins۰G := vertex۰G۰state۰G) γ_state own state.
  #[local] Definition state₁ γ :=
    state₁' γ.(vertex۰name۰state).
  #[local] Definition state₂' γ_state state :=
    twins۰twin₂ (twins۰G := vertex۰G۰state۰G) γ_state state.
  #[local] Definition state₂ γ :=
    state₂' γ.(vertex۰name۰state).

  #[local] Definition iteration₁' γ_iteration iter :=
    twins۰twin₁ γ_iteration (DfracOwn 1) iter.
  #[local] Definition iteration₁ γ :=
    iteration₁' γ.(vertex۰name۰iteration).
  #[local] Definition iteration₂' γ_iteration iter :=
    twins۰twin₂ γ_iteration iter.
  #[local] Definition iteration₂ γ :=
    iteration₂' γ.(vertex۰name۰iteration).

  #[local] Definition dependencies۰auth iter own :=
    mono_gmultiset۰auth iter own.
  #[local] Definition dependencies۰elem iter :=
    mono_gmultiset۰elem iter.

  #[local] Definition predecessors۰auth' γ_predecessors Π :=
    auth_gmultiset۰auth γ_predecessors (DfracOwn 1) Π.
  #[local] Definition predecessors۰auth γ Π :=
    predecessors۰auth' γ.(vertex۰name۰predecessors) Π.
  #[local] Definition predecessors۰elem γ π :=
    auth_gmultiset۰frag γ.(vertex۰name۰predecessors) {[+π+]}.

  #[local] Definition output۰auth' γ_output :=
    subprops۰auth γ_output.
  #[local] Definition output۰auth γ :=
    subprops۰auth γ.(vertex۰name۰output).
  #[local] Definition output۰frag' γ_output :=
    subprops۰frag γ_output.
  #[local] Definition output۰frag γ :=
    output۰frag' γ.(vertex۰name۰output).

  #[local] Definition model' γ task state iter : iProp Σ :=
    γ.(vertex۰name۰self).[task] ↦ task ∗
    state₁ γ Own state ∗
    iteration₁ γ iter.
  #[local] Instance : CustomIpat "model'" :=
    " ( Ht{which;}_task{_{}}
      & Hstate{which;}₁{_{}}
      & Hiteration{which;}₁{_{}}
      )
    ".
  Please Definition vertex۰model γ task iter : iProp Σ :=
    model' γ task Init iter.
  #[local] Instance : CustomIpat "model" :=
    " (:model')
    ".

  Please Definition vertex۰ready iter : iProp Σ :=
    ∃ Δ,
    dependencies۰auth iter Discard Δ ∗
    [∗ mset] δ ∈ Δ, state₁ δ Discard Finished.
  #[local] Instance : CustomIpat "ready" :=
    " ( %Δ{}
      & #Hdependencies{which;}_auth{_{}}
      & #HΔ{}
      )
    ".

  Please Definition vertex۰finished γ :=
    state₁ γ Discard Finished.
  #[local] Instance : CustomIpat "finished" :=
    " #Hstate{which;}₁{_{}}
    ".

  Definition vertex۰wp۰body γ P R wp task iter : iProp Σ :=
    ∀ pool ctx scope iter',
    pool۰context pool ctx scope -∗
    vertex۰ready iter -∗
    vertex۰model γ task iter' -∗
    WP task ctx {{ res,
      ∃ b task,
      ⌜res = #b⌝ ∗
      pool۰context pool ctx scope ∗
      vertex۰model γ task iter' ∗
      if b then
        ▷ P ∗
        ▷ □ R
      else
        ▷ wp task iter'
    }}.
  #[local] Definition vertex۰wp۰pre
  : vertex۰name → iProp Σ → iProp Σ →
    (val -d> vertex۰iteration -d> iProp Σ) →
    val -d> vertex۰iteration -d> iProp Σ
  :=
    vertex۰wp۰body.
  #[local] Instance vertex۰wp۰preｰcontractive γ P R :
    Contractive (vertex۰wp۰pre γ P R).
  Proof.
    rewrite /vertex۰wp۰pre /vertex۰wp۰body.
    solve_contractive.
  Qed.
  #[local] Instance vertex۰wp۰preｰne γ P R :
    NonExpansive (vertex۰wp۰pre γ P R).
  Proof.
    apply _.
  Qed.
  Definition vertex۰wp γ P R : val → vertex۰iteration → iProp Σ :=
    fixpoint (vertex۰wp۰pre γ P R).

  Lemma vertex۰wpｰunfold γ P R task iter :
    vertex۰wp γ P R task iter ⊣⊢
    vertex۰wp۰body γ P R (vertex۰wp γ P R) task iter.
  Proof.
    apply (fixpoint_unfold (vertex۰wp۰pre γ P R)).
  Qed.
  #[global] Instance vertex۰wpｰne n :
    Proper (
      (=) ==>
      (≡{n}≡) ==>
      (≡{n}≡) ==>
      (≡{n}≡) ==>
      (≡{n}≡) ==>
      (≡{n}≡)
    ) vertex۰wp.
  Proof.
    intros γ γ_ <-.
    induction (lt_wf n) as [n _ IH] => P1 P2 HP R1 R2 HR task task_ <- iter iter_ <-.
    rewrite !vertex۰wpｰunfold /vertex۰wp۰body.
    do 21 f_equiv. 1: solve_proper.
    f_contractive.
    apply (dist_le _ m) in HP; last by apply SIdx.lt_le_incl.
    apply (dist_le _ m) in HR; last by apply SIdx.lt_le_incl.
    apply IH; done.
  Qed.

  #[local] Definition inv۰state۰init preds iter Π : iProp Σ :=
    ∃ Δ,
    dependencies۰auth iter Own (Δ ⊎ Π) ∗
    ⌜preds = ˖(size Π)⌝ ∗
    [∗ mset] δ ∈ Δ, vertex۰finished δ.
  #[local] Instance : CustomIpat "inv۰state۰init" :=
    " ( %Δ
      & {>;}Hdependencies{which;}_auth
      & {>;}->
      & {>;}HΔ
      )
    ".
  #[local] Definition inv۰state۰released γ P R preds iter Π : iProp Σ :=
    ∃ task Δ,
    model' γ task Released iter ∗
    dependencies۰auth iter Discard (Δ ⊎ Π) ∗
    ⌜preds = size Π⌝ ∗
    ([∗ mset] δ ∈ Δ, vertex۰finished δ) ∗
    vertex۰wp γ P R task iter.
  #[local] Instance : CustomIpat "inv۰state۰released" :=
    " ( %task
      & %Δ
      & (:model')
      & {>;}Hdependencies{which;}_auth
      & {>;}->
      & {>;}HΔ
      & Htask
      )
    ".
  #[local] Definition inv۰state۰ready Π : iProp Σ :=
    ⌜Π = ∅⌝.
  #[local] Instance : CustomIpat "inv۰state۰ready" :=
    " {>;}->
    ".
  #[local] Definition inv۰state۰finished γ R preds Π : iProp Σ :=
    vertex۰finished γ ∗
    ⌜preds = ˖(size Π)⌝ ∗
    □ R.
  #[local] Instance : CustomIpat "inv۰state۰finished" :=
    " ( {>;}#Hstate{which;}₁
      & {>;}->
      & #HR{which;}
      )
    ".
  #[local] Definition inv۰state γ P R state preds iter Π : iProp Σ :=
    match state with
    | Init =>
        inv۰state۰init preds iter Π
    | Released =>
        inv۰state۰released γ P R preds iter Π
    | Ready =>
        inv۰state۰ready Π
    | Finished =>
        inv۰state۰finished γ R preds Π
    end.

  #[local] Definition inv۰successor (inv : vertex۰name → iProp Σ → iProp Σ → iProp Σ) γ succ : iProp Σ :=
    ∃ P_succ R_succ,
    inv succ P_succ R_succ ∗
    predecessors۰elem succ γ.
  #[local] Instance : CustomIpat "inv۰successor" :=
    " ( %P_succ
      & %R_succ
      & #Hinv_succ
      & Hpredecessors_elem
      )
    ".
  #[local] Definition inv۰successors inv γ finished :=
    if finished then (
      stack_mpmc_2۰model γ.(vertex۰name۰successors) None
    ) else (
      ∃ succs,
      stack_mpmc_2۰model γ.(vertex۰name۰successors) (Some ((♯) <$> succs)) ∗
      [∗ list] succ ∈ succs, inv۰successor inv γ succ
    )%I.
  #[local] Instance : CustomIpat "inv۰successors۰finished" :=
    " >Hsuccessors{which;}_model
    ".
  #[local] Instance : CustomIpat "inv۰successors" :=
    " ( %succs
      & >Hsuccessors{which;}_model
      & Hsuccs
      )
    ".

  #[local] Definition inv۰inner inv γ P R : iProp Σ :=
    ∃ preds state iter Π,
    γ.(vertex۰name۰self).[preds] ↦ #preds ∗
    state₂ γ state ∗
    iteration₂ γ iter ∗
    predecessors۰auth γ Π ∗
    output۰auth γ P (bool_decide (state = Finished)) ∗
    inv۰state γ P R state preds iter Π ∗
    inv۰successors inv γ (bool_decide (state = Finished)).
  #[local] Instance : CustomIpat "inv۰inner" :=
    " ( %preds{}
      & %state{}
      & %iter{}
      & %Π
      & Ht{which;}_preds
      & >Hstate{which;}₂
      & >Hiteration{which;}₂
      & Hpredecessors{which;}_auth
      & Houtput{which;}_auth
      & Hinv_state{which;}
      & Hinv_successors{which;}
      )
    ".
  #[local] Definition inv۰pre
  : (vertex۰name -d> iProp Σ -d> iProp Σ -d> iProp Σ) →
    vertex۰name -d> iProp Σ -d> iProp Σ -d> iProp Σ
  :=
    λ inv γ P R, (
      γ.(vertex۰name۰self).[succs] ↦□ γ.(vertex۰name۰successors) ∗
      stack_mpmc_2۰inv γ.(vertex۰name۰successors) (nroot.@"successors") ∗
      invariants.inv (nroot.@"inv") (inv۰inner inv γ P R)
    )%I.
  #[local] Instance : CustomIpat "inv۰pre" :=
    " ( #Ht{}_succs
      & #Hsuccessors{}_inv
      & #Hinv{_{}}
      )
    ".
  #[local] Instance inv۰preｰcontractive :
    Contractive inv۰pre.
  Proof.
    rewrite /inv۰pre /inv۰inner /inv۰successors /inv۰successor.
    intros n Ψ1 Ψ2 HΨ γ P R.
    repeat (apply HΨ || f_contractive || f_equiv).
  Qed.
  Please Definition vertex۰inv : vertex۰name → iProp Σ → iProp Σ → iProp Σ :=
    fixpoint inv۰pre.
  #[global] Arguments vertex۰inv γ P R : assert.

  #[local] Lemma vertex۰invｰunfold γ P R :
    vertex۰inv γ P R ⊣⊢
    inv۰pre vertex۰inv γ P R.
  Proof.
    apply (fixpoint_unfold inv۰pre).
  Qed.
  #[local] Instance vertex۰invｰcontractive γ n :
    Proper (
      dist_later n ==>
      dist_later n ==>
      (≡{n}≡)
    ) (vertex۰inv γ).
  Proof.
    induction (lt_wf n) as [n _ IH] => P1 P2 HP R1 R2 HR.
    rewrite !vertex۰invｰunfold /inv۰pre /inv۰inner /inv۰state /inv۰state۰released /inv۰state۰finished /inv۰successors /inv۰successor.
    solve_contractive.
  Qed.
  #[global] Instance vertex۰invｰne γ n :
    Proper (
      (≡{n}≡) ==>
      (≡{n}≡) ==>
      (≡{n}≡)
    ) (vertex۰inv γ).
  Proof.
    intros P1 P2 HP R1 R2 HR.
    apply vertex۰invｰcontractive.
    all: apply dist_dist_later; done.
  Qed.
  #[global] Instance vertex۰invｰproper γ :
    Proper (
      (≡) ==>
      (≡) ==>
      (≡)
    ) (vertex۰inv γ).
  Proof.
    intros P1 P2 HP R1 R2 HR.
    rewrite !equiv_dist in HP HR |- * => n.
    apply vertex۰invｰne; done.
  Qed.

  Please Definition vertex۰output γ Q :=
    output۰frag γ Q.
  #[local] Instance : CustomIpat "output" :=
    " Houtput{which;}_frag{_{}}
    ".

  #[global] Instance vertex۰outputｰcontractive γ :
    Contractive (vertex۰output γ).
  Proof.
    solve_contractive.
  Qed.
  #[global] Instance vertex۰outputｰproper γ :
    Proper ((≡) ==> (≡)) (vertex۰output γ).
  Proof.
    solve_proper.
  Qed.

  Please Definition vertex۰predecessor γ iter :=
    dependencies۰elem iter γ.
  #[local] Instance : CustomIpat "predecessor" :=
    " #Hdependencies{which;}_elem{_{}}
    ".

  Zoo derive Timeless for vertex۰model.
  Zoo derive Timeless for vertex۰ready.
  Zoo derive Timeless for vertex۰finished.
  Zoo derive Timeless for vertex۰predecessor.

  #[global] Instance vertex۰invｰpersistent γ P R :
    Persistent (vertex۰inv γ P R).
  Proof.
    rewrite vertex۰invｰunfold.
    apply _.
  Qed.
  Zoo derive Persistent for vertex۰ready.
  Zoo derive Persistent for vertex۰finished.
  Zoo derive Persistent for vertex۰predecessor.

  #[local] Lemma stateｰalloc :
    ⊢ |==>
      ∃ γ_state,
      state₁' γ_state Own Init ∗
      state₂' γ_state Init.
  Proof.
    apply twinsｰalloc'.
  Qed.
  #[local] Lemma stateｰagree γ own1 state1 state2 :
    state₁ γ own1 state1 -∗
    state₂ γ state2 -∗
    ⌜state1 = state2⌝.
  Proof.
    apply: twinsｰagreeｰL.
  Qed.
  #[local] Lemma state₁ｰexclusive γ state1 own2 state2 :
    state₁ γ Own state1 -∗
    state₁ γ own2 state2 -∗
    False.
  Proof.
    apply twins۰twin₁ｰexclusive.
  Qed.
  #[local] Lemma stateｰupdate {γ state1 state2} state :
    state₁ γ Own state1 -∗
    state₂ γ state2 ==∗
      state₁ γ Own state ∗
      state₂ γ state.
  Proof.
    apply twinsｰupdate.
  Qed.
  #[local] Lemma state₁ｰdiscard γ state :
    state₁ γ Own state ⊢ |==>
    state₁ γ Discard state.
  Proof.
    apply twins۰twin₁ｰpersist.
  Qed.

  #[local] Lemma iterationｰalloc iter :
    ⊢ |==>
      ∃ γ_iteration,
      iteration₁' γ_iteration iter ∗
      iteration₂' γ_iteration iter.
  Proof.
    apply twinsｰalloc'.
  Qed.
  #[local] Lemma iterationｰagree γ iteration1 iteration2 :
    iteration₁ γ iteration1 -∗
    iteration₂ γ iteration2 -∗
    ⌜iteration1 = iteration2⌝.
  Proof.
    apply: twinsｰagreeｰL.
  Qed.
  #[local] Lemma iteration₁ｰexclusive γ iteration1 iteration2 :
    iteration₁ γ iteration1 -∗
    iteration₁ γ iteration2 -∗
    False.
  Proof.
    apply twins۰twin₁ｰexclusive.
  Qed.
  #[local] Lemma iterationｰupdate {γ iteration1 iteration2} iteration :
    iteration₁ γ iteration1 -∗
    iteration₂ γ iteration2 ==∗
      iteration₁ γ iteration ∗
      iteration₂ γ iteration.
  Proof.
    apply twinsｰupdate.
  Qed.

  #[local] Lemma dependenciesｰalloc :
    ⊢ |==>
      ∃ iter,
      dependencies۰auth iter Own ∅.
  Proof.
    apply mono_gmultisetｰalloc.
  Qed.
  #[local] Lemma dependenciesｰadd {iter Δ} δ :
    dependencies۰auth iter Own Δ ⊢ |==>
      dependencies۰auth iter Own ({[+δ+]} ⊎ Δ) ∗
      dependencies۰elem iter δ.
  Proof.
    apply mono_gmultisetｰinsert'.
  Qed.
  #[local] Lemma dependenciesｰelem_of iter own Δ δ :
    dependencies۰auth iter own Δ -∗
    dependencies۰elem iter δ -∗
    ⌜δ ∈ Δ⌝.
  Proof.
    apply mono_gmultiset۰elemｰvalid.
  Qed.
  #[local] Lemma dependenciesｰdiscard iter Δ :
    dependencies۰auth iter Own Δ ⊢ |==>
    dependencies۰auth iter Discard Δ.
  Proof.
    apply mono_gmultiset۰authｰpersist.
  Qed.

  #[local] Lemma predecessorsｰalloc :
    ⊢ |==>
      ∃ γ_predecessors,
      predecessors۰auth' γ_predecessors ∅.
  Proof.
    apply auth_gmultisetｰalloc.
  Qed.
  #[local] Lemma predecessorsｰelem_of γ Π π :
    predecessors۰auth γ Π -∗
    predecessors۰elem γ π -∗
    ⌜π ∈ Π⌝.
  Proof.
    apply auth_gmultisetｰelem_of.
  Qed.
  #[local] Lemma predecessorsｰadd {γ Π} π :
    predecessors۰auth γ Π ⊢ |==>
      predecessors۰auth γ ({[+π+]} ⊎ Π) ∗
      predecessors۰elem γ π.
  Proof.
    apply auth_gmultisetｰupdateｰallocｰsingleton.
  Qed.
  #[local] Lemma predecessorsｰremove γ Π π :
    predecessors۰auth γ Π -∗
    predecessors۰elem γ π ==∗
    predecessors۰auth γ (Π ∖ {[+π+]}).
  Proof.
    apply auth_gmultisetｰupdateｰdealloc.
  Qed.

  #[local] Lemma outputｰalloc P :
    ⊢ |==>
      ∃ γ_output,
      output۰auth' γ_output P false ∗
      output۰frag' γ_output P.
  Proof.
    apply subpropsｰalloc.
  Qed.
  #[local] Lemma outputｰwand {γ P finished Q1} Q2 E :
    ▷ output۰auth γ P finished -∗
    output۰frag γ Q1 -∗
    (Q1 -∗ Q2) ={E}=∗
      ▷ output۰auth γ P finished ∗
      output۰frag γ Q2.
  Proof.
    apply subpropsｰwand.
  Qed.
  #[local] Lemma outputｰdivide {γ P finished} Qs E :
    ▷ output۰auth γ P finished -∗
    output۰frag γ ([∗ list] Q ∈ Qs, Q) ={E}=∗
      ▷ output۰auth γ P finished ∗
      [∗ list] Q ∈ Qs, output۰frag γ Q.
  Proof.
    apply subpropsｰdivide.
  Qed.
  #[local] Lemma outputｰproduce γ P :
    ▷ output۰auth γ P false -∗
    P -∗
    ▷ output۰auth γ P true.
  Proof.
    iIntros "Hauth HP".
    iApply (subpropsｰproduce with "Hauth [$HP]").
  Qed.
  #[local] Lemma outputｰconsume γ P Q E :
    ▷ output۰auth γ P true -∗
    output۰frag γ Q ={E}=∗
      ▷ output۰auth γ P true ∗
      ▷^2 Q.
  Proof.
    apply subpropsｰconsume.
  Qed.

  Lemma vertex۰modelｰexclusive γ task1 iter1 task2 iter2 :
    vertex۰model γ task1 iter1 -∗
    vertex۰model γ task2 iter2 -∗
    False.
  Proof.
    iIntros "(:model =1) (:model =2)".
    iApply (iteration₁ｰexclusive with "Hiteration₁_1 Hiteration₁_2").
  Qed.
  Lemma vertex۰modelｰfinished γ task iter :
    vertex۰model γ task iter -∗
    vertex۰finished γ -∗
    False.
  Proof.
    iIntros "(:model =1) (:finished =2)".
    iApply (state₁ｰexclusive with "Hstate₁_1 Hstate₁_2").
  Qed.

  Lemma vertex۰outputｰwand {γ P R Q1} Q2 :
    vertex۰inv γ P R -∗
    vertex۰output γ Q1 -∗
    (Q1 -∗ Q2) ={⊤}=∗
    vertex۰output γ Q2.
  Proof.
    rewrite vertex۰invｰunfold.
    iIntros "(:inv۰pre) (:output) H".
    iInv "Hinv" as "(:inv۰inner)".
    iMod (outputｰwand with "Houtput_auth Houtput_frag H") as "($ & $)".
    iFrameSteps.
  Qed.
  Lemma vertex۰outputｰdivide {γ P R} Qs :
    vertex۰inv γ P R -∗
    vertex۰output γ ([∗ list] Q ∈ Qs, Q) ={⊤}=∗
    [∗ list] Q ∈ Qs, vertex۰output γ Q.
  Proof.
    rewrite vertex۰invｰunfold.
    iIntros "(:inv۰pre) (:output)".
    iInv "Hinv" as "(:inv۰inner)".
    iMod (outputｰdivide with "Houtput_auth Houtput_frag") as "($ & $)".
    iFrameSteps.
  Qed.
  Lemma vertex۰outputｰsplit {γ P R} Q1 Q2 :
    vertex۰inv γ P R -∗
    vertex۰output γ (Q1 ∗ Q2) ={⊤}=∗
      vertex۰output γ Q1 ∗
      vertex۰output γ Q2.
  Proof.
    iIntros "Hinv Houtput".
    iMod (vertex۰outputｰdivide [Q1;Q2] with "Hinv [Houtput]") as "($ & $ & _)" => //.
    { rewrite /= bi.sep_emp //. }
  Qed.

  Lemma vertexｰpredecessorｰfinished γ iter :
    vertex۰predecessor γ iter -∗
    vertex۰ready iter -∗
    vertex۰finished γ.
  Proof.
    iIntros "(:predecessor) (:ready)".
    iDestruct (dependenciesｰelem_of with "Hdependencies_auth Hdependencies_elem") as %Hγ.
    iDestruct (big_sepMS_elem_of with "HΔ") as "#Hstate₁"; first done.
    iSteps.
  Qed.

  Lemma vertexｰinvｰfinished γ P R :
    vertex۰inv γ P R -∗
    vertex۰finished γ ={⊤}=∗
    ▷ □ R.
  Proof.
    setoid_rewrite vertex۰invｰunfold.
    iIntros "(:inv۰pre) (:finished)".
    iInv "Hinv" as "(:inv۰inner)".
    iDestruct (stateｰagree with "Hstate₁ Hstate₂") as %<-.
    iDestruct "Hinv_state" as "{Hstate₁} (:inv۰state۰finished >)".
    iSplitL. { iFrameSteps. }
    iSteps.
  Qed.
  Lemma vertexｰinvｰfinished' γ P R :
    £ 1 -∗
    vertex۰inv γ P R -∗
    vertex۰finished γ ={⊤}=∗
    □ R.
  Proof.
    iIntros "H£ Hinv Hfinished".
    iMod (vertexｰinvｰfinished with "Hinv Hfinished") as "HR".
    iApply (lc_fupd_elim_later with "H£ HR").
  Qed.
  Lemma vertexｰinvｰfinishedｰoutput γ P R Q :
    vertex۰inv γ P R -∗
    vertex۰finished γ -∗
    vertex۰output γ Q ={⊤}=∗
    ▷^2 Q.
  Proof.
    setoid_rewrite vertex۰invｰunfold.
    iIntros "(:inv۰pre) (:finished) (:output)".
    iInv "Hinv" as "(:inv۰inner)".
    iDestruct (stateｰagree with "Hstate₁ Hstate₂") as %<-.
    iMod (outputｰconsume with "Houtput_auth Houtput_frag") as "(Houtput_auth & HP)".
    iSplitR "HP". { iFrameSteps. }
    iSteps.
  Qed.
  Lemma vertexｰinvｰfinishedｰoutput' γ P R Q :
    £ 2 -∗
    vertex۰inv γ P R -∗
    vertex۰finished γ -∗
    vertex۰output γ Q ={⊤}=∗
    Q.
  Proof.
    iIntros "(H£1 & H£2) Hinv Hfinished Houtput".
    iMod (vertexｰinvｰfinishedｰoutput with "Hinv Hfinished Houtput") as "HP".
    iMod (lc_fupd_elim_later with "H£1 HP") as "HP".
    iApply (lc_fupd_elim_later with "H£2 HP").
  Qed.

  Lemma vertex٠createｰspec P R (task : option val) :
    {{{
      True
    }}}
      vertex٠create task
    {{{
      γ iter
    , RET γ;
      vertex۰inv γ P R ∗
      vertex۰model γ (default (𝗳𝘂𝗻 ⎽ -> true)%V task) iter ∗
      vertex۰output γ P
    }}}.
  Proof.
    iIntros "%Φ _ HΦ".

    wp۰rec.

    wp۰bind (Match _ _ _ _).
    wp۰apply (wpｰwand (λ res,
      ⌜res = default (𝗳𝘂𝗻 ⎽ -> true)%V task⌝
    )%I) as (res) "->".
    { destruct task; iSteps. }

    wp۰apply+ (stack_mpmc_2٠createｰspec with "[//]") as (succs) "(#Hsuccessors_inv & Hsuccessors_model)".
    wp۰block t as "Ht_task Ht_preds #Ht_succs".

    iMod stateｰalloc as "(%γ_state & Hstate₁ & Hstate₂)".
    iMod dependenciesｰalloc as "(%iter & Hdependencies_auth)".
    iMod (iterationｰalloc iter) as "(%γ_iteration & Hiteration₁ & Hiteration₂)".
    iMod predecessorsｰalloc as "(%γ_predecessors & Hpredecessors_auth)".
    iMod (outputｰalloc P) as "(%γ_output & Houtput_auth & Houtput_frag)".

    pose γ :=
      {|vertex۰name۰self := t
      ; vertex۰name۰successors := succs
      ; vertex۰name۰state := γ_state
      ; vertex۰name۰iteration := γ_iteration
      ; vertex۰name۰predecessors := γ_predecessors
      ; vertex۰name۰output := γ_output
      |}.

    iApply ("HΦ" $! γ).
    iFrame.
    rewrite vertex۰invｰunfold. iStep 2.
    iApply inv_alloc.
    iExists 1, Init, iter, ∅. iFrame. iSplitR "Hsuccessors_model".
    - rewrite /inv۰state /inv۰state۰init.
      iExists ∅. rewrite left_id. iSteps.
    - iExists []. iSteps.
  Qed.

  Lemma vertex٠create'ｰspec P R task :
    {{{
      True
    }}}
      vertex٠create' task
    {{{
      γ iter
    , RET γ;
      vertex۰inv γ P R ∗
      vertex۰model γ (𝗳𝘂𝗻 "ctx" -> task "ctx" ⍮ true) iter ∗
      vertex۰output γ P
    }}}.
  Proof.
    iIntros "%Φ _ HΦ".

    wp۰rec.
    wp۰apply+ (vertex٠createｰspec P R (Some _) with "[//]").
    iSteps.
  Qed.

  Lemma vertex٠taskｰspec γ task iter :
    {{{
      vertex۰model γ task iter
    }}}
      vertex٠task γ
    {{{
      RET task;
      vertex۰model γ task iter
    }}}.
  Proof.
    iSteps.
  Qed.

  Lemma vertex٠set_taskｰspec γ task1 iter task2 :
    {{{
      vertex۰model γ task1 iter
    }}}
      vertex٠set_task γ task2
    {{{
      RET ();
      vertex۰model γ task2 iter
    }}}.
  Proof.
    iSteps.
  Qed.

  Lemma vertex٠precedeｰspec γ1 P1 R1 γ2 P2 R2 task iter :
    {{{
      vertex۰inv γ1 P1 R1 ∗
      vertex۰inv γ2 P2 R2 ∗
      vertex۰model γ2 task iter
    }}}
      vertex٠precede γ1 γ2
    {{{
      RET ();
      vertex۰model γ2 task iter ∗
      vertex۰predecessor γ1 iter
    }}}.
  Proof.
    setoid_rewrite vertex۰invｰunfold.
    iIntros "%Φ ((:inv۰pre =1) & (:inv۰pre =2) & (:model which=2)) HΦ".

    wp۰rec.
    iApply (wpｰframeｰwand with "[Ht2_task HΦ]"); first iAccu.
    wp۰load.

    awp۰apply+ (stack_mpmc_2٠is_closedｰspec with "Hsuccessors1_inv") without "Hstate2₁ Hiteration2₁".
    iInv "Hinv_1" as "(:inv۰inner which=1 =1)".
    case_decide as [-> | Hstate1].

    - iDestruct "Hinv_state1" as "(:inv۰state۰finished which=1 =1 >) /=".
      iDestruct "Hinv_successors1" as "(:inv۰successors۰finished which=1 =1)".
      iAaccIntro with "Hsuccessors1_model"; iIntros "Hsuccs1_model !>".
      { iFrameSteps. }
      iSplitL. { iFrameSteps. }
      iIntros "{%} _ (Hstate2₁ & Hiteration2₁)".

      iApply fupdｰwp.
      iInv "Hinv_2" as "(:inv۰inner which=2 =1)".
      iDestruct (stateｰagree with "Hstate2₁ Hstate2₂") as %<-.
      iDestruct (iterationｰagree with "Hiteration2₁ Hiteration2₂") as %<-.
      iDestruct "Hinv_state2" as "(:inv۰state۰init which=2 =1 >)".
      iMod (dependenciesｰadd γ1 with "Hdependencies2_auth") as "(Hdependencies2_auth & #Hdependencies2_elem)".
      iDestruct (big_sepMSｰinsert₂ γ1 with "HΔ Hstate1₁") as "HΔ".
      iSplitR "Hstate2₁ Hiteration2₁".
      { assert ({[+γ1+]} ⊎ (Δ ⊎ Π) = ({[+γ1+]} ⊎ Δ) ⊎ Π) as ->.
        { rewrite assoc //. }
        iFrame. rewrite /inv۰state. iFrameSteps.
      }
      iSteps.

    - iDestruct "Hinv_successors1" as "(:inv۰successors which=1 =1)".
      iAaccIntro with "Hsuccessors1_model"; iIntros "Hsuccs_model !>".
      { iFrameSteps. rewrite bool_decide_eq_false_2 //. iSteps. }
      iSplitL.
      { iFrameSteps. rewrite bool_decide_eq_false_2 //. iSteps. }
      iIntros "{%} _ (Hstate2₁ & Hiteration2₁)".

      wp۰pures.

      wp۰bind (𝗳𝗮𝗮 _ _)%E.
      iInv "Hinv_2" as "(:inv۰inner which=2 =1)".
      wp۰faa.
      iDestruct (stateｰagree with "Hstate2₁ Hstate2₂") as %<-.
      iDestruct (iterationｰagree with "Hiteration2₁ Hiteration2₂") as %<-.
      iDestruct "Hinv_state2" as "(:inv۰state۰init which=2 =1)".
      iMod (dependenciesｰadd γ1 with "Hdependencies2_auth") as "(Hdependencies2_auth & #Hdependencies2_elem)".
      iMod (predecessorsｰadd γ1 with "Hpredecessors2_auth") as "(Hpredecessors2_auth & Hpredecessors2_elem )".
      iSplitR "Hstate2₁ Hiteration2₁ Hpredecessors2_elem".
      { assert ({[+γ1+]} ⊎ (Δ ⊎ Π) = Δ ⊎ ({[+γ1+]} ⊎ Π)) as ->.
        { rewrite assoc (comm _ _ Δ) -assoc //. }
        iFrameSteps. iPureIntro.
        rewrite gmultiset_size_disj_union gmultiset_size_singleton. lia.
      }
      iIntros "!> {%}".

      wp۰pures. clear.

      awp۰apply (stack_mpmc_2٠pushｰspec with "Hsuccessors1_inv") without "Hstate2₁ Hiteration2₁".
      iInv "Hinv_1" as "(:inv۰inner which=1 =2)".
      case_decide as [-> | Hstate2].

      + iDestruct "Hinv_state1" as "(:inv۰state۰finished which=1 =2 >) /=".
        iDestruct "Hinv_successors1" as "(:inv۰successors۰finished which=1 =2)".
        iAaccIntro with "Hsuccessors1_model"; iIntros "Hsuccs1_model !>".
        { iFrameSteps. }
        iSplitR "Hpredecessors2_elem". { iFrameSteps. }
        iIntros "{%} _ (Hstate2₁ & Hiteration2₁)".

        wp۰pures.

        wp۰bind (𝗳𝗮𝗮 _ _)%E.
        iInv "Hinv_2" as "(:inv۰inner which=2 =2)".
        wp۰faa.
        iDestruct (stateｰagree with "Hstate2₁ Hstate2₂") as %<-.
        iDestruct (iterationｰagree with "Hiteration2₁ Hiteration2₂") as %<-.
        iDestruct "Hinv_state2" as "(:inv۰state۰init which=2 =2)".
        iDestruct (predecessorsｰelem_of with "Hpredecessors2_auth Hpredecessors2_elem") as %Hγ1.
        iMod (predecessorsｰremove with "Hpredecessors2_auth Hpredecessors2_elem") as "Hpredecessors2_auth".
        iDestruct (big_sepMSｰinsert₂ γ1 with "HΔ Hstate1₁") as "HΔ".
        iSplitR "Hstate2₁ Hiteration2₁".
        { replace (Δ ⊎ Π) with ({[+γ1+]} ⊎ Δ ⊎ Π ∖ {[+γ1+]}) by multiset_solver.
          iFrameSteps. iPureIntro.
          rewrite gmultiset_size_difference; first multiset_solver.
          rewrite gmultiset_size_singleton.
          apply gmultisetｰelem_ofｰsizeｰnonempty in Hγ1.
          lia.
        }
        iSteps.

      + iDestruct "Hinv_successors1" as "(:inv۰successors which=1 =2)".
        iAaccIntro with "Hsuccessors1_model"; iIntros "Hsuccs_model !>".
        { iFrameSteps. rewrite bool_decide_eq_false_2 //. iSteps. }
        iSplitL.
        { iFrameSteps. rewrite bool_decide_eq_false_2 //. iSteps.
          iExists (γ2 :: succs). iSteps.
          iExists P2, R2. rewrite vertex۰invｰunfold. iSteps.
        }
        iSteps.
  Qed.

  #[local] Lemma vertex٠release_runｰspec :
    ⊢ (
      ∀ pool ctx scope γ P R task iter,
      {{{
        pool۰context pool ctx scope ∗
        vertex۰inv γ P R ∗
        vertex۰model γ task iter ∗
        vertex۰wp γ P R task iter
      }}}
        vertex٠release ctx γ
      {{{
        RET ();
        pool۰context pool ctx scope
      }}}
    ) ∧ (
      ∀ pool ctx scope γ P R π,
      {{{
        pool۰context pool ctx scope ∗
        vertex۰inv γ P R ∗
        predecessors۰elem γ π ∗
        vertex۰finished π
      }}}
        vertex٠release ctx γ
      {{{
        RET ();
        pool۰context pool ctx scope
      }}}
    ) ∧ (
      ∀ pool ctx scope γ iter P R task,
      {{{
        pool۰context pool ctx scope ∗
        vertex۰inv γ P R ∗
        vertex۰ready iter ∗
        model' γ task Ready iter ∗
        vertex۰wp γ P R task iter
      }}}
        vertex٠run ctx γ
      {{{
        RET ();
        pool۰context pool ctx scope
      }}}
    ).
  Proof.
    iLöb as "HLöb".
    iDestruct "HLöb" as "(IHrelease & IHrelease_successor & IHrun)".
    repeat iSplit.

    { iClear "IHrelease IHrelease_successor".
      setoid_rewrite vertex۰invｰunfold.
      iIntros "%pool %ctx %scope %γ %P %R %task %iter !> %Φ (Hctx & (:inv۰pre) & (:model) & Htask) HΦ".

      wp۰rec.
      iApply (wpｰframeｰwand with "HΦ").
      wp۰pures.

      wp۰bind (𝗳𝗮𝗮 _ _)%E.
      iInv "Hinv" as "(:inv۰inner =1)".
      wp۰faa.
      iDestruct (stateｰagree with "Hstate₁ Hstate₂") as %<-.
      iDestruct (iterationｰagree with "Hiteration₁ Hiteration₂") as %<-.
      iDestruct "Hinv_state" as "(:inv۰state۰init =1)".

      destruct_decide (size Π = 0) as ->%gmultiset_size_empty_inv | HΠ.

      - rewrite gmultiset_size_empty right_id.
        iMod (stateｰupdate Ready with "Hstate₁ Hstate₂") as "(Hstate₁ & Hstate₂)".
        iMod (dependenciesｰdiscard with "Hdependencies_auth") as "#Hdependencies_auth".
        iDestruct "HΔ" as "#HΔ".
        iSplitR "Hctx Ht_task Hstate₁ Hiteration₁ Htask". { iFrameSteps. }
        iIntros "{%} !>".

        wp۰apply+ ("IHrun" with "[$]").
        iSteps.

      - iMod (stateｰupdate Released with "Hstate₁ Hstate₂") as "(Hstate₁ & Hstate₂)".
        iMod (dependenciesｰdiscard with "Hdependencies_auth") as "#Hdependencies_auth".
        iSplitR "Hctx". { iFrameSteps. }
        iSteps.
    }

    { iClear "IHrelease IHrelease_successor".
      setoid_rewrite vertex۰invｰunfold.
      iIntros "%pool %ctx %scope %γ %P %R %π !> %Φ (Hctx & (:inv۰pre) & Hpredecessors_elem & #Hπ) HΦ".

      wp۰rec.
      iApply (wpｰframeｰwand with "HΦ").
      wp۰pures.

      wp۰bind (𝗳𝗮𝗮 _ _)%E.
      iInv "Hinv" as "(:inv۰inner)".
      wp۰faa.
      iDestruct (predecessorsｰelem_of with "Hpredecessors_auth Hpredecessors_elem") as %Hπ.
      iMod (predecessorsｰremove with "Hpredecessors_auth Hpredecessors_elem") as "Hpredecessors_auth".

      destruct state.

      - iDestruct "Hinv_state" as "(:inv۰state۰init)".
        iDestruct (big_sepMSｰinsert₂ with "HΔ Hπ") as "HΔ".
        apply gmultisetｰelem_ofｰsizeｰnonempty in Hπ as ?.
        iSplitR "Hctx".
        { replace (Δ ⊎ Π) with (({[+π+]} ⊎ Δ) ⊎ (Π ∖ {[+π+]})) by multiset_solver.
          iFrameSteps. iPureIntro.
          rewrite gmultiset_size_difference; first multiset_solver.
          rewrite gmultiset_size_singleton.
          lia.
        }
        iSteps.

      - iDestruct "Hinv_state" as "(:inv۰state۰released)".
        iDestruct (big_sepMSｰinsert₂ with "HΔ Hπ") as "-##HΔ".
        iEval (rewrite (comm (⊎))) in "HΔ".
        destruct_decide (size Π = 1) as HΠ.

        + rewrite HΠ.
          assert (Π = {[+π+]}) as ->.
          { apply gmultisetｰsizeｰ1ｰelem_of in HΠ as (π_ & ->).
            set_solver.
          }
          rewrite gmultiset_difference_diag.

          iMod (stateｰupdate Ready with "Hstate₁ Hstate₂") as "(Hstate₁ & Hstate₂)".
          iSplitR "Hctx Hdependencies_auth Ht_task Hstate₁ Hiteration₁ Htask". { iFrameSteps. }
          iIntros "{%} !>".

          wp۰apply+ ("IHrun" with "[$]").
          iSteps.

        + apply gmultisetｰelem_ofｰsizeｰnonempty in Hπ as ?.
          iSplitR "Hctx".
          { replace (Δ ⊎ Π) with ((Δ ⊎ {[+π+]}) ⊎ (Π ∖ {[+π+]})) by multiset_solver.
            iFrameSteps. iPureIntro.
            rewrite gmultiset_size_difference; first multiset_solver.
            rewrite gmultiset_size_singleton.
            lia.
          }
          iSteps.

      - iDestruct "Hinv_state" as "(:inv۰state۰ready)".
        exfalso. set_solver.

      - iDestruct "Hinv_state" as "(:inv۰state۰finished)".
        assert (Π ≠ ∅) as ?%gmultiset_size_non_empty_iff by multiset_solver.
        iSplitR "Hctx".
        { iFrameSteps. iPureIntro.
          rewrite gmultiset_size_difference; first multiset_solver.
          rewrite gmultiset_size_singleton.
          lia.
        }
        iSteps.
    }

    { iClear "IHrun".
      setoid_rewrite vertex۰invｰunfold.
      iIntros "%pool %ctx %scope %γ %iter %P %R %task !> %Φ (Hctx & (:inv۰pre) & #Hready & (:model') & Htask) HΦ".

      wp۰rec.
      wp۰apply+ (pool٠asyncｰspec True True with "[-HΦ $Hctx]"); last iSteps. iIntros "{% ctx scope} %ctx %scope Hctx".
      wp۰pures.

      wp۰bind (_ <-{preds} _)%E.
      iInv "Hinv" as "(:inv۰inner =1)".
      wp۰store.
      iDestruct (stateｰagree with "Hstate₁ Hstate₂") as %<-.
      iMod (stateｰupdate Init with "Hstate₁ Hstate₂") as "(Hstate₁ & Hstate₂)".
      iDestruct "Hinv_state" as "(:inv۰state۰ready =1)".
      iMod dependenciesｰalloc as "(%iter' & Hdependencies_auth)".
      iMod (iterationｰupdate iter' with "Hiteration₁ Hiteration₂") as "(Hiteration₁ & Hiteration₂)".
      iSplitR "Hctx Ht_task Hstate₁ Hiteration₁ Htask".
      { iFrameSteps.
        iExists ∅. rewrite left_id. iSteps.
      }
      iIntros "{%} !>".

      wp۰load.

      rewrite vertex۰wpｰunfold.
      wp۰apply (wpｰwand with "(Htask Hctx [$] [$])") as (res) "{%} (%b & %task & -> & Hctx & (:model) & Hb)".
      destruct b.

      - iDestruct "Hb" as "(HP & #HR)".

        wp۰load.

        awp۰apply (stack_mpmc_2٠closeｰspec with "Hsuccessors_inv") without "Hctx".
        iInv "Hinv" as "(:inv۰inner =2)".
        iDestruct (stateｰagree with "Hstate₁ Hstate₂") as %<-.
        iDestruct "Hinv_state" as "(:inv۰state۰init =2 >)".
        iDestruct "Hinv_successors" as "(:inv۰successors =2)".
        iAaccIntro with "Hsuccessors_model"; iIntros "Hsuccessors_model"; first iFrameSteps.
        iMod (stateｰupdate Finished with "Hstate₁ Hstate₂") as "(Hstate₁ & Hstate₂)".
        iMod (state₁ｰdiscard with "Hstate₁") as "#Hstate₁".
        iDestruct (outputｰproduce with "Houtput_auth HP") as "Houtput_auth".
        iSplitR "Hsuccs". { iFrameSteps. }
        iIntros "!> H£ Hctx {%}".

        iMod (lc_fupd_elim_later with "H£ Hsuccs") as "Hsuccs".
        wp۰apply+ (clist٠iterｰspec (λ _, pool۰context pool ctx scope) with "[$Hctx Hsuccs]"); [done | | iSteps].
        rewrite big_sepL_fmap.
        iApply (big_sepL_impl with "Hsuccs"). iIntros "!> %i %succ _ (:inv۰successor) Hctx".
        wp۰apply+ ("IHrelease_successor" with "[$Hctx $Hpredecessors_elem $Hstate₁]"); last iSteps.
        iApply (vertex۰invｰunfold with "Hinv_succ").

      - wp۰apply+ ("IHrelease" with "[$]").
        iSteps.
    }
  Qed.
  Lemma vertex٠releaseｰspec pool ctx scope γ P R task iter :
    {{{
      pool۰context pool ctx scope ∗
      vertex۰inv γ P R ∗
      vertex۰model γ task iter ∗
      vertex۰wp γ P R task iter
    }}}
      vertex٠release ctx γ
    {{{
      RET ();
      pool۰context pool ctx scope
    }}}.
  Proof.
    iDestruct vertex٠release_runｰspec as "(H & _)".
    iApply "H".
  Qed.
  Lemma vertex٠releaseｰspec' pool ctx scope γ P R task iter :
    {{{
      pool۰context pool ctx scope ∗
      vertex۰inv γ P R ∗
      vertex۰model γ task iter ∗
      ( ∀ pool ctx scope,
        pool۰context pool ctx scope -∗
        vertex۰ready iter -∗
        WP task ctx {{ res,
          ⌜res = true%V⌝ ∗
          pool۰context pool ctx scope ∗
          ▷ P ∗
          ▷ □ R
        }}
      )
    }}}
      vertex٠release ctx γ
    {{{
      RET ();
      pool۰context pool ctx scope
    }}}.
  Proof.
    iIntros "%Φ (Hctx & #Hinv & Hmodel & Htask) HΦ".

    wp۰apply (vertex٠releaseｰspec with "[- HΦ] HΦ").
    rewrite vertex۰wpｰunfold. iFrame "#∗". iSteps.
  Qed.

  Lemma vertex٠yieldｰspec γ task' iter task :
    {{{
      vertex۰model γ task' iter
    }}}
      vertex٠yield γ task
    {{{
      RET false;
      vertex۰model γ task iter
    }}}.
  Proof.
    iIntros "%Φ Hmodel HΦ".

    wp۰rec.
    wp۰apply+ (vertex٠set_taskｰspec with "[$]") as "Hmodel".
    iSteps.
  Qed.
End vertex۰G.

Require zoo_parabs.vertex__opaque.

Please opacify.
