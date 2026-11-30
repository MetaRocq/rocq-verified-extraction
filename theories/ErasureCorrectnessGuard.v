(* Guard-generic copies of lemmas from MetaRocq.ErasurePlugin.ErasureCorrectness.

   The lemmas below are verbatim copies (modulo the changes marked CHANGED) of lemmas of
   MetaRocq's ErasurePlugin/ErasureCorrectness.v. In MetaRocq they were proved in sections
   without a guard-checker context, so the implicit [abstract_guard_impl] argument of the
   erasure pipeline was resolved to the global instance [fake_guard_impl], making the lemmas
   depend on the axiom [fake_guard_impl_properties] (and some on [fake_normalization]).
   Here they are proved inside sections with [Context {guard : abstract_guard_impl}], so that
   they hold for every guard implementation, and normalisation is taken from hypotheses.
   Names and explicit-argument order are kept identical, so importing this file after
   [MetaRocq.ErasurePlugin.ErasureCorrectness] shadows the MetaRocq versions. *)

(* Distributed under the terms of the MIT license. *)
From Stdlib Require Import Program ssreflect ssrbool.
From MetaRocq.Common Require Import Transform config.
From MetaRocq.Utils Require Import bytestring utils.
From MetaRocq.PCUIC Require PCUICAst PCUICAstUtils PCUICProgram.
From MetaRocq.PCUIC Require Import PCUICNormal.
From MetaRocq.SafeChecker Require Import PCUICErrors PCUICWfEnvImpl.
From MetaRocq.Erasure Require EAstUtils ErasureCorrectness EPretty Extract EProgram EConstructorsAsBlocks.
From MetaRocq.Erasure Require Import EWcbvEvalNamed ErasureFunction ErasureFunctionProperties.
From MetaRocq.Erasure Require Import EFirstorder.
From MetaRocq.ErasurePlugin Require Import ETransform Erasure.
From MetaRocq.ErasurePlugin Require ErasureFirstorder.
From MetaRocq.ErasurePlugin.transforms Require Import GuardedToUnguardedFix
  RebuildWfEnv RemoveParams RemoveMatchOnBox InlineProjections
  ConstructorsAsBlocks CoInductiveToInductive PushForce ReorderCstrs Unboxing
  ConstsToValues Inlining ImplementBox ImplementLazyForce.
Import EProgram PCUICProgram.
Import PCUICTransform (template_to_pcuic_transform, pcuic_expand_lets_transform, pcuic_expand_lets_transform_noeta).

(* This is the total erasure function +
  let-expansion of constructor arguments and case branches +
  shrinking of the global environment dependencies +
  the optimization that removes all pattern-matches on propositions. *)

Import Common.Transform.Transform.

#[local] Obligation Tactic := program_simpl.

#[local] Existing Instance extraction_checker_flags.
#[local] Existing Instance PCUICSN.extraction_normalizing.

Import EWcbvEval.
From MetaRocq.ErasurePlugin Require Import ErasureCorrectness.

Import EEnvMap.GlobalContextMap.

From MetaRocq.Erasure Require Import Erasure Extract ErasureFunction.
From MetaRocq.PCUIC Require Import PCUICTyping.
From Equations Require Import Equations.

Import EWcbvEval.
Arguments erase_global_deps _ _ _ _ _ : clear implicits.
Arguments erase_global_deps_fast _ _ _ _ _ _ : clear implicits.

Section GenericFO.
  Context {guard : abstract_guard_impl}.

Section PCUICProof.
  Import PCUICAst.PCUICEnvironment.

  Lemma lookup_env_in_erase_global_deps X_type X deps decls kn normalization_in prf decl :
    EnvMap.EnvMap.fresh_globals decls ->
    EGlobalEnv.lookup_env (erase_global_deps X_type deps X decls normalization_in prf).1 kn = Some decl ->
    exists decl', lookup_global decls kn = Some decl' /\
                  erase_decl_equal erase_mutual_inductive_body decl decl'.
  Proof.
    induction decls in deps, X, normalization_in, prf |- *; cbn [erase_global_deps] => //.
    destruct a => //. destruct g => //.
    - case: (knset_mem_spec k deps) => // hdeps.
      cbn [EGlobalEnv.lookup_env fst lookup_env lookup_global].
      { destruct (eqb_spec kn k) => //.
        intro hl; depelim hl; cbn. intro e; noconf e.
        eexists; split; eauto. cbn; eauto.
        intros hl. cbn. eapply IHdecls. now depelim hl. }
      { intros hl. depelim hl.
        intros hl'.
        eapply IHdecls in hl. destruct hl.
        exists x.
        cbn.
        destruct (eqb_spec kn k) => //. subst k.
        destruct H0.
        now eapply PCUICWeakeningEnv.lookup_global_Some_fresh in H0.
        exact hl'. }
    - intros hf; depelim hf.
      case: (knset_mem_spec k deps) => // hdeps.
      cbn [EGlobalEnv.lookup_env fst lookup_env lookup_global].
      { destruct (eqb_spec kn k) => //; cbn.
        intros hl. noconf hl. subst k. eexists; split; cbn; eauto. cbn; eauto.
        intros hl'. eapply IHdecls => //. tea. }
      { intros hl'. eapply IHdecls in hf; tea. destruct hf.
        exists x.
        cbn.
        destruct (eqb_spec kn k) => //. subst k.
        destruct H0.
        now eapply PCUICWeakeningEnv.lookup_global_Some_fresh in H0. }
    Qed.

  Lemma erase_tranform_noeta_firstorder (wfl := default_wcbv_flags)
    {p : Transform.program global_env_ext_map PCUICAst.term} {pr v i u args}
    {normalization_in : PCUICSN.NormalizationIn p.1} :
    forall (wt : p.1 ;;; [] |- p.2 : PCUICAst.mkApps (PCUICAst.tInd i u) args),
    axiom_free p.1 ->
    @PCUICFirstorder.firstorder_ind p.1 (PCUICFirstorder.firstorder_env p.1) i ->
    PCUICWcbvEval.eval p.1 p.2 v ->
    forall ep, transform erase_transform_noeta p pr = ep ->
      erase_preserves_inductives p.1 ep.1 /\
      ∥ EWcbvEval.eval ep.1 ep.2 (compile_value_erase v []) ∥ /\
      firstorder_evalue ep.1 (compile_value_erase v []).
  Proof.
    destruct p as [Σ t]; cbn.
    intros ht ax fo ev [Σe te]; cbn.
    unfold erase_program, erase_pcuic_program.
    set (obl := ETransform.erase_pcuic_program_obligation_6 _ _ _ _ _ _).
    move: obl.
    rewrite /erase_global_fast.
    set (prf0 := fun (Σ0 : global_env) => _).
    set (prf1 := fun (Σ0 : global_env_ext) => _).
    set (prf2 := fun (Σ0 : global_env_ext) => _).
    set (prf3 := fun (Σ0 : global_env) => _).
    set (prf4 := fun n (H : n < _) => _).
    set (gext := PCUICWfEnv.abstract_make_wf_env_ext _ _ _).
    set (et := erase _ _ _ _ _).
    set (g := build_wf_env_from_env _ _).
    assert (hprefix: forall Σ0 : global_env, PCUICWfEnv.abstract_env_rel g Σ0 -> declarations Σ0 = declarations g).
    { intros Σ' eq; cbn in eq. rewrite eq; reflexivity. }
    destruct (@erase_global_deps_fast_erase_global_deps (EAstUtils.term_global_deps et) optimized_abstract_env_impl g
      (declarations Σ) prf4 prf3 hprefix) as [nin' eq].
    cbn [fst snd].
    rewrite eq.
    set (eg := erase_global_deps _ _ _ _ _ _).
    intros obl.
    epose proof (@erase_correct_strong optimized_abstract_env_impl g Σ.2 prf0 t v i u args _ _ hprefix prf1 prf2 Σ eq_refl ax ht fo).
    pose proof (proj1 pr) as [[]].
    forward H. eapply PCUICClassification.wcbveval_red; tea.
    assert (PCUICFirstorder.firstorder_value Σ [] v).
    { eapply PCUICFirstorder.firstorder_value_spec; tea. apply w. constructor.
      eapply PCUICClassification.subject_reduction_eval; tea.
      eapply PCUICWcbvEval.eval_to_value; tea. }
    forward H.
    { intros [v' redv]. eapply PCUICNormalization.firstorder_value_irred; tea. }
    destruct H as [wt' [ev' fo']].
    assert (erase optimized_abstract_env_impl (PCUICWfEnv.abstract_make_wf_env_ext (X_type:=optimized_abstract_env_impl) g Σ.2 prf0) [] v wt' =
      compile_value_erase v []).
    { clear -H0.
      clearbody prf0 prf1.
      destruct pr as [].
      destruct s as [[]].
      epose proof (erases_erase (X_type := optimized_abstract_env_impl) wt' _ eq_refl).
      eapply erases_firstorder' in H; eauto. }
    rewrite H in ev', fo'.
    intros [=]; subst te Σe.
    split => //.
    cbn. subst eg.
    intros kn decl decl' hl hl'.
    eapply lookup_env_in_erase_global_deps in hl as [decl'' [hl eq']].
    rewrite /lookup_env hl in hl'. now noconf hl'.
    eapply wf_fresh_globals, w.
  Qed.

  Lemma erase_tranform_firstorder (wfl := default_wcbv_flags)
    {p : Transform.program global_env_ext_map PCUICAst.term} {pr v i u args}
    {normalization_in : PCUICSN.NormalizationIn p.1} :
    forall (wt : p.1 ;;; [] |- p.2 : PCUICAst.mkApps (PCUICAst.tInd i u) args),
    axiom_free p.1 ->
    @PCUICFirstorder.firstorder_ind p.1 (PCUICFirstorder.firstorder_env p.1) i ->
    PCUICWcbvEval.eval p.1 p.2 v ->
    forall ep, transform erase_transform p pr = ep ->
      erase_preserves_inductives p.1 ep.1 /\
      ∥ EWcbvEval.eval ep.1 ep.2 (compile_value_erase v []) ∥ /\
      firstorder_evalue ep.1 (compile_value_erase v []).
  Proof.
    intros wt ax fo ev ep. rewrite erase_transform_noeta_pre.
    now eapply erase_tranform_noeta_firstorder.
  Qed.

    Lemma erase_transform_noeta_preserves_inductives (p : pcuic_program) pr :
    erase_preserves_inductives p.1 (transform erase_transform_noeta p pr).1.
  Proof.
    destruct p as [Σ t]. cbn.
    unfold erase_program, erase_pcuic_program. cbn [fst snd].
    rewrite /erase_global_fast.
    match goal with
    |- context [erase_global_deps_fast ?deps ?X_type ?X ?decls
        ?normalization_in ?hprefix ] =>
      have heq := @erase_global_deps_fast_erase_global_deps deps X_type X
        decls normalization_in hprefix
    end; cbn in heq.
    specialize (heq (fun Σ eq => f_equal declarations eq)).
    destruct heq as [nin' eq]; rewrite eq; clear eq.
    intros kn decl decl' hl hl'.
    eapply lookup_env_in_erase_global_deps in hl as [decl'' [hl eq']].
    rewrite /lookup_env hl in hl'. now noconf hl'.
    destruct pr as [[[w ?]] ?]. eapply wf_fresh_globals, w.
  Qed.

  Lemma erase_transform_preserves_inductives (p : pcuic_program) pr :
    erase_preserves_inductives p.1 (transform erase_transform p pr).1.
  Proof.
    rewrite erase_transform_noeta_pre. apply erase_transform_noeta_preserves_inductives.
  Qed.
End PCUICProof.
Lemma erase_transform_noeta_fo_gen (p : pcuic_program) pr :
  PCUICFirstorder.firstorder_value p.1 [] p.2 ->
  forall ep, transform erase_transform_noeta p pr = ep ->
  ep.2 = compile_value_erase p.2 [].
Proof.
  destruct p as [Σ t]. cbn.
  intros hev ep <-. move: hev pr.
  unfold erase_program, erase_pcuic_program; cbn -[erase PCUICWfEnv.abstract_make_wf_env_ext].
  intros fo pr.
  set (prf0 := fun (Σ0 : PCUICAst.PCUICEnvironment.global_env_ext) => _).
  set (prf1 := fun (Σ0 : PCUICAst.PCUICEnvironment.global_env_ext) => _).
  clearbody prf0 prf1.
  destruct pr as [].
  destruct s as [[]].
  epose proof (erases_erase (X_type := optimized_abstract_env_impl) prf1 _ eq_refl).
  eapply erases_firstorder' in H; eauto.
Qed.

Lemma erase_transform_fo_gen (p : pcuic_program) pr :
  PCUICFirstorder.firstorder_value p.1 [] p.2 ->
  forall ep, transform erase_transform p pr = ep ->
  ep.2 = compile_value_erase p.2 [].
Proof.
  rewrite erase_transform_noeta_pre. apply erase_transform_noeta_fo_gen.
Qed.

Lemma erase_transform_fo (p : pcuic_program) pr :
  PCUICFirstorder.firstorder_value p.1 [] p.2 ->
  transform erase_transform p pr = ((transform erase_transform p pr).1, compile_value_erase p.2 []).
Proof.
  intros fo.
  set (tr := transform _ _ _).
  change tr with (tr.1, tr.2). f_equal.
  eapply erase_transform_fo_gen; tea. reflexivity.
Qed.
End GenericFO.

Import MetaRocq.Common.Transform.
From Stdlib Require Import Morphisms.

Section ErasureFunction.
  Import PCUICAst PCUICAst.PCUICEnvironment PCUIC.PCUICConversion PCUICArities PCUICSpine PCUICOnFreeVars PCUICWellScopedCumulativity.
  Import EAst EAstUtils EWcbvEval EArities.


  (* CHANGED: explicit [NormalizationIn] hypothesis instead of the global [fake_normalization]. *)
  Lemma pcuic_function_value (wfl := default_wcbv_flags)
    {guard_impl : abstract_guard_impl}
    (cf:=config.extraction_checker_flags) {Σ : global_env_ext} {f na A B}
    (wfΣ : wf_ext Σ) (axfree : axiom_free Σ) (wf : Σ ;;; [] |- f : PCUICAst.tProd na A B)
    (Normalisation : PCUICSN.NormalizationIn Σ) : { v & PCUICWcbvEval.eval Σ f v }.
  Proof.
    eapply (PCUICNormalization.wcbv_normalization wfΣ axfree wf).
  Qed.

  Lemma erase_function_to_function_strict (wfl := default_wcbv_flags)
    {guard_impl : abstract_guard_impl}
    (cf:=config.extraction_checker_flags) (Σ:global_env_ext_map) f v' na A B
    (wf : ∥ Σ ;;; [] |- f : PCUICAst.tProd na A B ∥) pr :
    axiom_free Σ ->
    ∥ nisErasable Σ [] f ∥ ->
    let (Σ', f') := transform erase_transform (Σ, f) pr in
    eval Σ' f' v' -> isFunctionS v' = true.
  Proof.
    (* CHANGED: normalisation is obtained from the precondition [pr]. *)
    intros axfree nise.
    pose proof (proj1 (proj2 (proj2 pr))) as nin.
    destruct pr as [[]]. destruct wf.
    epose proof (pcuic_function_value w.1 axfree X (nin w.1)) as [v hv].
    eapply erase_function_strict; tea. now sq.
  Qed.

  Lemma erase_function_to_function (wfl := default_wcbv_flags)
    {guard_impl : abstract_guard_impl}
    (cf:=config.extraction_checker_flags) (Σ:global_env_ext_map) f v' na A B
    (wf : ∥ Σ ;;; [] |- f : PCUICAst.tProd na A B ∥) pr :
    axiom_free Σ ->
    ∥ nisErasable Σ [] f ∥ ->
    let (Σ', f') := transform erase_transform (Σ, f) pr in
    eval Σ' f' v' -> isFunction v' = true.
  Proof.
    (* CHANGED: normalisation is obtained from the precondition [pr]. *)
    intros axfree nise.
    pose proof (proj1 (proj2 (proj2 pr))) as nin.
    destruct pr as [[]]. destruct wf.
    epose proof (pcuic_function_value w.1 axfree X (nin w.1)) as [v hv].
    eapply erase_function; tea. now sq.
  Qed.
End ErasureFunction.

Import EWellformed.
Import EAstUtils.
Import EInlining.

Section GenericLambdaBox.
  Context {guard : abstract_guard_impl}.

Lemma transform_erase_pres_term
  (p p' : program global_env_ext_map PCUICAst.term) pre pre' :
  extends_global_env p.1 p'.1 ->
  p.2 = p'.2 ->
  (transform erase_transform p pre).2 =
  (transform erase_transform p' pre').2.
Proof.
  destruct p as [ctx t], p' as [ctx' t']. cbn.
  intros hg heq; subst t'. eapply ErasureFunction.erase_irrel_global_env.
  eapply equiv_env_inter_hlookup.
  intros ? ?; cbn. intros -> ->. cbn. now eapply extends_global_env_equiv_env.
Qed.

(** ** The verified pipeline on erased programs

  [verified_lambdabox_pipeline] is the erasure stage
  ([guarded_to_unguarded_fix], [remove_params_optimization]) followed by
  [ETransform.tr (verified_lambdabox_etransform econf)]: its properties are
  the fields of [verified_lambdabox_etransform]. *)

End GenericLambdaBox.

Section GenericPCUICErase.
  Context {guard : abstract_guard_impl}.

Section PCUICErase.
  Import PCUICAst PCUICAstUtils PCUICEtaExpand PCUICWfEnv.

  Definition lift_wfext (Σ : global_env_ext_map) (wfΣ : ∥ wf_ext Σ ∥) :
    let wfe := build_wf_env_from_env Σ.1 (map_squash (wf_ext_wf Σ) wfΣ) in
    (forall Σ' : global_env, Σ' ∼ wfe -> ∥ wf_ext (Σ', Σ.2) ∥).
  Proof.
    intros wfe; cbn; intros ? ->. apply wfΣ.
  Qed.

  (* (forall Σ : global_env, Σ ∼ X -> ∥ wf_ext (Σ, univs) ∥) *)
  Lemma snd_erase_pcuic_program {no : PCUICSN.normalizing_flags} {guard_impl : abstract_guard_impl} (p : pcuic_program) (nin : wf_ext p.1 -> PCUICSN.NormalizationIn p.1)
    (nin' : wf_ext p.1 -> PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn p.1)
    (wfΣ : ∥ wf_ext p.1 ∥) (wt : ∥ ∑ T : term, p.1;;; [] |- p.2 : T ∥) :
    let wfe := build_wf_env_from_env p.1.1 (map_squash (wf_ext_wf p.1) wfΣ) in
    let Xext := abstract_make_wf_env_ext (X_type := optimized_abstract_env_impl) wfe p.1.2 (lift_wfext p.1 wfΣ) in
    exists wt' nin'', (@erase_pcuic_program guard_impl p nin nin' wfΣ wt).2 = erase optimized_abstract_env_impl (normalization_in := nin'') Xext [] p.2 wt'.
  Proof.
    unfold erase_pcuic_program.
    cbn -[erase]. do 2 eexists. eapply ErasureFunction.erase_irrel_global_env.
    red. cbn. intros. split => //.
    Unshelve. intros ? ->. destruct wt as [[T wt]]. now econstructor.
    destruct wfΣ.
    intros ? ? ->. now eapply nin.
  Qed.

  Definition wt'_erase_pcuic_program {no : PCUICSN.normalizing_flags} {guard_impl : abstract_guard_impl} (p : pcuic_program)
    (wfΣ : ∥ wf_ext p.1 ∥) (wt : ∥ ∑ T : term, p.1;;; [] |- p.2 : T ∥) :
    let wfe := build_wf_env_from_env p.1.1 (map_squash (wf_ext_wf p.1) wfΣ) in
    let Xext := abstract_make_wf_env_ext (X_type := optimized_abstract_env_impl) wfe p.1.2 (lift_wfext p.1 wfΣ) in
    forall Σ : global_env_ext, Σ ∼_ext abstract_make_wf_env_ext (X_type := optimized_abstract_env_impl) wfe p.1.2 (fun (Σ0 : global_env) (H : Σ0 ∼ wfe) => ETransform.erase_pcuic_program_obligation_1 guard_impl p wfΣ Σ0 H) -> welltyped Σ [] p.2.
    intros.
    refine ((let 'sq s as wt' := wt return (wt' = wt -> welltyped Σ [] p.2) in
      let '(T; ty) as s0 := s return (sq s0 = wt -> welltyped Σ [] p.2) in
          fun _ : sq (T; ty) = wt => iswelltyped (eq_rect (p.1 : global_env_ext) (fun Σ0 : global_env_ext => Σ0;;; [] |- p.2 : T) ty Σ (ETransform.erase_pcuic_program_obligation_3 guard_impl p wfΣ Σ H)))
         eq_refl).
  Defined.

  Definition erase_nin {no : PCUICSN.normalizing_flags} {guard_impl : abstract_guard_impl} (p : pcuic_program) (nin : wf_ext p.1 -> PCUICSN.NormalizationIn p.1)
    (wfΣ : ∥ wf_ext p.1 ∥) :=
    fun (Σ : global_env_ext) (H : wf_ext Σ) (H0 : Σ = abstract_make_wf_env_ext (X_type := optimized_abstract_env_impl) (build_wf_env_from_env p.1.1 (map_squash (wf_ext_wf p.1) wfΣ)) p.1.2 (fun (Σ0 : global_env) (H0 : Σ0 = p.1.1) => ETransform.erase_pcuic_program_obligation_1 guard_impl p wfΣ Σ0 H0)) =>
    ETransform.erase_pcuic_program_obligation_2 guard_impl p nin wfΣ Σ H H0 .

  Lemma fst_erase_pcuic_program {no : PCUICSN.normalizing_flags} {guard_impl : abstract_guard_impl} (p : pcuic_program) (nin : wf_ext p.1 -> PCUICSN.NormalizationIn p.1)
    (nin' : wf_ext p.1 -> PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn p.1)
    (wfΣ : ∥ wf_ext p.1 ∥) (wt : ∥ ∑ T : term, p.1;;; [] |- p.2 : T ∥) :
    let wfe := build_wf_env_from_env p.1.1 (map_squash (wf_ext_wf p.1) wfΣ) in
    let Xext := abstract_make_wf_env_ext (X_type := optimized_abstract_env_impl (guard := guard_impl)) wfe p.1.2 (lift_wfext p.1 wfΣ) in
    let nin'' := erase_nin p nin wfΣ in
    let er := erase optimized_abstract_env_impl (normalization_in := nin'') Xext [] p.2 (wt'_erase_pcuic_program p wfΣ wt) in
    exists hprefix nin2 hfr,
    (@erase_pcuic_program guard_impl p nin nin' wfΣ wt).1 =
    make (erase_global_deps optimized_abstract_env_impl (term_global_deps er) wfe (declarations p.1) nin2 hprefix).1 hfr.
  Proof.
    intros.
    unfold erase_pcuic_program. rewrite -/wfe -/nin' -/Xext.
    cbn -[erase abstract_make_wf_env_ext].
    set (er' := erase _ _ _ _ _).
    assert (er = er').
    { subst er er'.
      eapply ErasureFunction.erase_irrel_global_env.
      red. cbn. intros. split => //. }
    rewrite /erase_global_fast.
    set(prf := fun (n : nat) => _).
    set(prf' := fun (Σ : global_env) => _).
    unshelve eexists. intros ? ->; reflexivity.
    epose proof (@erase_global_deps_fast_erase_global_deps (term_global_deps er') optimized_abstract_env_impl wfe (declarations p.1) _ _ _) as [nin2 eq].
    exists nin2.
    set(prf'' := fun (Σ : global_env) => _).
    set(prf''' := ETransform.erase_pcuic_program_obligation_6 _ _ _ _ _ _).
    cbn zeta in prf'''. unfold erase_global_fast in prf'''.
    clearbody prf'''.
    revert prf'''. rewrite eq -H. intros prf'''.
    exists prf'''. f_equal.
    Unshelve. apply prf'.
  Qed.

  Lemma fst_erase_pcuic_program' {no : PCUICSN.normalizing_flags} {guard_impl : abstract_guard_impl} (p : pcuic_program) (nin : wf_ext p.1 -> PCUICSN.NormalizationIn p.1)
    (nin' : wf_ext p.1 -> PCUICWeakeningEnvSN.normalizationInAdjustUniversesIn p.1)
    (wfΣ : ∥ wf_ext p.1 ∥) (wt : ∥ ∑ T : term, p.1;;; [] |- p.2 : T ∥) :
    expanded p.1 [] p.2 ->
    let wfe := build_wf_env_from_env p.1.1 (map_squash (wf_ext_wf p.1) wfΣ) in
    let Xext := abstract_make_wf_env_ext (X_type := optimized_abstract_env_impl (guard := guard_impl)) wfe p.1.2 (lift_wfext p.1 wfΣ) in
    forall wt' nin'',
    let er := erase optimized_abstract_env_impl (normalization_in := nin'') Xext [] p.2 wt' in
    EEtaExpandedFix.expanded (@erase_pcuic_program guard_impl p nin nin' wfΣ wt).1 [] er.
  Proof.
    intros.
    unfold erase_pcuic_program. rewrite -/wfe -/nin' -/Xext.
    cbn -[erase abstract_make_wf_env_ext].
    set (er' := erase _ _ _ _ _).
    assert (er = er') as <-.
    { subst er er'.
      eapply ErasureFunction.erase_irrel_global_env.
      red. cbn. intros. split => //. }
    rewrite /erase_global_fast.
    epose proof erase_global_deps_fast_erase_global_deps as [nin2 eq].
    erewrite eq. clear eq.
    eapply expanded_erase; revgoals; tea. cbn. reflexivity.
    Unshelve. cbn; intros ? ->; reflexivity.
  Qed.

  Lemma erase_noeta_eta_app (Σ : global_env_ext_map) t u pre :
    ~ ∥ isErasable Σ [] (tApp t u) ∥ ->
    PCUICEtaExpand.expanded Σ [] t ->
    exists pre' pre'',
    let trapp := transform erase_transform_noeta (Σ, PCUICAst.tApp t u) pre in
    let trt := transform erase_transform_noeta (Σ, t) pre' in
    let tru := transform erase_transform_noeta (Σ, u) pre'' in
    EEtaExpandedFix.isEtaExp trt.1 [] trt.2 /\
    EGlobalEnv.extends trt.1 trapp.1 /\
    EGlobalEnv.extends tru.1 trapp.1 /\
    trapp = (trapp.1, EAst.tApp trt.2 tru.2).
  Proof.
    intros er etat.
    unshelve eexists.
    { destruct pre as [[[wfΣ [T tyapp]]] nin]. split => //. sq. split => //.
      eapply PCUICInversion.inversion_App in tyapp as [na [A [B [hp [hu hcum]]]]].
      now eexists. apply wfΣ. }
    unshelve eexists.
    { destruct pre as [[[wfΣ [T tyapp]]] nin]. split => //. sq. split => //.
      eapply PCUICInversion.inversion_App in tyapp as [na [A [B [hp [hu hcum]]]]].
      now eexists. apply wfΣ. }
    unfold transform, erase_transform_noeta. cbn -[erase_program].
    unfold erase_program.
    set (prf := map_squash _ _); clearbody prf.
    set (prf0 := map_squash _ _); clearbody prf0.
    set (prf1 := map_squash _ _); clearbody prf1.
    set (prf2 := map_squash _ _); clearbody prf2.
    set (prf3 := map_squash _ _); clearbody prf3.
    set (prf4 := map_squash _ _); clearbody prf4.
    set (erp := erase_pcuic_program (_, tApp _ _) _ _).
    destruct erp eqn:heq. f_equal. subst erp.
    pose proof (f_equal snd heq). cbn -[erase_pcuic_program] in H.
    rewrite -{}H.
    match goal with
    [ |- context [ @erase_pcuic_program ?guard (?Σ, tApp ?t ?u) ?nin ?nin' ?prf ?prf' ] ] =>
    destruct (snd_erase_pcuic_program (Σ, tApp t u) nin nin' prf prf') as [wt' [nin'' ->]]
    end. cbn [fst snd].
    rewrite (erase_mkApps _ _ [u]).
    { cbn; intros ? ->. destruct prf4 as [[? hu]]. repeat constructor. cbn in hu. eexists. exact hu. }
    intros.
    cbn [E.mkApps erase_terms].
    match goal with
    [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
    destruct (snd_erase_pcuic_program p nin nin' prf prf') as [wt'' [nin''' ->]]
    end.
    split; [|split; [|split]].
    - cbn [fst snd]. eapply EEtaExpandedFix.expanded_isEtaExp.
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
        epose proof (fst_erase_pcuic_program' p nin nin' prf prf' etat)
      end.
      eapply H.
    - clear -er heq. apply (f_equal fst) in heq. cbn [fst] in heq. rewrite -heq. clear -er.
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
        set (ninprf := nin); clearbody ninprf;
        set (ninprf' := nin'); clearbody ninprf';
        epose proof (fst_erase_pcuic_program p ninprf ninprf' prf prf')
      end.
      destruct H as [hpref [ning [hfr ->]]].
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
        set (ninprf0 := nin); clearbody ninprf0;
        set (ninprf0' := nin'); clearbody ninprf0';
        epose proof (fst_erase_pcuic_program p ninprf0 ninprf0' prf prf')
      end.
      destruct H as [hpref' [ning' [hfr' ->]]].
      cbn -[erase_global_deps term_global_deps erase abstract_make_wf_env_ext build_wf_env_from_env].
      rewrite !erase_global_deps_erase_global.
      (* assert (wfg : wf_glob (erase_global (build_wf_env_from_env Σ.1 (map_squash (wf_ext_wf Σ) prf))). *)
      erewrite -> @filter_deps_filter.
      2:{ eapply erase_global_wf_glob. }
      erewrite -> @filter_deps_filter.
      2:{ eapply erase_global_wf_glob. }
      assert (prf = prf1) by apply proof_irrelevance.
      assert (hpref = hpref') by apply proof_irrelevance. subst prf1 hpref'.
      assert (ning = ning') by apply proof_irrelevance. subst ning'.
      eapply extends_filter_impl.
      2:{ eapply erase_global_wf_glob. }
      intros x. unfold flip.
      clear -er.
      set (env := abstract_make_wf_env_ext _ _ _).
      match goal with
      [ |- context [ @erase ?X_type ?X ?nin ?G (tApp _ _) ?wt ] ] =>
        unshelve epose proof (@erase_mkApps X_type X nin G t [u] wt (wt'_erase_pcuic_program (Σ, t) prf prf0))
      end.
      assert (hargs : forall Σ : global_env_ext, Σ ∼_ext env -> ∥ All (welltyped Σ []) [u] ∥).
      { cbn; intros ? ->. do 2 constructor; auto. destruct prf. destruct prf2 as [[T HT]]. eapply PCUICInversion.inversion_App in HT as HT'.
        destruct HT' as [na [A [B [Hp []]]]]. now eexists. eapply w. }
      specialize (H hargs).
      forward H by repeat constructor.
      forward H. { cbn; intros ? ->. exact er. }
      rewrite H. rewrite term_global_deps_mkApps. intros hin. eapply KernameSet.mem_spec.
      rewrite global_deps_union. eapply KernameSet.union_spec. left.
      eapply KernameSet.mem_spec in hin. clear -hin.
      set (er0 := @erase _ _ _ _ _ _) in hin.
      set (er1 := @erase _ _ _ _ _ _).
      assert (er0 = er1). { unfold er0, er1. eapply ErasureFunction.erase_irrel_global_env. intro. cbn. intros -> ? ->; cbn; intuition eauto. }
      now rewrite -H.
    - clear -prf0 er heq etat. apply (f_equal fst) in heq. cbn [fst] in heq. rewrite -heq. clear -er etat prf0.
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
        set (ninprf := nin); clearbody ninprf;
        set (ninprf' := nin'); clearbody ninprf';
        epose proof (fst_erase_pcuic_program p ninprf ninprf' prf prf')
      end.
      destruct H as [hpref [ning [hfr ->]]].
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
        set (ninprf0 := nin); clearbody ninprf0;
        set (ninprf0' := nin'); clearbody ninprf0';
        epose proof (fst_erase_pcuic_program p ninprf0 ninprf0' prf prf')
      end.
      destruct H as [hpref' [ning' [hfr' ->]]].
      cbn -[erase_global_deps term_global_deps erase abstract_make_wf_env_ext build_wf_env_from_env].
      rewrite !erase_global_deps_erase_global.
      (* assert (wfg : wf_glob (erase_global (build_wf_env_from_env Σ.1 (map_squash (wf_ext_wf Σ) prf))). *)
      erewrite -> @filter_deps_filter.
      2:{ eapply erase_global_wf_glob. }
      erewrite -> @filter_deps_filter.
      2:{ eapply erase_global_wf_glob. }
      assert (prf3 = prf1) by apply proof_irrelevance.
      assert (hpref = hpref') by apply proof_irrelevance. subst prf1 hpref'.
      assert (ning = ning') by apply proof_irrelevance. subst ning'.
      eapply extends_filter_impl.
      2:{ eapply erase_global_wf_glob. }
      intros x. unfold flip.
      clear -er prf0.
      set (env := abstract_make_wf_env_ext _ _ _).
      match goal with
      [ |- context [ @erase ?X_type ?X ?nin ?G (tApp _ _) ?wt ] ] =>
        unshelve epose proof (@erase_mkApps X_type X nin G t [u] wt (wt'_erase_pcuic_program (Σ, t) prf3 prf0))
      end.
      assert (hargs : forall Σ : global_env_ext, Σ ∼_ext env -> ∥ All (welltyped Σ []) [u] ∥).
      { cbn; intros ? ->. do 2 constructor; auto. destruct prf4 as [[T HT]]. eexists; eapply HT. }
      specialize (H hargs).
      forward H by repeat constructor.
      forward H. { cbn; intros ? ->. exact er. }
      rewrite H. rewrite term_global_deps_mkApps. intros hin. eapply KernameSet.mem_spec.
      rewrite global_deps_union. eapply KernameSet.union_spec. right. cbn [erase_terms].
      eapply KernameSet.mem_spec in hin. clear -hin.
      set (er0 := @erase _ _ _ _ _ _) in hin.
      set (er1 := @erase _ _ _ _ _ _).
      assert (er0 = er1). { unfold er0, er1. eapply ErasureFunction.erase_irrel_global_env. intro. cbn. intros -> ? ->; cbn; intuition eauto. }
      rewrite -H. cbn. rewrite global_deps_union. eapply KernameSet.union_spec. now left.
    - f_equal. f_equal. eapply ErasureFunction.erase_irrel_global_env. red. cbn. intros; split => //.
      match goal with
      [ |- context [ @erase_pcuic_program ?guard ?p ?nin ?nin' ?prf ?prf' ] ] =>
      destruct (snd_erase_pcuic_program p nin nin' prf prf') as [wt''' [nin'''' ->]]
      end. eapply ErasureFunction.erase_irrel_global_env. red. cbn. intros; split => //.
      - intros. constructor.
      - now cbn; intros ? ->.
      - cbn; intros ? ->. destruct prf0 as [[? wtt]]. eexists; apply wtt.
  Qed.

  Lemma erase_eta_app (Σ : global_env_ext_map) t u pre :
    ~ ∥ isErasable Σ [] (tApp t u) ∥ ->
    PCUICEtaExpand.expanded Σ [] t ->
    exists pre' pre'',
    let trapp := transform erase_transform (Σ, PCUICAst.tApp t u) pre in
    let trt := transform erase_transform (Σ, t) pre' in
    let tru := transform erase_transform (Σ, u) pre'' in
    EEtaExpandedFix.isEtaExp trt.1 [] trt.2 /\
    EGlobalEnv.extends trt.1 trapp.1 /\
    EGlobalEnv.extends tru.1 trapp.1 /\
    trapp = (trapp.1, EAst.tApp trt.2 tru.2).
  Proof.
    intros er etat.
    unshelve eexists.
    { destruct pre as [[] []]. cbn in *. split => //. 2:split => //.
      destruct X. split. split => //. destruct s as [appty tyapp].
      eapply PCUICInversion.inversion_App in tyapp as [na [A [B [hp [hu hcum]]]]]. now eexists.
      cbn. apply w.
      destruct H; split => //. }
    unshelve eexists.
    { destruct pre as [[] []]. cbn in *. split => //. 2:split => //.
      destruct X. split. split => //. destruct s as [appty tyapp].
      eapply PCUICInversion.inversion_App in tyapp as [na [A [B [hp [hu hcum]]]]]. now eexists.
      cbn. apply w.
      destruct H; split => //. cbn. cbn in H1. now eapply expanded_tApp_arg in H1. }
    destruct (erase_noeta_eta_app Σ t u (erase_transform_pre_noeta _ pre) er etat)
      as [pt [pu H]].
    have irr : forall p (pr pr' : Transform.pre erase_transform_noeta p),
      transform erase_transform_noeta p pr = transform erase_transform_noeta p pr'.
    { intros p pr pr'. now rewrite (proof_irrelevance _ pr pr'). }
    cbv zeta. rewrite !erase_transform_noeta_pre.
    rewrite (irr _ (erase_transform_pre_noeta _ _) pt).
    rewrite (irr _ (erase_transform_pre_noeta _ _) pu).
    exact H.
  Qed.

  Lemma expand_lets_eta_app (Σ : global_env_ext_map) t u K pre :
    ~ ∥ isErasable Σ [] (tApp t u) ∥ ->
    PCUICEtaExpand.expanded Σ [] t ->
    exists pre' pre'',
    transform (pcuic_expand_lets_transform K) (Σ, PCUICAst.tApp t u) pre =
    ((transform (pcuic_expand_lets_transform K) (Σ, PCUICAst.tApp t u) pre).1,
      tApp (transform (pcuic_expand_lets_transform K) (Σ, t) pre').2
        (transform (pcuic_expand_lets_transform K) (Σ, u) pre'').2).
  Proof.
    intros er etat.
    unshelve eexists.
    { destruct pre as [[] []]. cbn in *. split => //. 2:split => //.
      destruct X. split. split => //. destruct s as [appty tyapp].
      eapply PCUICInversion.inversion_App in tyapp as [na [A [B [hp [hu hcum]]]]]. now eexists.
      cbn. apply w.
      destruct H; split => //. }
    unshelve eexists.
    { destruct pre as [[] []]. cbn in *. split => //. 2:split => //.
      destruct X. split. split => //. destruct s as [appty tyapp].
      eapply PCUICInversion.inversion_App in tyapp as [na [A [B [hp [hu hcum]]]]]. now eexists.
      cbn. apply w.
      destruct H; split => //. cbn. cbn in H1. now eapply expanded_tApp_arg in H1. }
    reflexivity.
  Qed.

  Lemma isErasable_lets (p : pcuic_program) :
    wf p.1 ->
    isErasable p.1 [] p.2 -> isErasable (PCUICExpandLets.expand_lets_program p).1 []
      (PCUICExpandLets.expand_lets_program p).2.
  Proof.
    intros wfΣ. destruct p as [Σ t]. cbn.
    unfold isErasable.
    intros [T [tyT pr]].
    eapply (PCUICExpandLetsCorrectness.expand_lets_sound (cf := extraction_checker_flags)) in tyT.
    exists (PCUICExpandLets.trans T). split => //.
    destruct pr => //. left => //. now rewrite PCUICExpandLetsCorrectness.isArity_trans in i. right.
    destruct s as [u []]; exists u; split => //.
    eapply (PCUICExpandLetsCorrectness.expand_lets_sound (cf := extraction_checker_flags)) in t0.
    now cbn in t0.
  Qed.

  Import PCUICWellScopedCumulativity PCUICFirstorder PCUICNormalization PCUICReduction PCUIC.PCUICConversion PCUICPrincipality.
  Import PCUICExpandLets PCUICExpandLetsCorrectness.
  Import PCUICOnFreeVars PCUICSigmaCalculus.

  Lemma nisErasable_lets (p : pcuic_program) :
    wf_ext p.1 ->
    nisErasable p.1 [] p.2 ->
    nisErasable (PCUICExpandLets.expand_lets_program p).1 []
      (PCUICExpandLets.expand_lets_program p).2.
  Proof.
    intros wfΣ.  destruct p as [Σ t]. cbn in *.
    unfold nisErasable.
    intros [T [u [Hty Hnf Har Hsort Hprop]]].
    pose proof (PCUICExpandLetsCorrectness.expand_lets_sound (cf := extraction_checker_flags) Hty).
    exists (PCUICExpandLets.trans T), u. split => //.
    cbn. eapply (proj2 (trans_ne_nf Σ [] _) Hnf). eapply PCUICClosedTyp.subject_is_open_term; tea.
    now rewrite -isArity_trans.
    now eapply (PCUICExpandLetsCorrectness.expand_lets_sound (cf := extraction_checker_flags)) in Hsort.
  Qed.

  (* Beware, this internally uses preservation of observations and determinism of evaluation
     from the canonical evaluation of [f] in the source to the evaluation in the target.
    *)
  Lemma transform_erasure_pipeline_function
    (wfl := default_wcbv_flags)
    (cf:=config.extraction_checker_flags) (Σ:global_env_ext_map)
    {f v' na A B}
    (wf : ∥ Σ ;;; [] |- f : PCUICAst.tProd na A B ∥) pr econf :
    axiom_free Σ ->
    ∥ nisErasable Σ [] f ∥ ->
    let tr := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, f) pr in
    eval (wfl := extraction_wcbv_flags) tr.1 tr.2 v' -> isFunction v' = true.
  Proof.
    intros axfree nise tr ev.
    exact (ErasureCorrectness.transform_lbox_eta_erasure_pipeline_function (guard_impl := guard)
      Σ wf pr econf axfree nise ev).
  Qed.

  (* This version provides the evaluation proof. *)
  Lemma transform_erasure_pipeline_function'
    (wfl := default_wcbv_flags)
    (cf:=config.extraction_checker_flags) (Σ:global_env_ext_map)
    {f na A B}
    (wf : ∥ Σ ;;; [] |- f : PCUICAst.tProd na A B ∥) pr econf :
    axiom_free Σ ->
    ∥ nisErasable Σ [] f ∥ ->
    let tr := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, f) pr in
    exists v, ∥ eval (wfl := extraction_wcbv_flags) tr.1 tr.2 v ∥ /\ isFunction v = true.
  Proof.
    intros axfree nise; cbv zeta.
    suff [v [ev]] : exists v, ∥ eval (wfl := extraction_wcbv_flags)
      (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, f) pr).1
      (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, f) pr).2 v ∥.
    { exists v. split; [exact (sq ev)|].
      exact (transform_erasure_pipeline_function Σ wf pr econf axfree nise ev). }
    (* The normalization hypothesis of the λ□-eta pipeline is stated on the
       let-expanded environment, so we evaluate the let-expanded program and
       follow the evaluation through the remaining transformations. *)
    have [[wtp] _] := pr.
    match goal with |- context [transform (verified_lbox_eta_erasure_pipeline _) _ ?pr0] =>
      destruct (verified_lbox_eta_erasure_pipeline_unfold econf (Σ, f) pr0) as [a1 [a2 [a3 ->]]] end.
    have tyl : ∥ (PCUICExpandLets.expand_lets_program (Σ, f)).1 ;;; [] |-
      (PCUICExpandLets.expand_lets_program (Σ, f)).2 : PCUICExpandLets.trans (PCUICAst.tProd na A B) ∥.
    { destruct wf as [wf0]. have [wfΣ _] := wtp. cbn. sq.
      eapply PCUICExpandLetsCorrectness.pcuic_expand_lets in wf0; eauto.
      now eapply PCUICExpandLetsCorrectness.trans_wf. }
    set (pl := PCUICExpandLets.expand_lets_program (Σ, f)) in *.
    have [[wtl] N] := a1.
    have [wfl1 _] := wtl.
    eapply (PCUICExpandLetsCorrectness.trans_axiom_free Σ) in axfree.
    destruct (map_squash (ErasureCorrectness.pcuic_function_value_in (proj1 N wfl1) wfl1 axfree) tyl) as [[v ev]].
    destruct (Transform.preservation erase_transform_noeta pl v a1 (sq ev)) as [v1 [[ev1] _]].
    destruct (Transform.preservation lambdabox_eta_expand_transform _ v1 a2 (sq ev1)) as [v2 [[ev2] _]].
    destruct (Transform.preservation (verified_lambdabox_pipeline econf) _ v2 a3 (sq ev2)) as [v3 [[ev3] _]].
    exact (ex_intro _ v3 (sq ev3)).
  Qed.

  Lemma lbox_eta_tail_app econf (Σ : global_env_ext_map) t u
    (pa : pre erase_transform_noeta (Σ, tApp t u))
    (pt : pre erase_transform_noeta (Σ, t))
    (pu : pre erase_transform_noeta (Σ, u)) a2 a3 b2 b3 c2 c3 :
    ~ ∥ isErasable Σ [] (tApp t u) ∥ ->
    PCUICEtaExpand.expanded Σ [] t ->
    let trapp := transform (verified_lambdabox_pipeline econf)
      (transform lambdabox_eta_expand_transform (transform erase_transform_noeta (Σ, tApp t u) pa) a2) a3 in
    let trt := transform (verified_lambdabox_pipeline econf)
      (transform lambdabox_eta_expand_transform (transform erase_transform_noeta (Σ, t) pt) b2) b3 in
    let tru := transform (verified_lambdabox_pipeline econf)
      (transform lambdabox_eta_expand_transform (transform erase_transform_noeta (Σ, u) pu) c2) c3 in
    (EGlobalEnv.extends trt.1 trapp.1 /\ EGlobalEnv.extends tru.1 trapp.1) /\
    trapp = (trapp.1, EAst.tApp trt.2 tru.2).
  Proof.
    intros ner expt; cbv zeta.
    destruct (erase_noeta_eta_app Σ t u pa ner expt) as [pt' [pu' H]]. cbv zeta in H.
    destruct H as [etat [ext1 [ext2 eqapp]]].
    assert (pt = pt') by apply proof_irrelevance. subst pt'.
    assert (pu = pu') by apply proof_irrelevance. subst pu'.
    set (E := transform erase_transform_noeta (Σ, tApp t u) pa) in *.
    set (Et := transform erase_transform_noeta (Σ, t) pt) in *.
    set (Eu := transform erase_transform_noeta (Σ, u) pu) in *.
    clearbody E Et Eu. destruct Et as [Σt tt]. set (Et := (Σt, tt)) in *.
    set (ETA := lambdabox_eta_expand_etransform).
    have wfE : wf_glob (efl := EWellformed.all_env_flags) E.1 by have [[wfE _] _ _] := a2.
    destruct (transform_pre_rewrite lambdabox_eta_expand_transform _ _ a2 eqapp) as [a2' eqF].
    have etaEt : is_eta_fix_app_map (E.1, Et.2).
    { red. eapply (EEtaExpandedFix.isEtaExp_extends (efl := EWellformed.all_env_flags)); [exact ext1|exact wfE|exact etat]. }
    destruct (ETransform.transform_app ETA E.1 Et.2 Eu.2 a2' etaEt) as [prt [pru eqF']].
    have eqt : (transform lambdabox_eta_expand_transform Et b2).2 =
               (transform lambdabox_eta_expand_transform (E.1, Et.2) prt).2.
    { abstract (exact (ETransform.transform_ext_term ETA Et (E.1, Et.2) b2 prt ext1 eq_refl)). }
    have equ : (transform lambdabox_eta_expand_transform Eu c2).2 =
               (transform lambdabox_eta_expand_transform (E.1, Eu.2) pru).2.
    { abstract (exact (ETransform.transform_ext_term ETA Eu (E.1, Eu.2) c2 pru ext2 eq_refl)). }
    have extFt : extends_map (transform lambdabox_eta_expand_transform Et b2)
                             (transform lambdabox_eta_expand_transform E a2).
    { abstract (exact (ETransform.transform_ext ETA Et E b2 a2 ext1)). }
    have extFu : extends_map (transform lambdabox_eta_expand_transform Eu c2)
                             (transform lambdabox_eta_expand_transform E a2).
    { abstract (exact (ETransform.transform_ext ETA Eu E c2 a2 ext2)). }
    set (F := transform lambdabox_eta_expand_transform E a2) in *.
    set (Ft := transform lambdabox_eta_expand_transform (Σt, tt) b2) in *.
    set (Fu := transform lambdabox_eta_expand_transform Eu c2) in *.
    have etaFt : EEtaExpandedFix.isEtaExp Ft.1 [] Ft.2.
    { abstract (exact (ETransform.transform_etaexp ETA Σt tt b2 etat)). }
    have extFt' : EGlobalEnv.extends Ft.1 F.1 := extFt.
    have extFu' : EGlobalEnv.extends Fu.1 F.1 := extFu.
    have eqFapp : F = (F.1, EAst.tApp Ft.2 Fu.2).
    { rewrite eqt equ. rewrite {1}eqF eqF'. f_equal; try now rewrite eqF. }
    have wfF : wf_glob (efl := EWellformed.all_env_flags) F.1.
    { have [[wfF _] _] := correctness lambdabox_eta_expand_transform E a2. exact wfF. }
    clear eqF eqF' eqt equ a2' prt pru.
    destruct (transform_pre_rewrite (verified_lambdabox_pipeline econf) _ _ a3 eqFapp) as [a3' eqG].
    have etaFt' : EEtaExpandedFix.isEtaExp F.1 [] Ft.2.
    { eapply (EEtaExpandedFix.isEtaExp_extends (efl := EWellformed.all_env_flags)); [exact extFt'|exact wfF|exact etaFt]. }
    destruct (transform_lambda_box_eta_app F.1 Ft.2 Fu.2 a3' econf etaFt') as [q [q' eqG']].
    split.
    - split; eapply verified_lambdabox_pipeline_extends; tea.
    - rewrite {1}eqG eqG'. f_equal.
      + now rewrite eqG.
      + f_equal; symmetry; eapply transform_lambdabox_pres_term; split => //; first [exact extFt'|exact extFu'].
  Qed.

  Lemma erasure_pipeline_extends_app_gen (Σ : global_env_ext_map) t u pre econf :
    ~ ∥ isErasable (PCUICExpandLets.expand_lets_program (Σ, tApp t u)).1 []
        (PCUICExpandLets.trans (tApp t u)) ∥ ->
    PCUICEtaExpand.expanded Σ [] t ->
    exists pre' pre'',
    let trapp := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, PCUICAst.tApp t u) pre in
    let trt := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pre' in
    let tru := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, u) pre'' in
    (EGlobalEnv.extends trt.1 trapp.1 /\ EGlobalEnv.extends tru.1 trapp.1) /\
    trapp = (trapp.1, EAst.tApp trt.2 tru.2).
  Proof.
    intros ner expt.
    have [[wfΣ [T tyapp]]] := proj1 pre.
    eapply PCUICInversion.inversion_App in tyapp as [na [A [B [hp [hu hcum]]]]]; [|apply wfΣ].
    unshelve eexists. { split; [sq; split => //; now eexists|exact (proj2 pre)]. }
    unshelve eexists. { split; [sq; split => //; now eexists|exact (proj2 pre)]. }
    cbv zeta.
    destruct (verified_lbox_eta_erasure_pipeline_unfold econf _ pre) as [a1 [a2 [a3 ->]]].
    match goal with |- context [transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) ?pr] =>
      destruct (verified_lbox_eta_erasure_pipeline_unfold econf (Σ, t) pr) as [b1 [b2 [b3 ->]]] end.
    match goal with |- context [transform (verified_lbox_eta_erasure_pipeline econf) (Σ, u) ?pr] =>
      destruct (verified_lbox_eta_erasure_pipeline_unfold econf (Σ, u) pr) as [c1 [c2 [c3 ->]]] end.
    unshelve eapply (lbox_eta_tail_app econf (PCUICExpandLets.expand_lets_program (Σ, t)).1
      (PCUICExpandLets.trans t) (PCUICExpandLets.trans u) a1 b1 c1 a2 a3 b2 b3 c2 c3).
    - exact ner.
    - eapply PCUICExpandLetsCorrectness.expanded_expand_lets; first [exact expt|apply wfΣ].
  Qed.

  (** The application lemma of the untyped route. The function part must be
      PCUIC-eta-expanded: otherwise the λ□ eta-expansion of [tApp t u] is not the
      application of the eta-expansions of [t] and [u]. Unlike the expandedness
      hypotheses of the Template-eta route, this one concerns only [t], and it is
      not about the global environment. *)
  Lemma erasure_pipeline_extends_app (Σ : global_env_ext_map) t u pre econf :
    ∥ nisErasable Σ [] (tApp t u) ∥ ->
    PCUICEtaExpand.expanded Σ [] t ->
    exists pre' pre'',
    let trapp := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, PCUICAst.tApp t u) pre in
    let trt := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pre' in
    let tru := transform (verified_lbox_eta_erasure_pipeline econf) (Σ, u) pre'' in
    (EGlobalEnv.extends trt.1 trapp.1 /\ EGlobalEnv.extends tru.1 trapp.1) /\
    trapp = (trapp.1, EAst.tApp trt.2 tru.2).
  Proof.
    intros [ner] expt.
    apply erasure_pipeline_extends_app_gen; [|exact expt].
    have [[wfΣ _]] := proj1 pre.
    destruct (verified_lbox_eta_erasure_pipeline_unfold econf _ pre) as [a1 _].
    have [[wtp _]] := proj1 a1.
    eapply (nisErasable_lets (Σ, tApp t u)) in ner; [|exact wfΣ].
    eapply nisErasable_spec in ner => //; apply wtp.
  Qed.

Transparent erase_transform.

End PCUICErase.

End GenericPCUICErase.

Arguments PCUICFirstorder.firstorder_ind _ _ : clear implicits.

Section GenericFirstorderPipeline.
  Context {guard : abstract_guard_impl}.

Lemma transform_lambda_box_firstorder (Σer : EEnvMap.GlobalContextMap.t)
  econf p pre :
  firstorder_evalue Σer p ->
  EFirstorder.firstorder_ind_value Σer
    (EConstructorsAsBlocks.compile_evalue_box
      (ERemoveParams.strip Σer p) []) ->
  (transform (verified_lambdabox_pipeline econf) (Σer, p) pre).2 =
  EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip Σer p) [].
Proof.
  intros fo foi. unfold verified_lambdabox_pipeline.
  cbn [transform compose]. unfold run, time.
  set (E := verified_lambdabox_etransform econf).
  match goal with
  | |- (transform (ETransform.tr E) ?q ?hq).2 = _ =>
    set (Q := q) in *; set (HQ := hq) in *
  end.
  have foq : fo_evalue Q by exact (fo_evalue_strip Σer p fo foi).
  pose proof HQ as [[wfs _] _].
  apply (ETransform.readback_inj E _ _ (ERemoveParams.strip Σer p)).
  - rewrite (ETransform.transform_fo E _ HQ foq).
    exact (ETransform.readback_fo E Q HQ foq).
  - rewrite lambdabox_readback.
    apply (blocks_readback_compile
      (efl := ERemoveParams.switch_no_params all_env_flags)
      (EEnvMap.GlobalContextMap.make (ERemoveParams.strip_env Σer)
        (wf_glob_fresh _ wfs))) => //.
    exact (proj1 foq).
Qed.

Lemma transform_lambda_box_firstorder_block
  (p : program EEnvMap.GlobalContextMap.t EAst.term) econf pre :
  firstorder_evalue p.1 p.2 ->
  EFirstorder.firstorder_ind_value p.1
    (EConstructorsAsBlocks.compile_evalue_box
      (ERemoveParams.strip p.1 p.2) []) ->
  let tr := transform (verified_lambdabox_pipeline econf) p pre in
  firstorder_evalue_block tr.1 tr.2.
Proof.
  destruct p as [Σer p]. cbn [fst snd].
  intros fo foi.
  unfold verified_lambdabox_pipeline.
  cbn [transform compose]. unfold run, time.
  set (E := verified_lambdabox_etransform econf).
  match goal with
  | |- firstorder_evalue_block (transform (ETransform.tr E) ?q ?hq).1 _ =>
    set (Q := q) in *; set (HQ := hq) in *
  end.
  have foq : fo_evalue Q by exact (fo_evalue_strip Σer p fo foi).
  rewrite (ETransform.transform_fo E _ HQ foq).
  exact (proj1 (ETransform.preserves_fo E Q HQ foq)).
Qed.

Lemma obseq_lambdabox_firstorder (Σt Σ'v : EProgram.eprogram_env) econf
  pr pr' p' v' :
  EGlobalEnv.extends Σ'v.1 Σt.1 ->
  obseq (verified_lambdabox_pipeline econf) Σt pr p' Σ'v.2 v' ->
  firstorder_evalue Σ'v.1 Σ'v.2 ->
  EFirstorder.firstorder_ind_value Σ'v.1
    (EConstructorsAsBlocks.compile_evalue_box
      (ERemoveParams.strip Σ'v.1 Σ'v.2) []) ->
  EFirstorder.firstorder_ind_value Σt.1
    (EConstructorsAsBlocks.compile_evalue_box
      (ERemoveParams.strip Σ'v.1 Σ'v.2) []) ->
  (transform (verified_lambdabox_pipeline econf) Σ'v pr').2 = v'.
Proof.
  intros ext obs fo foi foit.
  destruct Σt as [Σ t], Σ'v as [Σ' v]. cbn [fst snd] in *.
  rewrite transform_lambda_box_firstorder //.
  pose proof pr as [[wfΣ _] _]. pose proof pr' as [[wfΣ' wfv] _].
  have es : ERemoveParams.strip Σ' v = ERemoveParams.strip Σ v.
  { exact (ERemoveParams.strip_extends (efl := all_env_flags) eq_refl ext
      wfΣ 0 v wfv). }
  have [wfs _] := ERemoveParams.strip_program_wf (efl := all_env_flags)
    eq_refl eq_refl (Σ', v) (conj wfΣ' wfv).
  move: obs. unfold verified_lambdabox_pipeline.
  cbn [obseq compose guarded_to_unguarded_fix remove_params_optimization].
  intros [v2 [[v1 [-> ->]] obs]].
  set (E := verified_lambdabox_etransform econf) in *.
  have foq :
    fo_evalue (ERemoveParams.strip_env Σ, ERemoveParams.strip Σ v).
  { split. apply strip_firstorder. now eapply firstorder_evalue_extends.
    cbn [fst snd]. rewrite -es.
    eapply firstorder_ind_value_is_coind; [|exact (sq foit)].
    intros kn. apply ERemoveParams.is_coind_strip. }
  symmetry.
  apply (ETransform.readback_inj E _ _ (ERemoveParams.strip Σ v)).
  - unfold run, time in obs.
    cbn [transform compose guarded_to_unguarded_fix
      remove_params_optimization] in obs.
    unfold run, time in obs. cbn [fst] in obs.
    exact (ETransform.readback_obseq E (ERemoveParams.strip_program (Σ, t))
      _ p' (ERemoveParams.strip Σ v) v' foq obs).
  - rewrite lambdabox_readback -es.
    apply (blocks_readback_compile
      (efl := ERemoveParams.switch_no_params all_env_flags)
      (EEnvMap.GlobalContextMap.make (ERemoveParams.strip_env Σ')
        (wf_glob_fresh _ wfs))) => //.
    now apply strip_firstorder.
Qed.

Lemma verified_lambdabox_pipeline_env_irrel econf p p' pr pr' :
  p.1 = p'.1 ->
  (transform (verified_lambdabox_pipeline econf) p pr).1 =
  (transform (verified_lambdabox_pipeline econf) p' pr').1.
Proof.
  intros e. unfold verified_lambdabox_pipeline.
  cbn [transform compose]. unfold run, time.
  apply (ETransform.transform_env_irrel (verified_lambdabox_etransform econf)).
  cbn [transform compose]. unfold run, time.
  cbn [transform GuardedToUnguardedFix.guarded_to_unguarded_fix
    RemoveParams.remove_params_optimization ERemoveParams.strip_program fst snd].
  destruct p as [Σ t], p' as [Σ' t']. cbn in e |- *. subst Σ'.
  f_equal. all: try apply EEnvMap.GlobalContextMap.make_irrel.
Qed.

Lemma transform_lambda_box_fo_evalue_block
  (p : Transform.program EEnvMap.GlobalContextMap.t EAst.term) econf pre :
  firstorder_evalue p.1 p.2 ->
  EFirstorder.firstorder_ind_value p.1
    (EConstructorsAsBlocks.compile_evalue_box
      (ERemoveParams.strip p.1 p.2) []) ->
  let tr := transform (verified_lambdabox_pipeline econf) p pre in
  firstorder_evalue_block tr.1 tr.2 /\ ∥ EFirstorder.firstorder_ind_value tr.1 tr.2 ∥.
Proof.
  destruct p as [Σer p]. cbn [fst snd].
  intros fo foi.
  unfold verified_lambdabox_pipeline.
  cbn [transform compose]. unfold run, time.
  set (E := verified_lambdabox_etransform econf).
  match goal with
  | |- context [transform (ETransform.tr E) ?q ?hq] =>
    set (Q := q) in *; set (HQ := hq) in *
  end.
  have foq : fo_evalue Q by exact (fo_evalue_strip Σer p fo foi).
  rewrite (ETransform.transform_fo E _ HQ foq).
  exact (ETransform.preserves_fo E Q HQ foq).
Qed.

Section pipeline_cond.

  Variable Σ : global_env_ext_map.
  Variable t : PCUICAst.term.
  Variable T : PCUICAst.term.

  Variable HΣ : PCUICTyping.wf_ext Σ.

  Variable typing : ∥PCUICTyping.typing Σ [] t T∥.

  Variable Normalisation : (forall Σ, wf_ext Σ -> PCUICSN.NormalizationIn Σ).
  Variable econf : erasure_configuration.

  (** The precondition of the untyped pipeline: no expandedness of [Σ] or [t]. *)
  Lemma precond : pre (verified_lbox_eta_erasure_pipeline econf) (Σ, t).
  Proof.
    hnf. destruct typing. repeat eapply conj; sq; cbn; eauto.
    - red. cbn. eauto.
    - intros. red. intros. now eapply Normalisation.
  Qed.

  Variable v : PCUICAst.term.

  Variable Heval : ∥PCUICWcbvEval.eval Σ t v∥.

  Lemma precond2 : pre (verified_lbox_eta_erasure_pipeline econf) (Σ, v).
  Proof.
    hnf. destruct typing, Heval. repeat eapply conj; sq; cbn; eauto.
    - red. cbn. split; eauto.
      eexists.
      eapply PCUICClassification.subject_reduction_eval; eauto.
    - intros. red. intros. now eapply Normalisation.
  Qed.

  Lemma lookup_inline
    (efl := EConstructorsAsBlocks.switch_cstr_as_blocks
      (EInlineProjections.disable_projections_env_flag
        (ERemoveParams.switch_no_params all_env_flags))) p pr kn :
    EGlobalEnv.lookup_env
      (transform (ETransform.tr (optional_etransform (Erasure.inlining econf)
        (inlining_etransform (efl := efl) eq_refl econf))) p pr).1 kn =
    option_map (if econf.(Erasure.inlining)
      then inline_global_decl (inline_env econf.(inlined_constants) p.1).2
      else fun x => x) (EGlobalEnv.lookup_env p.1 kn).
  Proof.
    clear -efl.
    destruct econf as [? ? ? []]; cbn.
    - unfold inline_program; destruct_inline_env; cbn.
      eapply EInlining.lookup_env_inline. apply pr.
    - now rewrite option_map_id.
  Qed.


  Opaque compose.
  Lemma verified_erasure_pipeline_lookup_env_in_gen pr kn decl
    (efl := ERemoveParams.switch_no_params all_env_flags)
    {has_rel : has_tRel} {has_box : has_tBox} :
    EGlobalEnv.lookup_env (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr).1 kn = Some decl ->
   exists decl',
    PCUICAst.PCUICEnvironment.lookup_global
      (PCUICExpandLets.trans_global_decls
        (PCUICAst.PCUICEnvironment.declarations Σ.1)) kn = Some decl'
    /\  erase_decl_equal (fun decl =>
           ECoInductiveToInductive.trans_inductive_decl
             (ERemoveParams.strip_inductive_decl
               (erase_mutual_inductive_body decl)))
           decl decl'.
  Proof.
  destruct (verified_lbox_eta_erasure_pipeline_unfold econf _ pr) as [pr1 [pr2 [pr3 ->]]].
  set (transform erase_transform_noeta _ _).
  set (transform lambdabox_eta_expand_transform _ _).
  unfold verified_lambdabox_pipeline.
  repeat rewrite -transform_compose_assoc.
  repeat (destruct_compose; intro).
  set (transform (guarded_to_unguarded_fix _) _ _) as t1.
  set (transform (remove_params_optimization _ _ _) _ _) as t2.
  (* Split the λ□ [ETransform] into its passes *)
  unfold verified_lambdabox_etransform, verified_lambdabox_etransform_tail.
  cbn [ETransform.tr ETransform.compose].
  repeat rewrite -transform_compose_assoc.
  repeat (destruct_compose; intro).
  match goal with H : pre (ETransform.tr (push_force_etransform _ _)) _ |- _ =>
    revert H end.
  repeat (rewrite -transform_compose_assoc || destruct_compose).
  intros.
  match goal with H : pre (ETransform.tr (push_force_etransform _ _)) _ |- _ =>
    generalize dependent H end.
  repeat (destruct_compose; intro).
  match goal with |- context [transform ?x t2 ?h] =>
    set (p3 := transform x t2 h) in * end.
  match goal with |- context [transform ?x p3 ?h] =>
    set (p4 := transform x p3 h) in * end.
  match goal with |- context [transform ?x p4 ?h] =>
    set (p5 := transform x p4 h) in * end.
  match goal with |- context [transform ?x p5 ?h] =>
    set (p6 := transform x p5 h) in * end.
  match goal with |- context [transform ?x p6 ?h] =>
    set (p7 := transform x p6 h) in * end.
  match goal with |- context [transform ?x p7 ?h] =>
    set (p8 := transform x p7 h) in * end.
  match goal with |- context [transform ?x p8 ?h] =>
    set (p9 := transform x p8 h) in * end.
  match goal with |- context [transform ?x p9 ?h] =>
    set (p10 := transform x p9 h) in * end.
  intros Hpf hl. revert hl.
  (* Push forces *)
  unfold transform at 1. cbn -[transform].
  rewrite EPushForce.lookup_env_force_opt.
  (* Coinductives to inductives *)
  unfold transform at 1. cbn -[transform].
  rewrite (ECoInductiveToInductive.lookup_env_trans
    (efl := EConstructorsAsBlocks.switch_cstr_as_blocks
      (EInlineProjections.disable_projections_env_flag efl))).
  { match goal with
    | H : pre (ETransform.tr (coinductive_to_inductive_etransform _)) _ |- _ =>
      apply H end. }
  set (trd := ECoInductiveToInductive.trans_decl _).
  subst p10. unfold transform at 1. cbn -[transform].
  (* Inlining *)
  subst p9. rewrite lookup_inline.
  set (eenv := inline_env _ _). clearbody eenv.
  (* Constructors as blocks *)
  subst p8. unfold transform at 1. cbn -[transform].
  rewrite EConstructorsAsBlocks.lookup_env_transform_blocks.
  set (EConstructorsAsBlocks.transform_blocks_decl _).
  subst p7. unfold transform at 1. cbn -[transform].
  (* Inline projections *)
  subst p6. unfold transform at 1. cbn -[transform].
  erewrite EInlineProjections.lookup_env_optimize.
  2: { match goal with
       | H : pre (ETransform.tr (inline_projections_etransform _ _) ▷ _) _
         |- _ => apply H end. }
  set (EInlineProjections.optimize_decl _).
  subst p5. unfold transform at 1. cbn -[transform].
  (* Remove match on box *)
  subst p4. unfold transform at 1. cbn -[transform].
  erewrite EOptimizePropDiscr.lookup_env_remove_match_on_box.
  2: { match goal with
       | H : pre (ETransform.tr (remove_match_on_box_etransform _) ▷ _) _
         |- _ => apply H end. }
  set (EOptimizePropDiscr.remove_match_on_box_decl _).
  subst p3. unfold transform at 1. cbn -[transform].
  (* Remove parameters, guarded to unguarded fixpoints *)
  subst t2. unfold transform at 1. cbn -[transform].
  subst t1. unfold transform at 1. cbn -[transform].
  rewrite EUnboxing.lookup_env_map_snd.
  set (ERemoveParams.strip_decl _).
  (* Erasure *)
  (* λ□ eta-expansion *)
  cbn [transform lambdabox_eta_expand_transform lambdabox_eta_expand_program fst
    EEnvMap.GlobalContextMap.global_decls EEnvMap.GlobalContextMap.make].
  change (EEtaExpand.eta_expand_env ?Σ0) with (EEtaExpand.eta_env_gen Σ0 Σ0).
  rewrite EEtaExpand.lookup_env_eta_env_gen.
  (* Erasure *)
  set (EEtaExpand.eta_decl _).
  subst p. cbn [transform erase_transform_noeta].
  unfold erase_program, erase_pcuic_program.
  cbn [fst snd EEnvMap.GlobalContextMap.global_decls EEnvMap.GlobalContextMap.make].
  rewrite /erase_global_fast.
  rewrite erase_global_deps_fast_spec.
  2: { cbn. intros ? He. rewrite He. eauto. }
  intro hdecl.
  set (EAstUtils.term_global_deps _).
  set (build_wf_env_from_env _ _).
  set (o := EGlobalEnv.lookup_env _ _).
  case_eq o. 2: { intros ?. inversion 1. }
  intros decl' Heq hd.
  unshelve epose proof
    (Hlookup := lookup_env_in_erase_global_deps optimized_abstract_env_impl w
      t0 _ kn _ hdecl decl' _ Heq).
  { epose proof (hfr := wf_fresh_globals _ HΣ). clear - hfr.
    revert hfr. cbn. set (Σ.1). induction 1; econstructor; eauto.
    cbn. clear -H. induction H; econstructor; eauto. }
  destruct Hlookup as [decl'' [? hdecl']]. exists decl''; split ; eauto.
  cbn in hd. injection hd as hd'. subst decl.
  set (b := Erasure.inlining econf). clearbody b.
  clear -hdecl'.
  now destruct b, decl' , decl''; cbn in *.
  Qed.

  Lemma verified_erasure_pipeline_lookup_env_in kn decl
    (efl := ERemoveParams.switch_no_params all_env_flags)
    {has_rel : has_tRel} {has_box : has_tBox} :
    EGlobalEnv.lookup_env (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) precond).1 kn = Some decl ->
   exists decl',
    PCUICAst.PCUICEnvironment.lookup_global
      (PCUICExpandLets.trans_global_decls
        (PCUICAst.PCUICEnvironment.declarations Σ.1)) kn = Some decl'
    /\  erase_decl_equal (fun decl =>
           ECoInductiveToInductive.trans_inductive_decl
             (ERemoveParams.strip_inductive_decl
               (erase_mutual_inductive_body decl)))
           decl decl'.
  Proof. exact (verified_erasure_pipeline_lookup_env_in_gen precond kn decl (has_rel := has_rel) (has_box := has_box)). Qed.

End pipeline_cond.

Section pipeline_theorem.

  Variable Σ : global_env_ext_map.
  Variable HΣ : PCUICTyping.wf_ext Σ.

  Variable t : PCUICAst.term.
  Variable axfree : axiom_free Σ.
  Variable v : PCUICAst.term.

  Variable i : Kernames.inductive.
  Variable u : Universes.Instance.t.
  Variable args : list PCUICAst.term.

  Variable Normalisation :  (forall Σ, wf_ext Σ -> PCUICSN.NormalizationIn Σ).

  Variable typing : ∥PCUICTyping.typing Σ [] t (PCUICAst.mkApps (PCUICAst.tInd i u) args)∥.

  Variable fo : @PCUICFirstorder.firstorder_ind Σ (PCUICFirstorder.firstorder_env Σ) i.

  Variable Heval : ∥PCUICWcbvEval.eval Σ t v∥.

  Lemma fo_v : PCUICFirstorder.firstorder_value Σ [] v.
  Proof.
    destruct typing, Heval. sq.
    eapply PCUICFirstorder.firstorder_value_spec; eauto.
    - eapply PCUICClassification.subject_reduction_eval; eauto.
    - eapply PCUICWcbvEval.eval_to_value; eauto.
  Qed.

  Variable econf : erasure_configuration.

  Let Σ_t := (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) (precond _ _ _ _ typing _ econf)).1.
  Let t_t := (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) (precond _ _ _ _ typing _ econf)).2.
  Let Σ_v := (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, v) (precond2 _ _ _ _ typing _ econf _ Heval)).1.
  Let v_t := compile_value_box (PCUICExpandLets.trans_global_env Σ) v [].

  Import PCUICWfEnv.

  Lemma v_t_firstorder_ind Σ' :
    erase_preserves_inductives (PCUICExpandLets.trans_global_env Σ.1) Σ' ->
    ∥ EFirstorder.firstorder_ind_value Σ'
        (compile_value_box (PCUICExpandLets.trans_global_env Σ) v []) ∥.
  Proof.
    intros hpres. generalize fo_v. intros hv.
    pose proof typing as [typing']. pose proof Heval as [Heval'].
    assert (eqtr : PCUICExpandLets.trans v = v).
    { clear -hv.
      move: v hv.
      eapply PCUICFirstorder.firstorder_value_inds.
      intros.
      rewrite PCUICExpandLetsCorrectness.trans_mkApps /=.
      f_equal. ELiftSubst.solve_all. }
    assert (PCUICFirstorder.firstorder_value (PCUICExpandLets.trans_global_env Σ.1, Σ.2) [] v).
    { eapply PCUICExpandLetsCorrectness.expand_lets_preserves_fo in hv; eauto. now rewrite eqtr in hv. }
    assert (hty : PCUICTyping.typing (PCUICExpandLets.trans_global Σ) [] v
      (PCUICAst.mkApps (PCUICAst.tInd i u)
        (List.map PCUICExpandLets.trans args))).
    { rewrite -eqtr.
      eapply (PCUICClassification.subject_reduction_eval (Σ := Σ)) in Heval';
        tea.
      eapply PCUICExpandLetsCorrectness.expand_lets_sound in Heval'.
      now rewrite PCUICExpandLetsCorrectness.trans_mkApps /= in Heval'. }
    unshelve eapply (compile_value_box_firstorder_ind
      (Σ := PCUICExpandLets.trans_global Σ) Σ' v _ H _ _ _ hty _).
    { cbn. now eapply (@PCUICExpandLetsCorrectness.trans_wf
        extraction_checker_flags Σ). }
    { intros i0 hfo.
      eapply (erase_preserves_inductives_is_coind
        (PCUICExpandLets.trans_global Σ)); [exact hpres|exact hfo]. }
    { now eapply PCUICExpandLetsCorrectness.trans_firstorder_ind. }
  Qed.

  (** The erasure of the first-order value [v] *)

  (** The erasure (without eta) of the first-order value [v]. *)
  Lemma erase_v_firstorder
    (pre1 : pre erase_transform_noeta (PCUICExpandLets.expand_lets_program (Σ, v))) :
    let ep := transform erase_transform_noeta
      (PCUICExpandLets.expand_lets_program (Σ, v)) pre1 in
    [/\ ep.2 = compile_value_erase v [], firstorder_evalue ep.1 ep.2,
      EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip ep.1 ep.2) [] =
      compile_value_box (PCUICExpandLets.trans_global_env Σ) v [] &
      erase_preserves_inductives (PCUICExpandLets.trans_global_env Σ.1) ep.1].
  Proof.
    generalize fo_v. intros hv.
    destruct typing as [typing']. pose proof (Heval' := Heval). sq.
    assert (eqtr : PCUICExpandLets.trans v = v).
    { clear -hv.
      move: v hv.
      eapply PCUICFirstorder.firstorder_value_inds.
      intros.
      rewrite PCUICExpandLetsCorrectness.trans_mkApps /=.
      f_equal. ELiftSubst.solve_all. }
    assert (PCUICFirstorder.firstorder_value (PCUICExpandLets.trans_global_env Σ.1, Σ.2) [] v).
    { eapply PCUICExpandLetsCorrectness.expand_lets_preserves_fo in hv; eauto. now rewrite eqtr in hv. }
    assert (Normalisation': PCUICSN.NormalizationIn (PCUICExpandLets.trans_global Σ)).
    { apply Normalisation. exact (@PCUICExpandLetsCorrectness.trans_wf_ext extraction_checker_flags Σ HΣ). }
    set (p := transform erase_transform_noeta _ _).
    pose proof (@erase_tranform_noeta_firstorder guard _ pre1 v i u (List.map PCUICExpandLets.trans args) Normalisation').
    forward H0.
    { cbn.
      eapply (PCUICClassification.subject_reduction_eval (Σ := Σ)) in Heval'; tea.
      eapply PCUICExpandLetsCorrectness.expand_lets_sound in Heval'.
      now rewrite PCUICExpandLetsCorrectness.trans_mkApps /= in Heval'. }
    forward H0. { now eapply PCUICExpandLetsCorrectness.trans_axiom_free. }
    forward H0.
    { cbn. clear -HΣ fo.
      move: fo.
      rewrite /PCUICFirstorder.firstorder_ind /= PCUICExpandLetsCorrectness.trans_lookup /=.
      destruct PCUICAst.PCUICEnvironment.lookup_env => //. destruct g => //=.
      eapply PCUICExpandLetsCorrectness.trans_firstorder_mutind. eapply PCUICExpandLetsCorrectness.trans_firstorder_env. }
    forward H0. { cbn. rewrite -eqtr.
      unshelve eapply (PCUICExpandLetsCorrectness.trans_wcbveval (Σ := Σ)); tea. exact extraction_checker_flags.
      apply HΣ. apply PCUICExpandLetsCorrectness.trans_wf, HΣ.
      2:{ rewrite eqtr. eapply PCUICWcbvEval.value_final. now eapply PCUICWcbvEval.eval_to_value in Heval'. }
      eapply PCUICWcbvEval.eval_closed; tea. apply HΣ.
      unshelve apply (PCUICClosedTyp.subject_closed typing'). now rewrite eqtr. }
    specialize (H0 _ eq_refl).
    assert (eqp : p.2 = compile_value_erase v []).
    { rewrite /p.
      rewrite (erase_transform_noeta_fo_gen _ pre1
        ltac:(cbn; rewrite eqtr; exact H) _ eq_refl).
      cbn. now rewrite eqtr. }
    cbn zeta. rewrite eqp.
    set (Σer := (transform erase_transform_noeta _ _).1) in *.
    assert (firstorder_evalue Σer (compile_value_erase v [])).
    { apply H0. }
    split => //.
    - rewrite compile_evalue_strip //.
      apply (compile_evalue_erase (PCUICExpandLets.trans_global Σ) Σer) => //.
      { cbn. now eapply (@PCUICExpandLetsCorrectness.trans_wf
          extraction_checker_flags Σ). }
      apply H0.
    - apply H0.
  Qed.

  (** The eta-expansion of λ□ leaves the erased first-order value unchanged. *)
  Lemma eta_v_firstorder
    (pre1 : pre erase_transform_noeta (PCUICExpandLets.expand_lets_program (Σ, v))) pre2 :
    let ep := transform lambdabox_eta_expand_transform
      (transform erase_transform_noeta (PCUICExpandLets.expand_lets_program (Σ, v)) pre1) pre2 in
    [/\ ep.2 = compile_value_erase v [], firstorder_evalue ep.1 ep.2,
      EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip ep.1 ep.2) [] =
      compile_value_box (PCUICExpandLets.trans_global_env Σ) v [] &
      erase_preserves_inductives (PCUICExpandLets.trans_global_env Σ.1) ep.1].
  Proof.
    destruct (erase_v_firstorder pre1) as [eq2 fo2 _ hpres].
    set (P2 := transform erase_transform_noeta _ pre1) in *.
    have hv := fo_v.
    have wft : PCUICTyping.wf_ext (PCUICExpandLets.trans_global Σ).
    { exact (@PCUICExpandLetsCorrectness.trans_wf_ext extraction_checker_flags Σ HΣ). }
    have eqtr : PCUICExpandLets.trans v = v.
    { clear -hv. move: v hv. eapply PCUICFirstorder.firstorder_value_inds.
      intros. rewrite PCUICExpandLetsCorrectness.trans_mkApps /=.
      f_equal. ELiftSubst.solve_all. }
    have hvt : PCUICFirstorder.firstorder_value (PCUICExpandLets.trans_global_env Σ.1, Σ.2) [] v.
    { eapply PCUICExpandLetsCorrectness.expand_lets_preserves_fo in hv; eauto. now rewrite eqtr in hv. }
    have ctor2 : EEtaExpandSim.ctor_tree P2.1 (compile_value_erase v []).
    { exact (erase_ctor_tree (PCUICExpandLets.trans_global Σ) P2.1 v (fst wft) hvt hpres). }
    have [[wfg2 wft2] _ _] := pre2.
    rewrite eq2 in wft2.
    have eta2 : EEtaExpand.eta P2.1 [] 0 (compile_value_erase v []) = compile_value_erase v [].
    { exact (@EEtaExpandSim.ctor_tree_eta_id EWellformed.all_env_flags P2.1 _ eq_refl eq_refl wft2 ctor2). }
    cbn zeta. cbn [transform lambdabox_eta_expand_transform lambdabox_eta_expand_program fst snd].
    rewrite eq2 eta2.
    set (w := compile_value_erase v []) in *.
    have fo3 : firstorder_evalue (EEtaExpand.eta_expand_env P2.1) w.
    { rewrite -eq2. exact (firstorder_evalue_eta_env_gen _ _ _ fo2). }
    have hpres3 : erase_preserves_inductives (PCUICExpandLets.trans_global_env Σ.1) (EEtaExpand.eta_expand_env P2.1)
      := ErasureFirstorder.erase_preserves_inductives_eta_env_gen _ _ _ hpres.
    split => //.
    rewrite compile_evalue_strip //. subst w.
    apply (compile_evalue_erase (PCUICExpandLets.trans_global Σ) _) => //. apply wft.
  Qed.

  Lemma lbox_v_firstorder pr :
    exists (Σer : EEnvMap.GlobalContextMap.t) pr',
      transform (verified_lbox_eta_erasure_pipeline econf) (Σ, v) pr =
      transform (verified_lambdabox_pipeline econf) (Σer, compile_value_erase v []) pr' /\
      [/\ firstorder_evalue Σer (compile_value_erase v []),
        EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip Σer (compile_value_erase v [])) [] = v_t &
        erase_preserves_inductives (PCUICExpandLets.trans_global_env Σ.1) Σer].
  Proof.
    destruct (verified_lbox_eta_erasure_pipeline_unfold econf _ pr) as [pr1 [pr2 [pr3 ->]]].
    destruct (eta_v_firstorder pr1 pr2) as [eq3 fo3 E hpres].
    set (P3 := transform lambdabox_eta_expand_transform _ _) in *.
    destruct (transform_pre_rewrite (verified_lambdabox_pipeline econf) P3 (P3.1, P3.2) pr3
      (surjective_pairing _)) as [pr3' ->].
    clearbody P3. destruct P3 as [Σer w]. cbn [fst snd] in *. subst w.
    now exists Σer, pr3'.
  Qed.

  Lemma v_t_spec_gen pr : v_t = (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, v) pr).2.
  Proof.
    destruct (lbox_v_firstorder pr) as [Σer [pr' [-> [fov E hpres]]]].
    destruct (v_t_firstorder_ind _ hpres) as [foi].
    cbn [snd].
    rewrite transform_lambda_box_firstorder.
    all: first [ exact fov | (rewrite E; exact foi) | now symmetry ].
  Qed.

  Lemma v_t_spec : v_t = (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, v) (precond2 _ _ _ _ typing _ econf _ Heval)).2.
  Proof. apply v_t_spec_gen. Qed.

  Lemma verified_erasure_pipeline_firstorder_evalue_block_gen pr :
    firstorder_evalue_block (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, v) pr).1 v_t.
  Proof.
    rewrite (v_t_spec_gen pr).
    destruct (lbox_v_firstorder pr) as [Σer [pr' [-> [fov E hpres]]]].
    destruct (v_t_firstorder_ind _ hpres) as [foi].
    change (EFirstorder.firstorder_ind_value Σer v_t) in foi.
    rewrite -E in foi.
    apply transform_lambda_box_firstorder_block => //.
  Qed.

  Lemma verified_erasure_pipeline_firstorder_evalue_block :
    firstorder_evalue_block Σ_v v_t.
  Proof. apply verified_erasure_pipeline_firstorder_evalue_block_gen. Qed.

  Lemma verified_erasure_pipeline_extends (efl := ERemoveParams.switch_no_params all_env_flags)
   {has_rel : has_tRel} {has_box : has_tBox} :
   EGlobalEnv.extends Σ_v Σ_t.
  Proof.
    unfold Σ_v, Σ_t.
    destruct (verified_lbox_eta_erasure_pipeline_unfold econf _ (precond2 _ _ _ _ typing _ econf _ Heval)) as [a1 [a2 [a3 ->]]].
    destruct (verified_lbox_eta_erasure_pipeline_unfold econf _ (precond _ _ _ _ typing _ econf)) as [b1 [b2 [b3 ->]]].
    have [[wfa _] _ _] := correctness erase_transform_noeta _ a1.
    have [[wfb _] _ _] := correctness erase_transform_noeta _ b1.
    destruct typing as [typing'], Heval.
    eapply verified_lambdabox_pipeline_extends.
    cbn [transform lambdabox_eta_expand_transform lambdabox_eta_expand_program fst].
    cbn [EEnvMap.GlobalContextMap.global_decls EEnvMap.GlobalContextMap.make].
    eapply (EEtaExpand.eta_expand_env_extends (efl := all_env_flags)); [exact wfa|exact wfb|].
    cbn [transform erase_transform_noeta].
    eapply extends_erase_pcuic_program; eauto.
    unshelve eapply (PCUICExpandLetsCorrectness.trans_wcbveval (cf := extraction_checker_flags) (Σ := (Σ.1, Σ.2))).
    { now eapply PCUICExpandLetsCorrectness.trans_wf. }
    { clear -HΣ typing'. now eapply PCUICClosedTyp.subject_closed in typing'. }
    assumption.
    now eapply PCUICExpandLetsCorrectness.trans_axiom_free.
    pose proof (PCUICExpandLetsCorrectness.expand_lets_sound typing').
    rewrite PCUICExpandLetsCorrectness.trans_mkApps in X. eapply X.
    move: fo. clear.
    { rewrite /PCUICFirstorder.firstorder_ind /=.
      rewrite PCUICExpandLetsCorrectness.trans_lookup.
      destruct PCUICAst.PCUICEnvironment.lookup_env => //.
      destruct g => //=.
      eapply PCUICExpandLetsCorrectness.trans_firstorder_mutind.
      eapply PCUICExpandLetsCorrectness.trans_firstorder_env. }
  Qed.

  Lemma lbox_eta_erasure_pipeline_firstorder pr v' :
    obseq (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr
      (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr) v v' ->
    let Σ' := (transform (verified_lbox_eta_erasure_pipeline econf) (Σ, t) pr).1 in
    v' = v_t /\ firstorder_evalue_block Σ' v' /\ ∥ EFirstorder.firstorder_ind_value Σ' v' ∥.
  Proof.
    intros obs Σ'. subst Σ'.
    unfold verified_lbox_eta_erasure_pipeline in *.
    apply ErasureFirstorder.obseq_compose_inv in obs as (v3 & obs3 & obsL).
    apply ErasureFirstorder.obseq_compose_inv in obs3 as (v2 & obs2 & obsE).
    apply ErasureFirstorder.obseq_compose_inv in obs2 as (v1 & obs1 & obsR).
    cbn [obseq pcuic_expand_lets_transform_noeta erase_transform_noeta lambdabox_eta_expand_transform] in obs1, obsR, obsE.
    cbn [transform compose].
    set (P1 := run (pcuic_expand_lets_transform_noeta _) (Σ, t) pr) in *.
    set (P2 := run (Transform.compose _ erase_transform_noeta _) (Σ, t) pr) in *.
    match type of obsL with obseq _ ?P _ _ _ _ => set (P3 := P) in * end.
    have hpost2 : post erase_transform_noeta P2
      by match goal with [ P2 := run ?o ?p ?h |- _ ] => exact (correctness o p h) end.
    have hpost3 : post lambdabox_eta_expand_transform P3
      by match goal with [ P3 := run ?o ?p ?h |- _ ] => exact (correctness o p h) end.
    have [prE eP2] : exists prE, P2 = transform erase_transform_noeta P1 prE := ex_intro _ _ eq_refl.
    have eP3 : P3 = lambdabox_eta_expand_program P2 := eq_refl.
    have eP1 : P1 = PCUICExpandLets.expand_lets_program (Σ, t) := eq_refl.
    subst v1.
    (* The value is first-order, and unchanged by the expansion of lets *)
    have hv := fo_v.
    have eqtr : PCUICExpandLets.trans v = v.
    { clear -hv. move: v hv. eapply PCUICFirstorder.firstorder_value_inds.
      intros. rewrite PCUICExpandLetsCorrectness.trans_mkApps /=.
      f_equal. ELiftSubst.solve_all. }
    have hvt : PCUICFirstorder.firstorder_value (PCUICExpandLets.trans_global_env Σ.1, Σ.2) [] v.
    { eapply PCUICExpandLetsCorrectness.expand_lets_preserves_fo in hv; eauto. now rewrite eqtr in hv. }
    have wft : PCUICTyping.wf_ext (PCUICExpandLets.trans_global Σ).
    { exact (@PCUICExpandLetsCorrectness.trans_wf_ext extraction_checker_flags Σ HΣ). }
    rewrite eqtr in obsR.
    (* The erased value is the erasure of the first-order value [v] *)
    have ev2 : v2 = ErasureFunctionProperties.compile_value_erase v [].
    { eapply ErasureFunctionProperties.erases_firstorder'; [|exact hvt|exact obsR].
      first [exact wft|rewrite eP1; exact wft|subst P1; exact wft]. }
    subst v2.
    pose proof typing as [ty]. pose proof Heval as [ev].
    have nin : PCUICSN.NormalizationIn P1.1.
    { rewrite eP1. apply Normalisation. exact wft. }
    have ty1 : PCUICTyping.typing P1.1 [] P1.2
      (PCUICAst.mkApps (PCUICAst.tInd i u) (List.map PCUICExpandLets.trans args)).
    { rewrite eP1. pose proof (PCUICExpandLetsCorrectness.expand_lets_sound ty) as X1.
      rewrite PCUICExpandLetsCorrectness.trans_mkApps in X1. exact X1. }
    have ax1 : PCUICClassification.axiom_free P1.1.
    { rewrite eP1. now eapply (PCUICExpandLetsCorrectness.trans_axiom_free Σ). }
    have fo1 : PCUICFirstorder.firstorder_ind P1.1 (PCUICFirstorder.firstorder_env P1.1) i.
    { rewrite eP1. cbn. eapply (PCUICExpandLetsCorrectness.trans_firstorder_ind Σ); eauto. }
    have ev1 : PCUICWcbvEval.eval P1.1 P1.2 v.
    { rewrite eP1 -eqtr. cbn.
      unshelve eapply (PCUICExpandLetsCorrectness.trans_wcbveval (cf := extraction_checker_flags)
        (Σ := (Σ.1, Σ.2))).
      all: first [exact ev | apply HΣ | now eapply PCUICExpandLetsCorrectness.trans_wf, HΣ
        | now eapply PCUICClosedTyp.subject_closed in ty]. }
    destruct (erase_tranform_noeta_firstorder (p := P1) (pr := prE) (normalization_in := nin)
      ty1 ax1 fo1 ev1 P2 (eq_sym eP2)) as (hpres & [ev2] & fo2).
    destruct hpost2 as [[wfg2 wft2] lf2 lft2].
    have wfv2 : @EWellformed.wellformed EWellformed.all_env_flags P2.1 0 (ErasureFunctionProperties.compile_value_erase v [])
      := @EWcbvEval.eval_wellformed EWellformed.all_env_flags EWcbvEval.default_wcbv_flags P2.1 eq_refl wfg2 _ _ wft2 ev2.
    have ctor2 : EEtaExpandSim.ctor_tree P2.1 (ErasureFunctionProperties.compile_value_erase v []).
    { exact (erase_ctor_tree (PCUICExpandLets.trans_global Σ) P2.1 v (fst wft) hvt hpres). }
    (* The eta-expansion pass leaves it unchanged *)
    destruct obsE as [rel [val3]].
    have e3 : v3 = ErasureFunctionProperties.compile_value_erase v [].
    { eapply EEtaExpandSim.eta_value_rel_ctor_tree; tea. }
    subst v3.
    set (w := ErasureFunctionProperties.compile_value_erase v []) in *.
    have fo3 : firstorder_evalue P3.1 w := firstorder_evalue_eta_env_gen _ _ _ fo2.
    have hpres3 : erase_preserves_inductives (PCUICExpandLets.trans_global_env Σ.1) P3.1
      := ErasureFirstorder.erase_preserves_inductives_eta_env_gen _ _ _ hpres.
    have wf3 : @EWellformed.wellformed EWellformed.all_env_flags P3.1 0 w
      := @EEtaExpandSim.ctor_tree_wellformed_eta_env EWellformed.all_env_flags P2.1 w
           eq_refl eq_refl eq_refl eq_refl wfv2 ctor2.
    have exp3 : EEtaExpandedFix.expanded P3.1 [] w
      := @EEtaExpandSim.ctor_tree_expanded EWellformed.all_env_flags P3.1 w eq_refl eq_refl wf3
           (EEtaExpandSim.ctor_tree_eta_env_gen P2.1 P2.1 w ctor2).
    destruct hpost3 as [[wfg3 _] [expg3 _]].
    have prw : pre (verified_lambdabox_pipeline econf) (P3.1, w).
    { split; split; cbn; tea. }
    (* The λ□ pipeline on the first-order value *)
    have E : EConstructorsAsBlocks.compile_evalue_box (ERemoveParams.strip P3.1 w) [] = v_t.
    { rewrite compile_evalue_strip //. subst w v_t.
      apply (compile_evalue_erase (PCUICExpandLets.trans_global Σ) P3.1) => //. apply wft. }
    have [foi] := v_t_firstorder_ind _ hpres3.
    have E' := E. unfold v_t in E'. rewrite -E' in foi.
    have hv' : (transform (verified_lambdabox_pipeline econf) (P3.1, w) prw).2 = v'.
    { eapply obseq_lambdabox_firstorder; [|exact obsL|exact fo3|exact foi|exact foi].
      cbn. intros kn d h; exact h. }
    have eenv := fun pr' => verified_lambdabox_pipeline_env_irrel econf (P3.1, w) P3 prw pr' eq_refl.
    destruct (transform_lambda_box_fo_evalue_block (P3.1, w) econf prw fo3 foi) as [blk [foiv]].
    move: blk foiv. cbn zeta. rewrite hv'. move=> blk foiv.
    unfold run, time in *.
    split; [|split].
    - rewrite -hv' (transform_lambda_box_firstorder P3.1 econf w prw fo3 foi). exact E.
    - erewrite <- eenv. exact blk.
    - erewrite <- eenv. exact (sq foiv).
  Qed.

  Lemma verified_erasure_pipeline_theorem :
    ∥ eval (wfl := extraction_wcbv_flags) Σ_t t_t v_t ∥.
  Proof.
    destruct (preservation (verified_lbox_eta_erasure_pipeline econf) (Σ, t) v
      (precond _ _ _ _ typing _ econf) Heval) as [v' [ev obs]].
    destruct (lbox_eta_erasure_pipeline_firstorder _ v' obs) as [-> _].
    exact ev.
  Qed.

  (** The compiled value is also a block value in the environment of [t]. *)
  Lemma verified_erasure_pipeline_firstorder_evalue_block_t :
    firstorder_evalue_block Σ_t v_t.
  Proof.
    destruct (preservation (verified_lbox_eta_erasure_pipeline econf) (Σ, t) v
      (precond _ _ _ _ typing _ econf) Heval) as [v' [ev obs]].
    destruct (lbox_eta_erasure_pipeline_firstorder _ v' obs) as [-> [blk _]].
    exact blk.
  Qed.


End pipeline_theorem.

End GenericFirstorderPipeline.


About precond.
About precond2.
About v_t_spec.
About v_t_spec_gen.
About verified_erasure_pipeline_firstorder_evalue_block_gen.
About verified_erasure_pipeline_lookup_env_in_gen.
About pcuic_function_value.
About transform_erasure_pipeline_function'.

Print Assumptions precond.
Print Assumptions precond2.
Print Assumptions verified_erasure_pipeline_theorem.
Print Assumptions verified_erasure_pipeline_lookup_env_in.
Print Assumptions verified_erasure_pipeline_extends.
Print Assumptions verified_erasure_pipeline_firstorder_evalue_block.
Print Assumptions v_t_spec.
Print Assumptions erasure_pipeline_extends_app.
Print Assumptions transform_erasure_pipeline_function'.
Print Assumptions v_t_spec_gen.
Print Assumptions verified_erasure_pipeline_firstorder_evalue_block_gen.
Print Assumptions verified_erasure_pipeline_lookup_env_in_gen.

