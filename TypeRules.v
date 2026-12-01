From Stdlib Require Import QArith String List.
Import ListNotations.
Open Scope string_scope.

(* Energy units. *)
Inductive eunit : Type := kWh | MWh | thm | kthm.

(* Time bases - per hour (H), per gas day (D) and total (T)*)
Inductive basis : Type := PerHour | PerDay | Total.

(* Calendar dates - the argument of mkDay *)
Definition date : Type := nat.

(* Types *)
Inductive ty : Type :=
  | TNum
  | TBool
  | TQ (u : eunit) (b : basis)
  | TDay
  | TArrow (t1 t2 : ty).

(* arithmetic operators *)
Inductive arith : Type := Plus | Minus | Times.

(* Terms *)
Inductive tm : Type :=
  | tvar (x : string)
  | tabs (x : string) (t : ty) (e : tm)
  | tapp (e1 e2 : tm)
  | tnum (n : Q)
  | tbool (b : bool)
  | tarith (op : arith) (e1 e2 : tm)
  | tif (e1 e2 e3 : tm)
  | tlit (u : eunit) (b : basis) (n : Q)
  | tzero (u : eunit) (b : basis)
  | tq (u : eunit) (b : basis) (n : Q)
  | tadd (e1 e2 : tm)
  | tscale (e1 e2 : tm)
  | tleq (e1 e2 : tm)
  | tval (e : tm)
  | tconv (u u' : eunit) (e : tm)
  | tmkday (d : date)
  | tdayv (h : Q)
  | ttohour (ed e : tm)
  | ttoday (ed e : tm)
  | ttotalofday (ed e : tm)
  | ttotalofhours (ed e : tm).

Definition ctx : Type := list (string * ty).
Fixpoint lookup (G : ctx) (x : string) : option ty :=
  match G with
  | [] => None
  | (y, t) :: G' => if String.eqb x y then Some t else lookup G' x
  end.

(* The typing judgement *)
Inductive has_type : ctx -> tm -> ty -> Prop :=
  (* Variables and functions *)
  | T_Var : forall G x t,
      lookup G x = Some t ->
      has_type G (tvar x) t
  | T_Fun : forall G x t1 t2 e,
      has_type ((x, t1) :: G) e t2 ->
      has_type G (tabs x t1 e) (TArrow t1 t2)
  | T_App : forall G e1 e2 t1 t2,
      has_type G e1 (TArrow t1 t2) ->
      has_type G e2 t1 ->
      has_type G (tapp e1 e2) t2
  (* Numbers and booleans *)
  | T_Num : forall G n,
      has_type G (tnum n) TNum
  | T_Bool : forall G b,
      has_type G (tbool b) TBool
  | T_Arith : forall G op e1 e2,
      has_type G e1 TNum ->
      has_type G e2 TNum ->
      has_type G (tarith op e1 e2) TNum
  | T_If : forall G e1 e2 e3 t,
      has_type G e1 TBool ->
      has_type G e2 t ->
      has_type G e3 t ->
      has_type G (tif e1 e2 e3) t
  (* Quantities *)
  | T_Lit : forall G u b n,
      has_type G (tlit u b n) (TQ u b)
  | T_Zero : forall G u b,
      has_type G (tzero u b) (TQ u b)
  | T_Q : forall G u b n,
      has_type G (tq u b n) (TQ u b)
  | T_Add : forall G e1 e2 u b,
      has_type G e1 (TQ u b) ->
      has_type G e2 (TQ u b) ->
      has_type G (tadd e1 e2) (TQ u b)
  | T_Scale : forall G e1 e2 u b,
      has_type G e1 TNum ->
      has_type G e2 (TQ u b) ->
      has_type G (tscale e1 e2) (TQ u b)
  | T_Leq : forall G e1 e2 u b,
      has_type G e1 (TQ u b) ->
      has_type G e2 (TQ u b) ->
      has_type G (tleq e1 e2) TBool
  | T_Val : forall G e u b,
      has_type G e (TQ u b) ->
      has_type G (tval e) TNum
  | T_Conv : forall G e u u' b,
      has_type G e (TQ u b) ->
      has_type G (tconv u u' e) (TQ u' b)
  (* Gas day *)
  | T_MkDay : forall G d,
      has_type G (tmkday d) TDay
  | T_DayV : forall G h,
      has_type G (tdayv h) TDay
  | T_ToHour : forall G ed e u,
      has_type G ed TDay ->
      has_type G e (TQ u PerDay) ->
      has_type G (ttohour ed e) (TQ u PerHour)
  | T_ToDay : forall G ed e u,
      has_type G ed TDay ->
      has_type G e (TQ u PerHour) ->
      has_type G (ttoday ed e) (TQ u PerDay)
  | T_TotalOfDay : forall G ed e u,
      has_type G ed TDay ->
      has_type G e (TQ u PerDay) ->
      has_type G (ttotalofday ed e) (TQ u Total)
  | T_TotalOfHours : forall G ed e u,
      has_type G ed TDay ->
      has_type G e (TQ u PerHour) ->
      has_type G (ttotalofhours ed e) (TQ u Total).

(* Unit safety at the type level - MWh per hour + MWh per day has no type. *)
Example no_mixed_bases : forall t,
  ~ has_type [] (tadd (tlit MWh PerHour 2) (tlit MWh PerDay 1)) t.
Proof.
  intros t Ht.
  inversion Ht; subst. 
  inversion H2; subst.
  inversion H4.
Qed.

(* The hard-coded 25 from the report is well typed*)
Example hard_coded_24_is_well_typed :
  has_type []
    (tabs "q" (TQ MWh PerDay)
       (tscale (tarith Times (tval (tvar "q")) (tnum (1 # 24))) (tlit MWh PerHour 1)))
    (TArrow (TQ MWh PerDay) (TQ MWh PerHour)).
Proof.
    intros. repeat constructor. repeat econstructor. 
Qed.

(* Values and substitutions (STC) *)
Inductive value : tm -> Prop :=
    |v_abs :forall x t e, value (tabs x t e)
    |v_num : forall n, value (tnum n)
    |v_bool : forall b, value (tbool b)
    |v_q : forall u b n, value (tq u b n)
    |v_day : forall h, value (tdayv h).
Hint Constructors value : core.

(* substition e[s/x] *)
Fixpoint subst (x: string) (s : tm) (e: tm) : tm :=
    match e with
    | tvar y => if String.eqb x y then s else e
    | tabs y t e1 => if String.eqb x y then e else tabs y t (subst x s e1)
    | tapp e1 e2 => tapp (subst x s e1) (subst x s e2)
    | tarith op e1 e2 => tarith op (subst x s e1) (subst x s e2)
    | tif e1 e2 e3 => tif (subst x s e1) (subst x s e2) (subst x s e3)
    | tadd e1 e2 => tadd (subst x s e1) (subst x s e2)
    | tscale e1 e2 => tscale (subst x s e1) (subst x s e2)
    | tleq e1 e2 => tleq (subst x s e1) (subst x s e2)
    | tval e => tval (subst x s e)
    | tconv u u' e => tconv u u' (subst x s e)
    | ttohour ed e => ttohour (subst x s ed) (subst x s e)
    | ttoday ed e => ttoday (subst x s ed) (subst x s e)
    | ttotalofday ed e => ttotalofday (subst x s ed) (subst x s e)
    | ttotalofhours ed e => ttotalofhours (subst x s ed) (subst x s e)
    | tnum _ | tbool _ | tlit _ _ _ | tzero _ _ | tq _ _ _ | tmkday _ | tdayv _ => e
    end.

Open Scope Q_scope.

(* The substitution lemma *)
Definition sigma (u : eunit) : Q :=
    match u with
    | kWh => 1
    | MWh => 1000
    | thm => 293071 # 10000
    | kthm => 293071 # 10
    end.
Definition arith_op(op : arith) (n m : Q) : Q :=
    match op with
    | Plus => n + m
    | Minus => n - m
    | Times => n * m
    end.

(* An argument fits a parameter of type Q[u, β] only if it carries the tags u and β. *)
Definition fits (t : ty) (v : tm) : Prop :=
  match t, v with
  | TQ u b, tq u' b' _ => u = u' /\ b = b'
  | TQ _ _, _ => False
  | _, _ => True
  end.

Section Semantics.
(* The number of hours of each gas day (23, 24 or 25). Kept abstract: the results hold for every choice. *)
Variable hours : date -> Q.

Reserved Notation "e '-->' e'" (at level 55, right associativity).
Inductive step : tm -> tm -> Prop :=
  (* Functions, call by value, left to right *)
  | ST_AppAbs : forall x t e v, value v -> fits t v -> tapp (tabs x t e) v --> subst x v e
  | ST_App1 : forall e1 e1' e2, e1 --> e1' -> tapp e1 e2 --> tapp e1' e2
  | ST_App2 : forall v1 e2 e2', value v1 -> e2 --> e2' -> tapp v1 e2 --> tapp v1 e2'
  (* Numbers and booleans *)
  | ST_Arith : forall op n m, tarith op (tnum n) (tnum m) --> tnum (arith_op op n m)
  | ST_Arith1 : forall op e1 e1' e2, e1 --> e1' -> tarith op e1 e2 --> tarith op e1' e2
  | ST_Arith2 : forall op v1 e2 e2', value v1 -> e2 --> e2' -> tarith op v1 e2 --> tarith op v1 e2'
  | ST_IfTrue : forall e1 e2, tif (tbool true) e1 e2 --> e1
  | ST_IfFalse : forall e1 e2, tif (tbool false) e1 e2 --> e2
  | ST_If : forall e e' e1 e2, e --> e' -> tif e e1 e2 --> tif e' e1 e2
  (* Quantities *)
  | ST_Lit : forall u b n, tlit u b n --> tq u b n
  | ST_Zero : forall u b, tzero u b --> tq u b 0
  | ST_Add : forall u b n m, tadd (tq u b n) (tq u b m) --> tq u b (n + m)
  | ST_Add1 : forall e1 e1' e2, e1 --> e1' -> tadd e1 e2 --> tadd e1' e2
  | ST_Add2 : forall v1 e2 e2', value v1 -> e2 --> e2' -> tadd v1 e2 --> tadd v1 e2'
  | ST_Scale : forall u b k n, tscale (tnum k) (tq u b n) --> tq u b (k * n)
  | ST_Scale1 : forall e1 e1' e2, e1 --> e1' -> tscale e1 e2 --> tscale e1' e2
  | ST_Scale2 : forall v1 e2 e2', value v1 -> e2 --> e2' -> tscale v1 e2 --> tscale v1 e2'
  | ST_Leq : forall u b n m, tleq (tq u b n) (tq u b m) --> tbool (Qle_bool n m)
  | ST_Leq1 : forall e1 e1' e2, e1 --> e1' -> tleq e1 e2 --> tleq e1' e2
  | ST_Leq2 : forall v1 e2 e2', value v1 -> e2 --> e2' -> tleq v1 e2 --> tleq v1 e2'
  | ST_Val : forall u b n, tval (tq u b n) --> tnum n
  | ST_Val1 : forall e e', e --> e' -> tval e --> tval e'
  | ST_Conv : forall u u' b n, tconv u u' (tq u b n) --> tq u' b (n * sigma u / sigma u')
  | ST_Conv1 : forall u u' e e', e --> e' -> tconv u u' e --> tconv u u' e'
  (* Gas day *)
  | ST_MkDay : forall d, tmkday d --> tdayv (hours d)
  | ST_ToHour : forall h u n, ttohour (tdayv h) (tq u PerDay n) --> tq u PerHour (n / h)
  | ST_ToHour1 : forall ed ed' e, ed --> ed' -> ttohour ed e --> ttohour ed' e
  | ST_ToHour2 : forall vd e e', value vd -> e --> e' -> ttohour vd e --> ttohour vd e'
  | ST_ToDay : forall h u n, ttoday (tdayv h) (tq u PerHour n) --> tq u PerDay (n * h)
  | ST_ToDay1 : forall ed ed' e, ed --> ed' -> ttoday ed e --> ttoday ed' e
  | ST_ToDay2 : forall vd e e', value vd -> e --> e' -> ttoday vd e --> ttoday vd e'
  | ST_TotalOfDay : forall h u n, ttotalofday (tdayv h) (tq u PerDay n) --> tq u Total n
  | ST_TotalOfDay1 : forall ed ed' e, ed --> ed' -> ttotalofday ed e --> ttotalofday ed' e
  | ST_TotalOfDay2 : forall vd e e', value vd -> e --> e' -> ttotalofday vd e --> ttotalofday vd e'
  | ST_TotalOfHours : forall h u n, ttotalofhours (tdayv h) (tq u PerHour n) --> tq u Total (n * h)
  | ST_TotalOfHours1 : forall ed ed' e, ed --> ed' -> ttotalofhours ed e --> ttotalofhours ed' e
  | ST_TotalOfHours2 : forall vd e e', value vd -> e --> e' -> ttotalofhours vd e --> ttotalofhours vd e'

where "e '-->' e'" := (step e e').

Hint Constructors step : core.

(* Many steps (Smallstep). *)
Inductive multi : tm -> tm -> Prop :=
  | multi_refl : forall e, multi e e
  | multi_step : forall e1 e2 e3, e1 --> e2 -> multi e2 e3 -> multi e1 e3.

Notation "e '-->*' e'" := (multi e e') (at level 40).

Definition normal_form (e : tm) : Prop := ~ exists e', e --> e'.

(* A stuck term has no next step but is not a value either. *)
Definition stuck (e : tm) : Prop := normal_form e /\ ~ value e.

(* Adding MWh per hour to MWh per day is stuck: this is the UnitErr of the report. *)
Example unit_error_is_stuck : stuck (tadd (tq MWh PerHour 5) (tq MWh PerDay 5)).
Proof.
split.
    - unfold normal_form. intros[e' Hs]. inversion Hs; subst; [discriminate | inversion H2 | inversion H3].
    - intros Hv. inversion Hv.
Qed.


(* Canonical forms (StlcProp) *)
Ltac solve_canonical :=
  intros;
  match goal with
  | [ Hv : value ?v, Ht : has_type [] ?v _ |- _ ] =>
      inversion Hv; subst;
      inversion Ht; subst;
      repeat eexists; reflexivity
  end.
(* A closed value of a type has the shape that type promises. *)
Lemma canonical_forms_num : forall v, has_type [] v TNum -> value v -> exists n, v = tnum n.
Proof. solve_canonical. Qed.

Lemma canonical_forms_bool : forall v, has_type [] v TBool -> value v -> exists b, v = tbool b.
Proof. solve_canonical. Qed.

Lemma canonical_forms_q : forall v u b, has_type [] v (TQ u b) -> value v -> exists n, v = tq u b n.
Proof. solve_canonical. Qed.

Lemma canonical_forms_day : forall v, has_type [] v TDay -> value v -> exists h, v = tdayv h.
Proof. solve_canonical. Qed.

Lemma canonical_forms_fun : forall v t1 t2,
  has_type [] v (TArrow t1 t2) -> value v -> exists x e, v = tabs x t1 e.
Proof. solve_canonical. Qed.

(* A well-typed argument always fits its parameter, so (ST_AppAbs) never gets stuck on a tag mismatch. *)
Lemma fits_typed : forall v t, has_type [] v t -> value v -> fits t v.
Proof.
  intros v t Ht Hv. destruct t; simpl; auto.
  destruct (canonical_forms_q _ _ _ Ht Hv) as [n ->]. auto.
Qed.


(* Progress *)

(* A closed, well-typed term is a value or can take a step. *)
Theorem progress : forall e t, has_type [] e t -> value e \/ exists e', e --> e'.
Proof.
    intros. remember [] as G eqn:HeqG. induction H; subst; eauto.
    - discriminate H.
    - (*tapp*)right. destruct (IHhas_type1 eq_refl) as [Hv1 | [e1' Hstep1]].
        + destruct (IHhas_type2 eq_refl) as [Hv2 | [e2' Hstep2]].
            * apply (canonical_forms_fun _ _ _ H) in Hv1. 
              destruct Hv1 as [x [e' Heq]]. subst. exists (subst x e2 e'). apply ST_AppAbs; [auto|]. 
              apply fits_typed; auto.
            * exists (tapp e1 e2'). apply ST_App2; auto.
        + exists (tapp e1' e2). apply ST_App1; auto.
    - (*tarith*)right. destruct (IHhas_type1 eq_refl) as [Hv1 | [e1' Hstep1]].
        + destruct (IHhas_type2 eq_refl) as [Hv2 | [e2' Hstep2]].
            * apply (canonical_forms_num _ H) in Hv1. destruct Hv1 as [n1 ->].
              apply (canonical_forms_num _ H0) in Hv2. destruct Hv2 as [n2 ->]. exists (tnum (arith_op op n1 n2)). apply ST_Arith; auto.
            * exists (tarith op e1 e2'). apply ST_Arith2; auto.
        + exists (tarith op e1' e2). apply ST_Arith1; auto.
    - (*tif*)right. destruct(IHhas_type1 eq_refl) as [Hv1 | [e1' Hstep1]].
        + apply (canonical_forms_bool _ H) in Hv1 as [b Heq1]; subst. destruct b.
            * exists e2. constructor. (*True*)
            * exists e3. constructor. (*False*)
        + exists (tif e1' e2 e3). apply ST_If; assumption.
    - (*tadd*) right. destruct (IHhas_type1 eq_refl) as [Hv1 | [e1' Hstep1]].
        + destruct (IHhas_type2 eq_refl) as [Hv2 | [e2' Hstep2]].
            * apply (canonical_forms_q _ _ _ H) in Hv1 as [n1 Heq1]; subst.
              apply (canonical_forms_q _ _ _ H0) in Hv2 as [n2 Heq2]; subst.
              exists (tq u b (n1 + n2)). auto.
            * exists (tadd e1 e2'). apply ST_Add2; auto.
        + exists (tadd e1' e2). apply ST_Add1; auto.
    - (*tscale*)right. destruct IHhas_type1 as [Hv1 | [e1' Hs1]].
        + destruct IHhas_type2 as [Hv2 | [e2' Hs2]]; auto.
        + destruct (IHhas_type2 eq_refl) as [Hv2 | [e2' Hstep2]].
            *   apply (canonical_forms_num _ H) in Hv1 as [k Heq1]; subst.
                apply (canonical_forms_q _ _ _ H0) in Hv2 as [n Heq2]; subst.
                exists (tq u b (k * n)). auto.
            *   exists (tscale e1 e2').
                apply ST_Scale2; auto.
        + exists (tscale e1' e2).
          apply ST_Scale1; auto.
    - (*tleq*) right. destruct IHhas_type1 as [Hv1 | [e1' Hs1]].
        + destruct IHhas_type2 as [Hv2 | [e2' Hs2]]; auto.
        + destruct (IHhas_type2 eq_refl) as [Hv2 | [e2' Hstep2]]; auto.
            *   apply (canonical_forms_q _ _ _ H) in Hv1 as [n1 Heq1]; subst.
                apply (canonical_forms_q _ _ _ H0) in Hv2 as [n2 Heq2]; subst.
                exists (tbool (Qle_bool n1 n2)). auto.
            *   exists (tleq e1 e2').
                apply ST_Leq2; auto.
        + exists (tleq e1' e2). apply ST_Leq1; assumption.
    - (*tval*) right. destruct IHhas_type as [Hv | [e' Hs]]; auto.
        + apply (canonical_forms_q _ _ _ H) in Hv as [n Heq]; subst.
          exists (tnum n). auto.
        + exists (tval e'). auto.
    - (*tconv*) right. destruct IHhas_type as [Hv | [e' Hs]]; auto.
        + apply (canonical_forms_q _ _ _ H) in Hv as [n Heq]; subst.
          exists (tq u' b (n * sigma u / sigma u')). auto.
        + exists (tconv u u' e'). auto.
    - right. destruct IHhas_type1 as [Hv1 | [e1' Hs1]]; auto.
        +  destruct (IHhas_type2 eq_refl) as [Hv2 | [e' Hstep2]].
            * apply (canonical_forms_day _ H) in Hv1 as [h Heqd]; subst.
            apply (canonical_forms_q _ _ _ H0) in Hv2 as [n Heq]; subst.
            exists (tq u PerHour (n / h)). auto.
            * exists (ttohour ed e'). apply ST_ToHour2; assumption.
        + exists (ttohour e1' e). apply ST_ToHour1; subst. auto. 
    - (*ttoday*) right. destruct IHhas_type1 as [Hv1 | [e1' Hs1]]; auto.
        +  destruct (IHhas_type2 eq_refl) as [Hv2 | [e' Hstep2]].
            * apply (canonical_forms_day _ H) in Hv1 as [h Heqd]; subst.
            apply (canonical_forms_q _ _ _ H0) in Hv2 as [n Heq]; subst.
            exists (tq u PerDay (n * h)). auto.
            * exists (ttoday ed e'). apply ST_ToDay2; assumption.
        + exists (ttoday e1' e). apply ST_ToDay1; subst. auto.
    - (* ttotalofday*) right. destruct IHhas_type1 as [Hv1 | [e1' Hs1]]; auto.
        +  destruct (IHhas_type2 eq_refl) as [Hv2 | [e' Hstep2]].
            * apply (canonical_forms_day _ H) in Hv1 as [h Heqd]; subst.
            apply (canonical_forms_q _ _ _ H0) in Hv2 as [n Heq]; subst.
            exists (tq u Total n). auto.
            * exists (ttotalofday ed e'). apply ST_TotalOfDay2; assumption.
        + exists (ttotalofday e1' e). apply ST_TotalOfDay1; subst. auto.  
    - (* ttotalofhours*) right. destruct IHhas_type1 as [Hv1 | [e1' Hs1]]; auto.
        +  destruct (IHhas_type2 eq_refl) as [Hv2 | [e' Hstep2]].
            * apply (canonical_forms_day _ H) in Hv1 as [h Heqd]; subst.
            apply (canonical_forms_q _ _ _ H0) in Hv2 as [n Heq]; subst.
            exists (tq u Total (n * h)). auto.
            * exists (ttotalofhours ed e'). apply ST_TotalOfHours2; assumption.
        + exists (ttotalofhours e1' e). apply ST_TotalOfHours1; subst. auto. 
Qed.

(* Preservation *)
Definition includedin (G G' : ctx) : Prop :=
  forall x t, lookup G x = Some t -> lookup G' x = Some t.

Lemma includedin_update : forall G G' x t,
  includedin G G' -> includedin ((x, t) :: G) ((x, t) :: G').
Proof.
  unfold includedin. simpl. intros G G' x t Hinc y ty.
  destruct (String.eqb y x); auto.
Qed.

(* Weakening: a term keeps its type in a larger context. *)
Lemma weakening : forall G G' e t, includedin G G' -> has_type G e t -> has_type G' e t.
Proof.
  intros G G' e t Hinc Ht. generalize dependent G'.
  induction Ht; intros G' Hinc; econstructor; eauto using includedin_update.
Qed.

Lemma weakening_empty : forall G e t, has_type [] e t -> has_type G e t.
Proof.
  intros G e t. apply weakening. intros x tx Hx. discriminate Hx.
Qed.

(* Substitution: replacing x by a closed value of its type keeps the type. *)
Lemma substitution_preserves_typing : forall G x U e v t,
  has_type ((x, U) :: G) e t ->
  has_type [] v U ->
  has_type G (subst x v e) t.
Proof.
    intros G x U e v t Ht Hv. generalize dependent G. generalize dependent t.
    induction e; intros t' G Ht; simpl;
        (* Every case except variables and functions follows from the induction hypotheses *)
        try (inversion Ht; subst; econstructor; eauto; auto).
    - (* tvar y *)
        match goal with |- context [tvar ?z] => rename z into y end. inversion Ht; subst. simpl in *.
        destruct (String.eqb_spec x y) as [Heq | Hneq].
        + subst. rewrite String.eqb_refl in *.
        match goal with H : Some _ = Some _ |- _ => injection H as <- end.
        apply weakening_empty. assumption.
        + assert (Hyx : String.eqb y x = false) by (apply String.eqb_neq; congruence).
        rewrite Hyx in *. constructor. assumption.
    - (* tabs y T1 e *)
        match goal with |- context [tabs ?z ?T _] => rename z into y, T into T1 end. inversion Ht; subst.
        destruct (String.eqb_spec x y) as [Heq | Hneq].
        + subst. constructor. eapply weakening; [| eassumption].
        intros z tz. simpl. destruct (String.eqb z y); auto.
        + constructor. apply IHe. eapply weakening; [| eassumption].
        intros z tz. simpl.
        destruct (String.eqb_spec z y); destruct (String.eqb_spec z x); subst; auto; congruence.
Qed.

(* A step keeps the type of a closed term. *)
Theorem preservation : forall e e' t, has_type [] e t -> e --> e' -> has_type [] e' t.
Proof.
 intros e e' t Ht. generalize dependent e'.
  remember (@nil (string * ty)) as G eqn:HG.
  induction Ht; intros e' Hs; subst; inversion Hs; subst; try solve [eauto using has_type].
  all: try (match goal with H : has_type _ (tq _ _ _) _ |- _ => inversion H; subst end; constructor).
  - inversion Ht1; subst. eapply substitution_preserves_typing; eassumption.
Qed.

(* Soundness - Proposition 1 *)
(* A closed, well-typed program never gets stuck, however many steps it takes, so it never gives UnitErr. *)
Corollary soundness : forall e e' t, has_type [] e t -> e -->* e' -> ~ stuck e'.
Proof.
  intros e e' t Ht Hm. generalize dependent Ht.
  induction Hm as [e | e1 e2 e3 Hs Hm IH]; intros Ht [Hnf Hnv].
  - destruct (progress _ _ Ht) as [Hv | Hst];  auto. 
  - apply IH; [eapply preservation; eauto | split; assumption].
Qed.

(* Fundamental Lemma And Theorem *)

(* e ⇓ v as a relation on whole derivations. Every rule mirrors a step rule, and [multi_eval] shows that
   e -->* v with v a value gives eval e v, so the theorem below is about the ⇓ of the report. *)
Inductive eval : tm -> tm -> Prop :=
  | E_Val : forall v, value v -> eval v v
  | E_App : forall e1 e2 x t e v2 v,
      eval e1 (tabs x t e) -> eval e2 v2 -> fits t v2 -> eval (subst x v2 e) v -> eval (tapp e1 e2) v
  | E_Arith : forall op e1 e2 n m,
      eval e1 (tnum n) -> eval e2 (tnum m) -> eval (tarith op e1 e2) (tnum (arith_op op n m))
  | E_IfTrue : forall e e1 e2 v, eval e (tbool true) -> eval e1 v -> eval (tif e e1 e2) v
  | E_IfFalse : forall e e1 e2 v, eval e (tbool false) -> eval e2 v -> eval (tif e e1 e2) v
  | E_Lit : forall u b n, eval (tlit u b n) (tq u b n)
  | E_Zero : forall u b, eval (tzero u b) (tq u b 0)
  | E_Add : forall e1 e2 u b n m,
      eval e1 (tq u b n) -> eval e2 (tq u b m) -> eval (tadd e1 e2) (tq u b (n + m))
  | E_Scale : forall e1 e2 u b k n,
      eval e1 (tnum k) -> eval e2 (tq u b n) -> eval (tscale e1 e2) (tq u b (k * n))
  | E_Leq : forall e1 e2 u b n m,
      eval e1 (tq u b n) -> eval e2 (tq u b m) -> eval (tleq e1 e2) (tbool (Qle_bool n m))
  | E_ValOf : forall e u b n, eval e (tq u b n) -> eval (tval e) (tnum n)
  | E_Conv : forall e u u' b n, eval e (tq u b n) -> eval (tconv u u' e) (tq u' b (n * sigma u / sigma u'))
  | E_MkDay : forall d, eval (tmkday d) (tdayv (hours d))
  | E_ToHour : forall ed e h u n,
      eval ed (tdayv h) -> eval e (tq u PerDay n) -> eval (ttohour ed e) (tq u PerHour (n / h))
  | E_ToDay : forall ed e h u n,
      eval ed (tdayv h) -> eval e (tq u PerHour n) -> eval (ttoday ed e) (tq u PerDay (n * h))
  | E_TotalOfDay : forall ed e h u n,
      eval ed (tdayv h) -> eval e (tq u PerDay n) -> eval (ttotalofday ed e) (tq u Total n)
  | E_TotalOfHours : forall ed e h u n,
      eval ed (tdayv h) -> eval e (tq u PerHour n) -> eval (ttotalofhours ed e) (tq u Total (n * h)).

(* A step followed by an evaluation is an evaluation. *)
Lemma step_eval : forall e e' v, e --> e' -> eval e' v -> eval e v.
Proof.
  intros e e' v Hs. generalize dependent v.
  induction Hs; intros w Hev; try solve [eauto using eval];
    inversion Hev; subst;
    try (match goal with H : value _ |- _ => solve [inversion H] end);
    eauto using eval.
Qed.

Lemma multi_eval : forall e v, e -->* v -> value v -> eval e v.
Proof.
  intros e v Hm Hv. induction Hm.
  - apply E_Val. assumption.
  - eapply step_eval; eauto.
Qed.

(* A value evaluates only to itself. *)
Lemma eval_value : forall v w, value v -> eval v w -> w = v.
Proof. 
    intros v w Hv He. inversion Hv; subst; inversion He; subst; reflexivity. 
Qed.

(* Side conditions S1 - S3*)
Fixpoint sc (e : tm) : Prop :=
  match e with
  | tmkday _ => False                                    (* (S1) no mkDay *)
  | tq _ _ _ | tdayv _ => False                          (* (S2) no run-time values *)
  | tlit _ PerHour _ => False                            (* (S3) no per-hour literal *)
  | tvar _ | tnum _ | tbool _ | tlit _ _ _ | tzero _ _ => True
  | tabs _ _ e1 | tval e1 | tconv _ _ e1 => sc e1
  | tapp e1 e2 | tarith _ e1 e2 | tadd e1 e2 | tscale e1 e2 | tleq e1 e2
  | ttohour e1 e2 | ttoday e1 e2 | ttotalofday e1 e2 | ttotalofhours e1 e2 => sc e1 /\ sc e2
  | tif e0 e1 e2 => sc e0 /\ sc e1 /\ sc e2
  end.

(* Free variables *)
Fixpoint fv (e : tm) : list string :=
  match e with
  | tvar x => [x]
  | tabs x _ e1 => remove string_dec x (fv e1)
  | tapp e1 e2 | tarith _ e1 e2 | tadd e1 e2 | tscale e1 e2 | tleq e1 e2
  | ttohour e1 e2 | ttoday e1 e2 | ttotalofday e1 e2 | ttotalofhours e1 e2 => fv e1 ++ fv e2
  | tif e0 e1 e2 => fv e0 ++ fv e1 ++ fv e2
  | tval e1 | tconv _ _ e1 => fv e1
  | tnum _ | tbool _ | tlit _ _ _ | tzero _ _ | tq _ _ _ | tmkday _ | tdayv _ => []
  end.

Definition closed (e : tm) : Prop := forall x, ~ In x (fv e).

Lemma subst_not_free : forall y s e, ~ In y (fv e) -> subst y s e = e.
Proof.
  intros y s e. induction e; simpl; intros Hnf; rewrite ?in_app_iff in Hnf;
    try reflexivity; 
    try solve [ f_equal;
                match goal with IH : _ -> subst _ _ ?e = ?e |- subst _ _ ?e = ?e => apply IH end;
                intro; apply Hnf; tauto ]. 
  - (* tvar *) destruct (String.eqb_spec y x); [subst; exfalso; apply Hnf; left; reflexivity | reflexivity].
  - (* tabs *) destruct (String.eqb_spec y x); [reflexivity |].
    rewrite IHe; [reflexivity |]. intro Hin. apply Hnf. apply in_in_remove; assumption.
Qed.

(* A substitution gamma maps variables to values. The newest binding comes first, as in contexts. *)
Definition env : Type := list (string * tm).

Fixpoint lookup_env (ss : env) (x : string) : option tm :=
  match ss with
  | [] => None
  | (y, v) :: ss' => if String.eqb x y then Some v else lookup_env ss' x
  end.

(* gamma without x, used under a binder of x. *)
Fixpoint drop (x : string) (ss : env) : env :=
  match ss with
  | [] => []
  | (y, v) :: ss' => if String.eqb x y then drop x ss' else (y, v) :: drop x ss'
  end.

Lemma lookup_drop_eq : forall ss x, lookup_env (drop x ss) x = None.
Proof.
  induction ss as [| [y v] ss IH]; intros x; simpl; auto.
  destruct (String.eqb x y) eqn:Hxy; simpl; try rewrite Hxy; auto.
Qed.

Lemma lookup_drop_neq : forall ss x y, x <> y -> lookup_env (drop x ss) y = lookup_env ss y.
Proof.
  induction ss as [| [z v] ss IH]; intros x y Hxy; simpl; auto.
  destruct (String.eqb_spec x z); simpl.
  - subst. destruct (String.eqb_spec y z); [congruence | auto].
  - rewrite IH by assumption. reflexivity.
Qed.

Definition closed_env (ss : env) : Prop := forall x v, lookup_env ss x = Some v -> closed v.

Lemma closed_env_drop : forall ss x, closed_env ss -> closed_env (drop x ss).
Proof.
  intros ss x Hc y v Hy. destruct (String.eqb_spec x y).
  - subst. rewrite lookup_drop_eq in Hy. discriminate.
  - rewrite lookup_drop_neq in Hy by assumption. eauto.
Qed.

(* gamma(e): replace every free variable of e by its value in gamma, all at once. *)
Fixpoint msubst (ss : env) (e : tm) : tm :=
  match e with
  | tvar x => match lookup_env ss x with Some v => v | None => e end
  | tabs x t e1 => tabs x t (msubst (drop x ss) e1)
  | tapp e1 e2 => tapp (msubst ss e1) (msubst ss e2)
  | tarith op e1 e2 => tarith op (msubst ss e1) (msubst ss e2)
  | tif e0 e1 e2 => tif (msubst ss e0) (msubst ss e1) (msubst ss e2)
  | tadd e1 e2 => tadd (msubst ss e1) (msubst ss e2)
  | tscale e1 e2 => tscale (msubst ss e1) (msubst ss e2)
  | tleq e1 e2 => tleq (msubst ss e1) (msubst ss e2)
  | tval e1 => tval (msubst ss e1)
  | tconv u u' e1 => tconv u u' (msubst ss e1)
  | ttohour ed e1 => ttohour (msubst ss ed) (msubst ss e1)
  | ttoday ed e1 => ttoday (msubst ss ed) (msubst ss e1)
  | ttotalofday ed e1 => ttotalofday (msubst ss ed) (msubst ss e1)
  | ttotalofhours ed e1 => ttotalofhours (msubst ss ed) (msubst ss e1)
  | tnum _ | tbool _ | tlit _ _ _ | tzero _ _ | tq _ _ _ | tmkday _ | tdayv _ => e
  end.

Lemma msubst_nil : forall e, msubst [] e = e.
Proof. induction e; simpl; congruence. Qed.

(* The free variables of γ(e) are the free variables of e that γ does not replace. *)
Lemma fv_msubst : forall e ss z, closed_env ss -> In z (fv (msubst ss e)) -> In z (fv e) /\ lookup_env ss z = None.
Proof.
  induction e; intros ss z Hc Hz; simpl in Hz |- *; rewrite ?in_app_iff in Hz |- *;
    try contradiction;
    try solve [ repeat match goal with H : _ \/ _ |- _ => destruct H end;
                match goal with
                | H : In z (fv (msubst ss ?e)), IH : forall _ _, closed_env _ -> In _ (fv (msubst _ ?e)) -> _ |- _ =>
                    destruct (IH ss z Hc H); split; [tauto | assumption]
                end ].
  - (* tvar *) destruct (lookup_env ss x) eqn:Hl.
    + exfalso. exact (Hc x t Hl z Hz).
    + simpl in Hz. destruct Hz as [Hz | []]. subst. auto.
  - (* tabs *) apply in_remove in Hz as [Hz Hne].
    destruct (IHe (drop x ss) z (closed_env_drop ss x Hc) Hz) as [Hin Hl].
    split; [apply in_in_remove; assumption |].
    rewrite lookup_drop_neq in Hl; [assumption | congruence].
Qed.

(* Substituting one more closed value, for a variable that γ does not cover, extends γ. *)
Lemma subst_msubst : forall e ss y w,
  closed_env ss -> lookup_env ss y = None -> subst y w (msubst ss e) = msubst ((y, w) :: ss) e.
Proof.
  induction e; intros ss y w Hc Hn; simpl; try reflexivity; try solve [f_equal; auto].
  - (* tvar *) destruct (String.eqb_spec x y).
    + subst. rewrite Hn. simpl. rewrite String.eqb_refl. reflexivity.
    + destruct (lookup_env ss x) eqn:Hl.
      * apply subst_not_free. exact (Hc x t Hl y).
      * simpl. destruct (String.eqb_spec y x); [congruence | reflexivity].
  - (* tabs *) destruct (String.eqb_spec y x).
    + subst. rewrite String.eqb_refl. reflexivity.
    + destruct (String.eqb_spec x y); [congruence |]. f_equal. apply IHe.
      * apply closed_env_drop. assumption.
      * rewrite lookup_drop_neq by congruence. assumption.
Qed.

(* A well-typed term only has free variables from its context. *)
Lemma typing_fv : forall G e t z, has_type G e t -> In z (fv e) -> exists t', lookup G z = Some t'.
Proof.
  intros G e t z Ht. induction Ht; simpl; intros Hz; rewrite ?in_app_iff in Hz;
    try solve [ repeat match goal with H : _ \/ _ |- _ => destruct H end; subst; try contradiction; eauto ].
  (* T_Fun *)
  apply in_remove in Hz as [Hz Hne]. destruct (IHHt Hz) as [t' Hl]. simpl in Hl.
  destruct (String.eqb_spec z x); [contradiction | eauto].
Qed.

(* Good values V[tau] and good terms epsilon[tau] *)
(* V[tau] - The values are also closed - implicit in the report *)
Fixpoint V (t : ty) (v : tm) : Prop :=
  match t with
  | TNum => exists n, v = tnum n
  | TBool => exists b, v = tbool b
  | TQ u PerHour => exists n, v = tq u PerHour n /\ n == 0              (* only zero *)
  | TQ u b => exists n, v = tq u b n                                    (* all daily and total values *)
  | TDay => False                                                       (* no gas day *)
  | TArrow t1 t2 =>                                                     (* good inputs, good results *)
      closed v /\ exists x e, v = tabs x t1 e /\ forall v', V t1 v' -> forall w, eval (subst x v' e) w -> V t2 w
  end.

(* epsilon[tau]: every result is good. *)
Definition E (t : ty) (e : tm) : Prop := forall v, eval e v -> V t v.

Lemma V_value : forall t v, V t v -> value v.
Proof.
  intros t v HV. destruct t as [| | u b | | t1 t2]; try destruct b; simpl in HV;
    repeat match goal with H : exists _, _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end;
    subst; try contradiction; auto.
Qed.

Lemma V_closed : forall t v, V t v -> closed v.
Proof.
  intros t v HV. destruct t as [| | u b | | t1 t2]; try destruct b; simpl in HV;
    repeat match goal with H : exists _, _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end;
    subst; try contradiction;  try assumption; intros z Hz; simpl in Hz; contradiction.
Qed.

(* gamma satisies Gamma : every variable of Gamma gets a good value. The values of gamma are closed, also those of variables that are
   not in Gamma; dom(gamma) = dom(Gamma) is not needed. *)
Definition inst (G : ctx) (ss : env) : Prop :=
  closed_env ss /\ forall x t, lookup G x = Some t -> exists v, lookup_env ss x = Some v /\ V t v.

(* Fundamental Lemma *)
Ltac use_ih ss Hinst :=
  repeat match goal with
  | Hx : eval (msubst ss ?e) ?v, IH : sc ?e -> _ |- _ =>
      let HV := fresh "HV" in
      pose proof (IH ltac:(tauto) ss Hinst _ Hx) as HV; clear Hx; simpl in HV
  end.

(* A quantity result: hourly results are zero because the hourly operands are zero. *)
Ltac quantity b :=
  destruct b; simpl in *; try contradiction;
  repeat match goal with
  | H : exists _, _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  | H : tq _ _ _ = tq _ _ _ |- _ => injection H; clear H; intros; subst
  end;
  first [ eexists; reflexivity
        | eexists; split;
          [ reflexivity
          | repeat (match goal with H : _ == 0 |- _ => rewrite H; clear H end); try unfold Qdiv; ring ] ].

Lemma inst_extend : forall G ss x t v,
  inst G ss -> V t v -> inst ((x, t) :: G) ((x, v) :: drop x ss).
Proof.
  intros G ss x t v [Hc Hg] Hv. split.
  - intros y vy Hy. simpl in Hy. destruct (String.eqb y x).
    + injection Hy as <-. exact (V_closed _ _ Hv).
    + exact (closed_env_drop ss x Hc _ _ Hy).
  - intros y ty Hy. simpl in Hy |- *. destruct (String.eqb_spec y x).
    + injection Hy as <-. eauto.
    + rewrite lookup_drop_neq by congruence. eauto.
Qed.

Lemma closed_msubst : forall G e t ss,
  has_type G e t -> inst G ss -> closed (msubst ss e).
Proof.
  intros G e t ss Ht [Hc Hg] z Hz.
  destruct (fv_msubst e ss z Hc Hz) as [Hz' Hn].
  destruct (typing_fv _ _ _ z Ht Hz') as [tz Hlz].
  destruct (Hg _ _ Hlz) as [vz [Hlv _]]. congruence.
Qed.

Ltac finish_eval ss Hinst :=
  inversion 1; subst;
  try match goal with H : value _ |- _ => solve [inversion H] end;
  use_ih ss Hinst;
  try match goal with
  | HV : closed (tabs _ _ _) /\ _ |- _ =>
      destruct HV as [_ [x' [e' [Heq Hf]]]]; injection Heq; intros; subst; eauto
  end;
  try solve [ contradiction | assumption | simpl; eauto | match goal with |- V (TQ _ ?b) _ => quantity b end ].
Lemma fundamental : 
  forall G e t, has_type G e t -> sc e -> forall ss, inst G ss -> E t (msubst ss e).
Proof.
  unfold E. intros G e t Ht.
  induction Ht; intros Hsc ss Hinst w Hev; simpl in Hsc, Hev; try contradiction; 
  (* All other cases: T_App, T_Fun, T_Num..T_Conv, T_ToHour..T_TotalOfHours *)
  try solve  [revert Hev; finish_eval ss Hinst].
  - (* T_Var *)
    destruct Hinst as [_ Hg], (Hg x t H) as [v [Hl Hv]].
    rewrite Hl in Hev. apply eval_value in Hev; [subst; exact Hv | exact (V_value _ _ Hv)].
  - (* T_Fun *)
    apply eval_value in Hev; [subst | constructor]. simpl. split.
    + exact (closed_msubst _ (tabs x t1 e) _ ss (T_Fun _ _ _ _ _ Ht) Hinst).
    + exists x, (msubst (drop x ss) e). split; [reflexivity |].
      intros v' Hv' w' Hw'.
      rewrite subst_msubst in Hw' by (destruct Hinst; auto using closed_env_drop, lookup_drop_eq).
      eauto using inst_extend.
Qed.

(* Theorem 1 : No gas day, no conversion *)
Theorem no_day_no_conversion : forall f u n v,
  has_type [] f (TArrow (TQ u PerDay) (TQ u PerHour)) ->
  sc f ->
  tapp f (tq u PerDay n) -->* v -> value v ->
  exists m, v = tq u PerHour m /\ m == 0.
Proof.
  intros f u n v Ht Hsc Hm Hv.
  (* By Lemma 4 with the empty γ, f is a good term *)
  assert (Hf : E (TArrow (TQ u PerDay) (TQ u PerHour)) f).
  { rewrite <- (msubst_nil f). apply (fundamental [] f _ Ht Hsc []).
    split; [intros x w Hx; discriminate Hx | intros x t Hx; discriminate Hx]. }
  apply multi_eval in Hm; [| exact Hv].
  inversion Hm; subst; 
  try (match goal with H : value (tapp _ _) |- _ => solve [inversion H] end).
  match goal with
  | H1 : eval f (tabs _ _ _), H2 : eval (tq u PerDay n) _, H3 : eval (subst _ _ _) v |- _ =>
      destruct (Hf _ H1) as [_ [x' [e' [Heq Hgood]]]]; injection Heq; intros; subst;
      apply eval_value in H2; [subst | constructor];
      assert (Hn : V (TQ u PerDay) (tq u PerDay n)) by (simpl; eauto);
      exact (Hgood _ Hn _ H3)
  end.
Qed.

End Semantics.


