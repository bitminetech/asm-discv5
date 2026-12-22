import ImportedProofs.Discv5SendMessage.ARM64ImageFrame
import ImportedProofs.Discv5Reply.Permissions
import ImportedProofs.Discv5RequestsResend.ARM64Child
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open Reply (Compatible privateByte)
open SendMessage (Covers Every)

theorem ResultState.text (h : ResultState l i a code initial t)
    (_o : Start l i a code initial) :
    ∀ q, code q → t.mem.read8 q = initial.mem.read8 q := by
  exact h.effect.scan.text

theorem Audit.permission {op e} (o : Start l i a code initial) (run : Audit c op s e t)
    (q : Address) (hit : code q) : t.mem.perm q = s.mem.perm q := by
  cases run with
  | body _ perm => exact perm q
  | node _ arg en run _ =>
    subst_vars
    rw [(node_return en run).2]
    rfl
  | endpoint _ arg en run _ =>
    subst_vars
    rw [(endpoint_return en run).2]
    rfl
  | @message s u t j ys h data arg en run _ =>
    subst u
    have g : Space (selectSlot l j) i code :=
      {o.space with valid := selected_valid o.space.valid j}
    have args := message_args initial.pc (h.holds o).select data
    have safe := _root_.ARM64.discv5_request_message.equal.memorySafety _ _ _ en run
    have away : ¬RequestMessage.ARM64.owned (messageCall initial.pc s) q := by
      intro owned
      apply (g.text q hit).2
      apply g.inside
      have allowed := g.writes (q := q) args.room
      rw [← args.output_shape] at allowed
      rcases owned with st|nest|tmp|out
      · exact allowed _ (by simp) st
      · exact allowed _ (by simp) nest
      · exact allowed _ (by simp) tmp
      · exact allowed _ (by simp) out
    unfold Memory.perm
    rw [safe.2.1 q away]
    rfl
  | send _ arg en run _ _ _ _ _ =>
    subst_vars
    exact SendMessage.ARM64.code_permissions en.call run q (.inl hit)
  | @nonce s u t j ys h ptr arg en run _ =>
    subst u
    have args := nonce_args initial.pc (h.holds o) ptr
    have safe := _root_.ARM64.discv5_copy.equal.memorySafety _ _ _ en run
    have free : t.mem.cells q = (nonceCall initial.pc s).mem.cells q := by
      apply safe.2.1
      rw [args.ptr,args.length]
      intro within
      have dst := (nonce_transfer o.space j).output
      exact (o.space.text q hit).2 (.inr (.inl (dst.2 q
        (MsgFinish.ARM64.within_implies_contains (region := ⟨(record l j.val).base+112,12⟩)
          dst.1 within))))
    unfold Memory.perm
    rw [free]
    rfl

theorem Boundary.permissions (g : Boundary c) {es} (run : Execution c es t)
    (q : Address) (hit : code q) : t.mem.perm q = initial.mem.perm q := by
  suffices aux : ∀ {ops s t es}, Chain (Audit c) ops s es t → t.mem.perm q = s.mem.perm q from
    aux (g.env.complete.2 _ _ run).1
  intro ops s t es chain
  induction chain with
  | nil => rfl
  | cons first _ ih => exact ih.trans (first.permission g.env.origin q hit)

structure Protected (c : Driver l i a code initial) (es : List Event) (v : State) : Prop where
  audited : Chain (Audit c) (script l initial.mem a) initial es v
  localOps : Every (Authorized l (callerCode initial).Contains) (locals es)
  mapped : ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => initial.mem.canExec q 1 = true) ∧
      Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write
  calls : Chain (ChildSafety c) (script l initial.mem a) initial es v
  depth : l.depth + (upper l).bytes = 4176
  extent : l.stack.bytes + (upper l).bytes = 4176

theorem protection (g : Boundary c) {es} (run : Execution c es t) :
    Protected c es t := by
  have chain := (g.env.complete.2 _ _ run).1
  refine ⟨chain,local_safe g.env run,local_mapped g run,
    chain.map (fun _ _ _ _ h => children h),?_,?_⟩
  · rw [Layout.depth_exact,Reply.upper,g.env.origin.arch]
    rfl
  · rw [Layout.stack,Layout.depth_exact,Reply.upper,Layout.linkBytes,g.env.origin.arch]
    rfl

structure RaceFree (c : Driver l i a code initial) (es : List Event) (v : State) : Prop where
  text : ∀ q, code q → v.mem.read8 q = initial.mem.read8 q
  protectedOps : Protected c es v
  isolated : ∀ read write, Compatible l code read write →
    (∀ q, code q → ¬ write q) ∧
    (∀ q, privateByte l q → ¬ read q ∧ ¬ write q) ∧
    ∀ j, SendMessage.Compatible (selectSlot l j) (Reply.loan l code) read write
  localOps : ∀ read write, Compatible l code read write →
    ∀ op ∈ locals es, SendMessage.ARM64.Fetches op (fun q => ¬ write q) ∧
      Covers (fun q => ¬ write q) op.read ∧ Covers (fun q => ¬read q ∧ ¬write q) op.write

theorem race_free (g : Boundary c) {es} (run : Execution c es t) :
    RaceFree c es t := by
  refine ⟨(g.env.complete.2 _ _ run).2.text g.env.origin,protection g run,
    fun _ _ peer => ⟨peer.shared,peer.separate,?_⟩,fun _ _ => local_private g run⟩
  exact fun _ => ⟨peer.child.shared,peer.child.exclusive⟩


end Discv5.RequestsResend.ARM64
