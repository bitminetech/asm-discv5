import ImportedProofs.Discv5RequestDispatch.ARM64Shape
import ImportedProofs.Discv5RequestStart.ARM64Comparable
namespace Discv5.RequestStart.ARM64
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
set_option maxHeartbeats 530000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

variable {i' : Input} {other s' t' : State}
variable {d : Driver l i' a code other}

theorem match_clear {e e' : Event} (same : Comparable c d)
    (o : Start l i a code initial) (o' : Start l i' a code other)
    (left : Audit c (.clear j) s e t) (right : Audit d (.clear j) s' e' t') :
    e = e' := by
  cases left with
  | clear h eq en run _ =>
    cases right with
    | clear h' eq' en' run' _ =>
      subst_vars
      have a1 := clear_dest initial.pc (h.holds o)
      have a2 := clear_dest other.pc (h'.holds o')
      have linkEq := run.2.1.symm.trans (clear_return en run).pc
      have linkEq' := run'.2.1.symm.trans (clear_return en' run').pc
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 29) same.start).trans linkEq'.symm)
      have pub : Zero.ARM64.PublicEq (clearCall initial.pc s) (clearCall other.pc s') := by
        refine ⟨(congrArg (fun base => childPC base .zero) same.start),a1.trans a2.symm,rfl,h.sp.trans h'.sp.symm,equal⟩
      have eqTrace := (ARM64.discv5_zero.equal.publicTrace _ _ _ _ _ _ en en' pub run run')
      rw [eqTrace,same.start]

theorem match_node {e e' : Event} (same : Comparable c d)
    (o : Start l i a code initial) (o' : Start l i' a code other)
    (left : Audit c (.node j) s e t) (right : Audit d (.node j) s' e' t') :
    e = e' := by
  cases left with
  | node h eq en run _ =>
    cases right with
    | node h' eq' en' run' _ =>
      subst_vars
      have a1 := node_args initial.pc (h.holds o) h.peer
      have a2 := node_args other.pc (h'.holds o') h'.peer
      have linkEq := run.2.1.symm.trans (node_return en run).pc
      have linkEq' := run'.2.1.symm.trans (node_return en' run').pc
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 33) same.start).trans linkEq'.symm)
      have pub : Copy.ARM64.PublicEq (nodeCall initial.pc s) (nodeCall other.pc s') := by
        refine ⟨(congrArg (fun base => childPC base .copy) same.start),a1.ptr.trans a2.ptr.symm,a1.src.trans a2.src.symm,
          a1.length.trans a2.length.symm,a1.sp.trans a2.sp.symm,equal⟩
      have eqTrace := (ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ en en' pub run run').1
      rw [eqTrace,same.start]

theorem match_message {e e' : Event} (same : Comparable c d)
    (o : Start l i a code initial) (o' : Start l i' a code other)
    (mem : (.message j) ∈ (script l initial.mem))
    (left : Audit c (.message j) s e t) (right : Audit d (.message j) s' e' t') :
    e = e' := by
  cases left with
  | message h data eq en run _ =>
    cases right with
    | message h' data' eq' en' run' _ =>
      subst_vars
      have a1 := message_args initial.pc (h.holds o).select data
      have a2 := message_args other.pc (h'.holds o').select data'
      have linkEq := run.2.1.symm.trans (message_return en run).pc
      have linkEq' := run'.2.1.symm.trans (message_return en' run').pc
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 55) same.start).trans linkEq'.symm)
      obtain ⟨kind,seq,dist⟩ := same.encoding j mem
      have eqTrace := message_shape kind seq dist a1 a2 data.value data'.value
        (congrArg (fun base => childPC base .message) same.start) equal en en' run run'
      rw [eqTrace,same.start]

theorem match_nonce {e e' : Event} (same : Comparable c d)
    (o : Start l i a code initial) (o' : Start l i' a code other)
    (left : Audit c (.nonce j) s e t) (right : Audit d (.nonce j) s' e' t') :
    e = e' := by
  cases left with
  | nonce h src eq en run _ =>
    cases right with
    | nonce h' src' eq' en' run' _ =>
      subst_vars
      have a1 := nonce_args initial.pc (h.holds o) src
      have a2 := nonce_args other.pc (h'.holds o') src'
      have linkEq := run.2.1.symm.trans (nonce_return en run).pc
      have linkEq' := run'.2.1.symm.trans (nonce_return en' run').pc
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 63) same.start).trans linkEq'.symm)
      have pub : Copy.ARM64.PublicEq (nonceCall initial.pc s) (nonceCall other.pc s') := by
        refine ⟨(congrArg (fun base => childPC base .copy) same.start),a1.ptr.trans a2.ptr.symm,a1.src.trans a2.src.symm,
          a1.length.trans a2.length.symm,a1.sp.trans a2.sp.symm,equal⟩
      have eqTrace := (ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ en en' pub run run').1
      rw [eqTrace,same.start]


end Discv5.RequestStart.ARM64
