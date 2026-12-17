import ImportedProofs.Discv5RequestDispatch.ARM64Shape
import ImportedProofs.Discv5RequestsResend.ARM64Comparable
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
set_option maxHeartbeats 530000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

variable {i' : Input} {other s' t' : State}
variable {d : Driver l i' a code other}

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
      have linkEq := run.2.symm.trans (node_return en run).1.pc
      have linkEq' := run'.2.symm.trans (node_return en' run').1.pc
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 25) same.start).trans linkEq'.symm)
      have pub : Requirements.ByteEqual.ARM64.PublicEq (nodeCall initial.pc s) (nodeCall other.pc s') := by
        refine ⟨(congrArg (fun base => childPC base .equalBytes) same.start),a1.first.trans a2.first.symm,a1.second.trans a2.second.symm,a1.size.trans a2.size.symm,equal⟩
      have eqTrace := (ARM64.discv5_equal.equal.publicTrace _ _ _ _ _ _ en en' pub run run')
      rw [eqTrace,same.start]

theorem match_endpoint {e e' : Event} (same : Comparable c d)
    (o : Start l i a code initial) (o' : Start l i' a code other)
    (left : Audit c (.endpoint j) s e t) (right : Audit d (.endpoint j) s' e' t') :
    e = e' := by
  cases left with
  | endpoint h eq en run _ =>
    cases right with
    | endpoint h' eq' en' run' _ =>
      subst_vars
      have a1 := endpoint_args initial.pc (h.holds o) h.peer
      have a2 := endpoint_args other.pc (h'.holds o') h'.peer
      have linkEq := run.2.symm.trans (endpoint_return en run).1.pc
      have linkEq' := run'.2.symm.trans (endpoint_return en' run').1.pc
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 30) same.start).trans linkEq'.symm)
      have pub : Requirements.ByteEqual.ARM64.PublicEq (endpointCall initial.pc s) (endpointCall other.pc s') := by
        refine ⟨(congrArg (fun base => childPC base .equalBytes) same.start),a1.first.trans a2.first.symm,a1.second.trans a2.second.symm,a1.size.trans a2.size.symm,equal⟩
      have eqTrace := (ARM64.discv5_equal.equal.publicTrace _ _ _ _ _ _ en en' pub run run')
      rw [eqTrace,same.start]

theorem match_message {e e' : Event} (same : Comparable c d)
    (o : Start l i a code initial) (o' : Start l i' a code other)
    (mem : (.message j) ∈ (script l initial.mem a))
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
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 34) same.start).trans linkEq'.symm)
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
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 42) same.start).trans linkEq'.symm)
      have pub : Copy.ARM64.PublicEq (nonceCall initial.pc s) (nonceCall other.pc s') := by
        refine ⟨(congrArg (fun base => childPC base .copy) same.start),a1.ptr.trans a2.ptr.symm,a1.src.trans a2.src.symm,
          a1.length.trans a2.length.symm,a1.sp.trans a2.sp.symm,equal⟩
      have eqTrace := (ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ en en' pub run run').1
      rw [eqTrace,same.start]


end Discv5.RequestsResend.ARM64
