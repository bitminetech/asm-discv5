import ImportedProofs.Discv5RequestDispatch.X86_64Shape
import ImportedProofs.Discv5RequestsResend.X86_64Comparable
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 530000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

variable {i' : Input} {other s' t' : Cpu} {auth' : MsgFinish.X86_64.Authority}
variable {d : Driver l i' a code other}

theorem match_node {e e' : Event} (same : Comparable c d)
    (o : Start l i a code initial) (o' : Start l i' a code other)
    (left : Audit auth c (.node j) s e t) (right : Audit auth' d (.node j) s' e' t') :
    e = e' := by
  cases left with
  | node h eq en run _ =>
    cases right with
    | node h' eq' en' run' _ =>
      subst_vars
      have a1 := node_args initial.rip (h.holds o) h.peer
      have a2 := node_args other.rip (h'.holds o') h'.peer
      have linkEq := run.2.symm.trans (node_return en run).1.pc
      have linkEq' := run'.2.symm.trans (node_return en' run').1.pc
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 20) same.start).trans linkEq'.symm)
      have pub : Requirements.ByteEqual.X86_64.PublicEq (nodeCall initial.rip s) (nodeCall other.rip s') := by
        refine ⟨(congrArg (fun base => childPC base .equalBytes) same.start),a1.first.trans a2.first.symm,a1.second.trans a2.second.symm,a1.size.trans a2.size.symm,a1.sp.trans a2.sp.symm,equal⟩
      have eqTrace := (X86_64.discv5_equal.equal.publicTrace _ _ _ _ _ _ _ _ en en' pub run run').1
      rw [eqTrace,same.start]

theorem match_endpoint {e e' : Event} (same : Comparable c d)
    (o : Start l i a code initial) (o' : Start l i' a code other)
    (left : Audit auth c (.endpoint j) s e t) (right : Audit auth' d (.endpoint j) s' e' t') :
    e = e' := by
  cases left with
  | endpoint h eq en run _ =>
    cases right with
    | endpoint h' eq' en' run' _ =>
      subst_vars
      have a1 := endpoint_args initial.rip (h.holds o) h.peer
      have a2 := endpoint_args other.rip (h'.holds o') h'.peer
      have linkEq := run.2.symm.trans (endpoint_return en run).1.pc
      have linkEq' := run'.2.symm.trans (endpoint_return en' run').1.pc
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 26) same.start).trans linkEq'.symm)
      have pub : Requirements.ByteEqual.X86_64.PublicEq (endpointCall initial.rip s) (endpointCall other.rip s') := by
        refine ⟨(congrArg (fun base => childPC base .equalBytes) same.start),a1.first.trans a2.first.symm,a1.second.trans a2.second.symm,a1.size.trans a2.size.symm,a1.sp.trans a2.sp.symm,equal⟩
      have eqTrace := (X86_64.discv5_equal.equal.publicTrace _ _ _ _ _ _ _ _ en en' pub run run').1
      rw [eqTrace,same.start]

theorem match_message {e e' : Event} (same : Comparable c d)
    (o : Start l i a code initial) (o' : Start l i' a code other)
    (mem : (.message j) ∈ (script l (byteView initial.mem) a))
    (left : Audit auth c (.message j) s e t) (right : Audit auth' d (.message j) s' e' t') :
    e = e' := by
  cases left with
  | message h data eq en run _ =>
    cases right with
    | message h' data' eq' en' run' _ =>
      subst_vars
      have a1 := message_args initial.rip (h.holds o).select data
      have a2 := message_args other.rip (h'.holds o').select data'
      have linkEq := run.2.1.symm.trans (message_return en run).pc
      have linkEq' := run'.2.1.symm.trans (message_return en' run').pc
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 31) same.start).trans linkEq'.symm)
      obtain ⟨kind,seq,dist⟩ := same.encoding j mem
      have eqTrace := message_shape kind seq dist a1 a2 data.value data'.value
        (congrArg (fun base => childPC base .message) same.start) equal en en' run run'
      rw [eqTrace,same.start]

theorem match_nonce {e e' : Event} (same : Comparable c d)
    (o : Start l i a code initial) (o' : Start l i' a code other)
    (left : Audit auth c (.nonce j) s e t) (right : Audit auth' d (.nonce j) s' e' t') :
    e = e' := by
  cases left with
  | nonce h src eq en run _ =>
    cases right with
    | nonce h' src' eq' en' run' _ =>
      subst_vars
      have a1 := nonce_args initial.rip (h.holds o) src
      have a2 := nonce_args other.rip (h'.holds o') src'
      have linkEq := run.2.symm.trans (nonce_return en run).pc
      have linkEq' := run'.2.symm.trans (nonce_return en' run').pc
      have equal := linkEq.trans ((congrArg (fun base => sitePC base 39) same.start).trans linkEq'.symm)
      have pub : Copy.X86_64.PublicEq (nonceCall initial.rip s) (nonceCall other.rip s') := by
        refine ⟨(congrArg (fun base => childPC base .copy) same.start),a1.ptr.trans a2.ptr.symm,a1.src.trans a2.src.symm,
          rfl,a1.sp.trans a2.sp.symm,equal⟩
      have eqTrace := (X86_64.discv5_copy.equal.publicTrace _ _ _ _ _ _ _ _ en en' pub run run').1
      rw [eqTrace,same.start]


end Discv5.RequestsResend.X86_64
