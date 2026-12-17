import ImportedProofs.Discv5RequestDispatch.RISCV64Shape
import ImportedProofs.Discv5RequestsResend.RISCV64Comparable
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 530000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

variable {i' : Input} {other s' t' : Machine}
variable {d : Driver p base l i' a code other}

theorem match_node {e e' : Event} (_same : Comparable c d)
    (o : Start p base l i a code initial) (o' : Start p base l i' a code other)
    (left : Audit c (.node j) s e t) (right : Audit d (.node j) s' e' t') :
    e = e' := by
  cases left with
  | node h eq en run _ =>
    cases right with
    | node h' eq' en' run' _ =>
      subst_vars
      have a1 := node_args base (h.holds o) a
      have a2 := node_args base (h'.holds o') a
      have linkEq := Option.some.inj ((run.2.symm.trans ((node_return en run).1.pc)).trans ((run'.2.symm.trans ((node_return en' run').1.pc)).symm))
      have pub : Requirements.ByteEqual.RISCV64.PublicEq (nodeCall s base (record l j.val).base (record l a.val).base) (nodeCall s' base (record l j.val).base (record l a.val).base) := by
        refine ⟨?_,a1.first.trans a2.first.symm,a1.second.trans a2.second.symm,a1.size.trans a2.size.symm,linkEq⟩
        exact Option.some.inj (a1.pc.symm.trans ((read_put _ _ _).trans ((read_put _ _ _).symm.trans a2.pc)))
      have eqTrace := (RISCV64.discv5_equal.equal.publicTrace _ _ _ _ _ _ _ _ en en' pub run run')
      rw [eqTrace]

theorem match_endpoint {e e' : Event} (_same : Comparable c d)
    (o : Start p base l i a code initial) (o' : Start p base l i' a code other)
    (left : Audit c (.endpoint j) s e t) (right : Audit d (.endpoint j) s' e' t') :
    e = e' := by
  cases left with
  | endpoint h eq en run _ =>
    cases right with
    | endpoint h' eq' en' run' _ =>
      subst_vars
      have a1 := endpoint_args base (h.holds o) a
      have a2 := endpoint_args base (h'.holds o') a
      have linkEq := Option.some.inj ((run.2.symm.trans ((endpoint_return en run).1.pc)).trans ((run'.2.symm.trans ((endpoint_return en' run').1.pc)).symm))
      have pub : Requirements.ByteEqual.RISCV64.PublicEq (endpointCall s base (record l j.val).base (record l a.val).base) (endpointCall s' base (record l j.val).base (record l a.val).base) := by
        refine ⟨?_,a1.first.trans a2.first.symm,a1.second.trans a2.second.symm,a1.size.trans a2.size.symm,linkEq⟩
        exact Option.some.inj (a1.pc.symm.trans ((read_put _ _ _).trans ((read_put _ _ _).symm.trans a2.pc)))
      have eqTrace := (RISCV64.discv5_equal.equal.publicTrace _ _ _ _ _ _ _ _ en en' pub run run')
      rw [eqTrace]

theorem match_message {e e' : Event} (same : Comparable c d)
    (o : Start p base l i a code initial) (o' : Start p base l i' a code other)
    (mem : (.message j) ∈ (script l (ramView p initial) a))
    (left : Audit c (.message j) s e t) (right : Audit d (.message j) s' e' t') :
    e = e' := by
  cases left with
  | message h data eq en run _ =>
    cases right with
    | message h' data' eq' en' run' _ =>
      subst_vars
      have a1 := message_args p base (h.holds o).select data
      have a2 := message_args p base (h'.holds o').select data'
      have linkEq := Option.some.inj ((run.2.symm.trans ((message_return en run).pc)).trans ((run'.2.symm.trans ((message_return en' run').pc)).symm))
      obtain ⟨kind,seq,dist⟩ := same.encoding j mem
      have eqTrace := message_shape kind seq dist a1 a2 data.value data'.value
        linkEq en en' run run'
      rw [eqTrace]

theorem match_nonce {e e' : Event} (_same : Comparable c d)
    (o : Start p base l i a code initial) (o' : Start p base l i' a code other)
    (left : Audit c (.nonce j) s e t) (right : Audit d (.nonce j) s' e' t') :
    e = e' := by
  cases left with
  | nonce h _ eq en run _ =>
    cases right with
    | nonce h' _ eq' en' run' _ =>
      subst_vars
      have a1 := nonce_args base (h.holds o)
      have a2 := nonce_args base (h'.holds o')
      have linkEq := Option.some.inj ((run.returns.symm.trans ((nonce_return en run).pc)).trans ((run'.returns.symm.trans ((nonce_return en' run').pc)).symm))
      have pub : Copy.RISCV64.SamePublic (nonceCall s base l.nonce.base (record l j.val).base) (nonceCall s' base l.nonce.base (record l j.val).base) := by
        refine ⟨a1.ptr.trans a2.ptr.symm,a1.src.trans a2.src.symm,
          a1.length.trans a2.length.symm,a1.known.trans a2.known.symm,linkEq⟩
      have eqTrace := (RISCV64.discv5_copy.equal.publicTrace _ _ _ _ _ _ _ _ en en' pub run run').1
      rw [eqTrace]


end Discv5.RequestsResend.RISCV64
