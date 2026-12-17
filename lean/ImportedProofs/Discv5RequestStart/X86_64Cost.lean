import ImportedProofs.Discv5RequestStart.X86_64Permit
namespace Discv5.RequestStart.X86_64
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
set_option maxHeartbeats 500000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .clear xs ys => xs.length + ys.length
  | .node xs ys => xs.length + ys.length
  | .message xs ys => xs.length + ys.length
  | .send xs ys => xs.length + (ys.map SendMessage.X86_64.Event.steps).sum
  | .nonce xs ys => xs.length + ys.length

def Allowance (c : Driver l i a code initial) : RequestStart.Op → Nat → Prop
  | .body part, n => n = (localTrace initial l part).length
  | .clear _, n => n = (clearEvents initial.rip (l.sp+8#64)).length + 157
  | .node _, n => n = (nodeEvents initial.rip (l.sp+8#64)).length + 108
  | .message _, n => n = (messageEvents initial.rip (l.sp+8#64)).length + 1750
  | .send j, n => ∃ s, Pinned l a code initial j.val (sitePC initial.rip 52) s ∧
      SendMessage.X86_64.Interface (c j) (sendCall initial.rip s) ∧
      n = (sendEvents initial.rip (l.sp+8#64)).length +
        SendMessage.X86_64.instructionBound (c j) (sendCall initial.rip s)
  | .nonce _, n => n = (nonceEvents initial.rip (l.sp+8#64)).length + 16

def Budget (c : Driver l i a code initial) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance c) (script l (byteView initial.mem)) ks ∧ total ≤ ks.sum

theorem bounds (o : Start l i a code initial) {xs es} (run : Chain (Audit auth c) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance c) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace initial l part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @clear _ u _ j ys _ argEq en run _ =>
      subst u
      have bound := ((X86_64.discv5_zero.equal.termination _ _ en).2 _ _ run.1).2
      exact ⟨((clearEvents initial.rip (l.sp+8#64)).length + 157) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @node _ u _ j ys h argEq en run _ =>
      subst u
      have len := ((X86_64.discv5_copy.equal.termination _ _ en).2.1 _ _ run).2
      rw [(node_args initial.rip (h.holds o) h.peer).length] at len
      have bound := len.le
      exact ⟨((nodeEvents initial.rip (l.sp+8#64)).length + 108) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @message _ u _ j ys _ _ argEq en run _ =>
      subst u
      have bound := (message_total en).2 _ _ run
      exact ⟨((messageEvents initial.rip (l.sp+8#64)).length + 1750) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @send _ u _ j ys h argEq en run _ _ _ _ _ =>
      subst u
      have bound := (send_total en).2 _ _ run
      exact ⟨((sendEvents initial.rip (l.sp+8#64)).length + SendMessage.X86_64.instructionBound (c j) (sendCall initial.rip _)) :: ks,
        .cons ⟨_,h,en,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @nonce _ u _ j ys h src argEq en run _ =>
      subst u
      have len := ((X86_64.discv5_copy.equal.termination _ _ en).2.1 _ _ run).2
      rw [(nonce_args initial.rip (h.holds o) src).length] at len
      have bound := len.le
      exact ⟨((nonceEvents initial.rip (l.sp+8#64)).length + 16) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry auth c) {es} (run : Execution c es t) :
    es.length ≤ 71 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (steps l (byteView initial.mem)),bounds h.origin (h.complete.2 _ _ run).1⟩


end Discv5.RequestStart.X86_64
