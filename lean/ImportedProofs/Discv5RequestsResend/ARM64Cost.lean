import ImportedProofs.Discv5RequestsResend.ARM64Permit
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
set_option maxHeartbeats 500000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .node xs ys => xs.length + ys.length
  | .endpoint xs ys => xs.length + ys.length
  | .message xs ys => xs.length + ys.length
  | .send xs ys => xs.length + (ys.map SendMessage.ARM64.Event.steps).sum
  | .nonce xs ys => xs.length + ys.length

def Allowance (c : Driver l i a code initial) : RequestsResend.Op → Nat → Prop
  | .body part, n => n = (localTrace initial l part).length
  | .node _, n => n = (nodeEvents initial.pc).length + 229
  | .endpoint _, n => n = (endpointEvents initial.pc).length + 229
  | .message _, n => n = (messageEvents initial.pc).length + 6800
  | .send j, n => ∃ s, Pinned l a code initial j.val (sitePC initial.pc 34) s ∧
      SendMessage.ARM64.Interface (c j) (sendCall initial.pc s) ∧
      n = (sendEvents initial.pc).length +
        SendMessage.ARM64.instructionBound (c j) (sendCall initial.pc s)
  | .nonce _, n => n = (nonceEvents initial.pc).length + 64

def Budget (c : Driver l i a code initial) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance c) (script l initial.mem a) ks ∧ total ≤ ks.sum

theorem bounds (o : Start l i a code initial) {xs es} (run : Chain (Audit c) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance c) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ _ =>
      exact ⟨(localTrace initial l part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @node _ u _ j ys h argEq en run _ =>
      subst u
      have size := (node_args initial.pc (h.holds o) h.peer).size
      obtain ⟨_,_,exampleRun,_,len⟩ := (ARM64.discv5_equal.equal.termination _ en).1
      have same := ARM64.discv5_equal.equal.publicTrace _ _ _ _ _ _ en en ⟨rfl,rfl,rfl,rfl,rfl⟩ run exampleRun
      have bound := ((congrArg List.length same).trans len).le
      rw [Requirements.ByteEqual.ARM64.retirementBudget,size] at bound
      exact ⟨((nodeEvents initial.pc).length + 229) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @endpoint _ u _ j ys h argEq en run _ =>
      subst u
      have size := (endpoint_args initial.pc (h.holds o) h.peer).size
      obtain ⟨_,_,exampleRun,_,len⟩ := (ARM64.discv5_equal.equal.termination _ en).1
      have same := ARM64.discv5_equal.equal.publicTrace _ _ _ _ _ _ en en ⟨rfl,rfl,rfl,rfl,rfl⟩ run exampleRun
      have bound := (same ▸ len : ys.length = _).le
      rw [Requirements.ByteEqual.ARM64.retirementBudget,size] at bound
      exact ⟨((endpointEvents initial.pc).length + 229) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @message _ u _ j ys _ _ argEq en run _ =>
      subst u
      have bound := (message_total en).2 _ _ run
      exact ⟨((messageEvents initial.pc).length + 6800) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @send _ u _ j ys h argEq en run _ _ _ _ _ =>
      subst u
      have bound := (send_total en).2 _ _ run
      exact ⟨((sendEvents initial.pc).length + SendMessage.ARM64.instructionBound (c j) (sendCall initial.pc _)) :: ks,
        .cons ⟨_,h,en,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @nonce _ u _ j ys h src argEq en run _ =>
      subst u
      obtain ⟨_,_,_,_,_,bound,unique,_⟩ := ARM64.discv5_copy.equal.termination _ en
      have eq := (unique _ _ run).2
      rw [← eq] at bound
      rw [(nonce_args initial.pc (h.holds o) src).length] at bound
      exact ⟨((nonceEvents initial.pc).length + 64) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 354 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (steps l initial.mem a),bounds h.origin (h.complete.2 _ _ run).1⟩


end Discv5.RequestsResend.ARM64
