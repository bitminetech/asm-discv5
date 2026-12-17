import ImportedProofs.Discv5RequestsResend.RISCV64Permit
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
set_option maxHeartbeats 500000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

def Event.steps : Event → Nat
  | .body xs => xs.length
  | .node xs ys => xs.length + ys.length
  | .endpoint xs ys => xs.length + ys.length
  | .message xs ys => xs.length + ys.length
  | .send xs ys => xs.length + (ys.map SendMessage.RISCV64.Event.steps).sum
  | .nonce xs ys => xs.length + ys.length

def Allowance (c : Driver p base l i a code initial) : RequestsResend.Op → Nat → Prop
  | .body part, n => n = (localTrace base initial l part).length
  | .node _, n => n = (nodeEvents base).length + 292
  | .endpoint _, n => n = (endpointEvents base).length + 292
  | .message _, n => n = (messageEvents base).length + 9600
  | .send j, n => ∃ s, Pinned p base l a code initial j.val (sitePC base 38) s ∧
      SendMessage.RISCV64.Interface (c j) (sendCall s base l.scratch.base (record l j.val).base) ∧
      n = (sendEvents base).length +
        SendMessage.RISCV64.instructionBound (c j) (sendCall s base l.scratch.base (record l j.val).base)
  | .nonce _, n => n = (nonceEvents base).length + 86

def Budget (c : Driver p base l i a code initial) (total : Nat) :=
  ∃ ks, List.Forall₂ (Allowance c) (script l (ramView p initial) a) ks ∧ total ≤ ks.sum

theorem bounds (o : Start p base l i a code initial) {xs es} (run : Chain (Audit c) xs s es t) :
    ∃ ks, List.Forall₂ (Allowance c) xs ks ∧ (es.map Event.steps).sum ≤ ks.sum := by
  induction run with
  | nil => exact ⟨[],.nil,le_rfl⟩
  | cons one _ ih =>
    obtain ⟨ks,tail,le⟩ := ih
    cases one with
    | @body _ _ part _ =>
      exact ⟨(localTrace base initial l part).length :: ks,.cons rfl tail,Nat.add_le_add (le_refl _) le⟩
    | @node _ u _ j ys h argEq en run _ =>
      subst u
      have size := (node_args base (h.holds o) a).size
      have bound := (RISCV64.discv5_equal.equal.termination _ _ en).2 _ _ run.1
      rw [Requirements.ByteEqual.RISCV64.retirementBudget,size] at bound
      exact ⟨((nodeEvents base).length + 292) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @endpoint _ u _ j ys h argEq en run _ =>
      subst u
      have size := (endpoint_args base (h.holds o) a).size
      have bound := (RISCV64.discv5_equal.equal.termination _ _ en).2 _ _ run.1
      rw [Requirements.ByteEqual.RISCV64.retirementBudget,size] at bound
      exact ⟨((endpointEvents base).length + 292) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @message _ u _ j ys _ _ argEq en run _ =>
      subst u
      have bound := (message_total en).2 _ _ run
      exact ⟨((messageEvents base).length + 9600) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @send _ u _ j ys h argEq en run _ _ _ _ _ =>
      subst u
      have bound := (send_total en).2 _ _ run
      exact ⟨((sendEvents base).length + SendMessage.RISCV64.instructionBound (c j) (sendCall _ base l.scratch.base (record l j.val).base)) :: ks,
        .cons ⟨_,h,en,rfl⟩ tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩
    | @nonce _ u _ j ys h _ argEq en run _ =>
      subst u
      have len := (RISCV64.discv5_copy.equal.termination _ _ _ en).2.1 _ _ run
      rw [Copy.RISCV64.output,(nonce_args base (h.holds o)).length] at len
      have bound := len.le
      exact ⟨((nonceEvents base).length + 86) :: ks,
        .cons rfl tail,Nat.add_le_add (Nat.add_le_add (le_refl _) bound) le⟩

theorem Entry.bounded (h : Entry c) {es} (run : Execution c es t) :
    es.length ≤ 354 ∧ Budget c (es.map Event.steps).sum :=
  ⟨run.length.trans_le (steps l (ramView p initial) a),bounds h.origin (h.complete.2 _ _ run).1⟩


end Discv5.RequestsResend.RISCV64
