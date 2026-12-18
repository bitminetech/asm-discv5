import ImportedProofs.Discv5OnMessagePacket.RISCV64Compare

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)


variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {k : Nat} {e f : Event}

def MintPair (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (s s' t t' : Machine)
    (xs ys : List instruction) : Prop :=
  (∃ obs, ChallengeNew.RISCV64.Observed (layout := c.mintLayout) (ordinary := c.mintRAM)
    (fun _ => none) p c.mintCopy c.mintStore linked (c.mintCPU s) s t xs obs ∧
    ChallengeNew.RISCV64.Observed (layout := c'.mintLayout) (ordinary := c'.mintRAM)
      (fun _ => none) p c'.mintCopy c'.mintStore linked (c'.mintCPU s') s' t' ys obs ∧
    xs.length = ys.length ∧
    ∀ obs', ChallengeNew.RISCV64.Observed (layout := c.mintLayout) (ordinary := c.mintRAM)
      (fun _ => none) p c.mintCopy c.mintStore linked (c.mintCPU s) s t xs obs' →
      ∀ value, ChallengeNew.RISCV64.Observed (layout := c'.mintLayout) (ordinary := c'.mintRAM)
        (fun _ => none) p c'.mintCopy c'.mintStore linked (c'.mintCPU s') s' t' ys value →
        obs' = value) ∧
  (ChallengeNew.SameDisclosedFields (ChallengeNew.RISCV64.input p s) (ChallengeNew.RISCV64.input p s') →
    ChallengeNew.RISCV64.Disclosed p s s' t t')

theorem mint_pair {xs ys} (same : Comparable c c' i j) (seen : Both c c' i j (.create k) s s')
    (left : Audit c i (.create k) s (.create xs) t)
    (right : Audit c' j (.create k) s' (.create ys) t') :
    MintPair c c' s s' t t' xs ys := by
  cases left with
  | create entry path _ _ =>
  cases right with
  | create entry' path' _ _ =>
    have pub := same.create _ _ _ seen
    have link := same.deployment
    rw [← link.mintLayout,← link.mintRAM,← link.mintCopy,← link.mintStore] at entry'
    rw [← link.mintLayout,← link.mintRAM] at path'
    obtain ⟨u,first⟩ := path.observed entry
    obtain ⟨v,second⟩ := path'.observed entry'
    have traces := RISCV64.discv5_challenge_new.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      entry entry' pub first second
    unfold MintPair
    rw [← link.mintLayout,← link.mintRAM,← link.mintCopy,← link.mintStore]
    refine ⟨⟨u,first,traces.1.symm ▸ second,traces.2,?_⟩,?_⟩
    · intro obs alt value other
      exact (RISCV64.discv5_challenge_new.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        entry entry' pub alt other).1
    · intro fields
      exact RISCV64.discv5_challenge_new.equal.disclosure.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        entry entry' fields path path'

def SendPair (c : Driver p linked l code d b initial) (c' : Driver p linked l code d' b' other)
    (i j : Input) (k : Nat) (issue : Bool) (s s' t t' : Machine)
    (xs ys : SendWhoareyou.RISCV64.Observation) : Prop :=
  xs = ys ∧
  SendWhoareyou.RISCV64.QueueResult c.sender.place (c.sendCPU s) i.capacity (outgoing i k issue) t ∧
  SendWhoareyou.RISCV64.QueueResult c'.sender.place (c'.sendCPU s') j.capacity (outgoing j k issue) t'

theorem send_pair {xs ys issue} (_a : Boundary c i) (_b : Boundary c' j)
    (same : Comparable c c' i j) (seen : Both c c' i j (.send k issue) s s')
    (left : Audit c i (.send k issue) s (.send xs) t)
    (right : Audit c' j (.send k issue) s' (.send ys) t') :
    SendPair c c' i j k issue s s' t t' xs ys := by
  cases left with
  | send entry path _ _ =>
  cases right with
  | send entry' path' _ _ =>
    have pub := same.send _ _ _ _ seen
    have link := same.deployment
    have first := RISCV64.discv5_send_whoareyou.equal.disclosure _ _ _ _ _ _ _ _ entry path
    have second := RISCV64.discv5_send_whoareyou.equal.disclosure _ _ _ _ _ _ _ _ entry' path'
    refine ⟨?_,first.1,second.1⟩
    rw [← link.sender,← same.visible.capacity] at entry' path'
    exact RISCV64.discv5_send_whoareyou.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _ _ _ _
      entry entry' pub path path'

end Discv5.OnMessagePacket.RISCV64
