import ImportedProofs.Secp256k1Sign.RecordChangeFailureRISCV64

namespace Discv5.RecordChange.RISCV64.Recovery

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Baseline (Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild (stateAt)

open Discv5.Bucket.RISCV64 (view)

structure Fallback (layout : TranslatedMemory) (c : Placement) (s : CPU) (m : RegisterMachine)
    (live keep : Addr → Prop) : Prop where
  restore : Loan layout c s m
  journal : covers keep (tmpPtr s) 1544
  span : covers live (copyPC s) imageBytes.length
  seen : ∀ q, keep q → layout.observed q
  off : ∀ q, keep q → ∀ j : Fin 8, q ≠ rootPtr s + 104 + BitVec.ofNat 64 j.val

structure RestoreTransit (layout : TranslatedMemory) (c : Placement) (s v : CPU)
    (out call : RegisterMachine) (ep : Bool) (live : Addr → Prop) : Prop where
  returned : VirtualState layout out v
  frame : Retained live (virtualMemory c out) (virtualMemory c call)
  mapped : VirtualState layout call (toRestore s.pc (afterSetter ep v))
  ram : LinuxBoundary c call (codeRegion (copyPC s)) (dstLoan s) (srcLoan s)

variable {layout otherLayout : TranslatedMemory} {p : Bucket.RISCV64.Placement} {c : Placement}
    {s t u v : CPU} {m n k d l w out call : RegisterMachine} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {live keep more nextKeep : Addr → Prop} {e : EntrySet.Entry}
    {snapshot : List Copy.RISCV64.Access}

theorem Fallback.establish {ep : Bool}
    (a : Fallback layout c s m live keep)
    (same : p.physical = c.physical)
    (prior : Retained live (view p m).byteAt (view p out).byteAt)
    (prog : Progress s.pc ep t v x req sk (stateAt s.mem (rootPtr s)) (window t.mem.read8 (tmpPtr s)))
    (start : AfterSave s t x req sk)
    (frame : Retained keep t.mem.read8 v.mem.read8)
    (transit : RestoreTransit layout c s v out call ep live)
    (bad : full x req.writes = true) :
    Failed s (afterSetter ep v) x req sk ∧ Grant layout c s.pc (afterSetter ep v) call := by
  have failure := failed_setter prog start frame a.journal a.off bad
  refine ⟨failure,failure.grant a.restore ?_ a.span transit.mapped transit.ram⟩
  refine Retained.trans ?_ transit.frame
  intro q hq
  have eq := prior q hq
  simp only [view,same] at eq
  exact eq

structure EntryFallback (layout : TranslatedMemory) (p : Bucket.RISCV64.Placement) (c : Placement)
    (s : CPU) (m k : RegisterMachine) (x : Input) (e : EntrySet.Entry) (sk : Vector UInt8 32)
    (live keep : Addr → Prop) : Prop where
  openCall : EntryLoan layout p c s m x e sk live
  closeCall : Fallback layout c s m live keep
  apart : ∀ q, live q ∨ keep q → ¬EntrySet.RISCV64.OwnsWrite p k (p.physical q)

theorem EntryFallback.establish {rc tr}
    (a : EntryFallback layout p c s m k x e sk live keep)
    (save : Saved c s m n snapshot) (ahead : EntryTransit layout p s t n k live)
    (h : EntryRound p s t k out x e sk rc tr)
    (ret : RestoreTransit layout c s v out call false live)
    (bad : full x (Request.entry e).writes = true) :
    Failed s (afterSetter false v) x (.entry e) sk ∧ Grant layout c s.pc (afterSetter false v) call := by
  have prior := (a.openCall.start save ahead.mapped).2.trans ahead.frame
  have bytes := entry_retains h.entered.entry h.run
    (live := live) (fun q hq => a.apart q (.inl hq))
  have frame := h.frame a.openCall ahead.mapping ret.returned a.closeCall.seen
    (fun q hq => a.apart q (.inr hq))
  have prog := h.launch a.openCall ahead.mapping ret.returned
  exact a.closeCall.establish a.openCall.physical (prior.trans bytes) prog h.start frame ret bad

theorem entry_full {key alt : Fn} (used : Nat) (eq : SameCall s u)
    (a : EntryFallback layout p c s m k x e sk live keep)
    (b : EntryFallback otherLayout p c u d w x e other more nextKeep)
    (first : Saved c s m n snapshot) (second : Saved c u d l snapshot)
    (one : EntryTransit layout p s t n k live)
    (two : EntryTransit otherLayout p u v l w more)
    (bad : full x (Request.entry e).writes = true)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (altVal : alt.val = ofBytesBE other.toList) :
    ∃ out last rc tr,
      EntryRound p s t k out x e sk rc tr ∧
      EntryRound p u v w last x e other rc tr ∧
      tr.length ≤ 14504 ∧
      ∀ q z call1 call2,
        RestoreTransit layout c s q out call1 false live →
        RestoreTransit otherLayout c u z last call2 false more →
        Grant layout c s.pc (afterSetter false q) call1 ∧
        Grant otherLayout c u.pc (afterSetter false z) call2 ∧
        ∃ y finish restoredTrace,
          Restored c s.pc (afterSetter false q) call1 y restoredTrace ∧
          Restored c u.pc (afterSetter false z) call2 finish restoredTrace ∧
          Outcome x (.entry e) sk key (stateAt s.mem (rootPtr s)) (window (virtualMemory c y) (rootPtr s)) used none ∧
          Outcome x (.entry e) other alt (stateAt u.mem (rootPtr u)) (window (virtualMemory c finish) (rootPtr u)) used none := by
  obtain ⟨y,z,rc,tr,left,right,bound⟩ := entry_rounds eq a.openCall b.openCall first second one two
  refine ⟨y,z,rc,tr,left,right,bound,?_⟩
  intro q v' call1 call2 back ret
  obtain ⟨bad1,grant1⟩ := a.establish first one left back bad
  obtain ⟨bad2,grant2⟩ := b.establish second two right ret bad
  exact ⟨grant1,grant2,failed_pair used eq bad1 bad2 grant1 grant2 ordered val altVal⟩

structure EndpointFallback (layout : TranslatedMemory) (p : Bucket.RISCV64.Placement) (c : Placement)
    (s : CPU) (m k : RegisterMachine) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live keep : Addr → Prop) : Prop where
  openCall : EndpointLoan layout p c s m x req sk live
  closeCall : Fallback layout c s m live keep
  apart : ∀ q, live q ∨ keep q → ¬SetEndpoint.RISCV64.OwnsPhysical p k (p.physical q)

theorem EndpointFallback.establish {rc tr}
    (a : EndpointFallback layout p c s m k x req sk live keep)
    (save : Saved c s m n snapshot) (ahead : EndpointTransit layout p s t n k live)
    (h : EndpointRound p s t k out x req sk rc tr)
    (ret : RestoreTransit layout c s v out call true live)
    (bad : full x req.writes = true) :
    Failed s (afterSetter true v) x req sk ∧ Grant layout c s.pc (afterSetter true v) call := by
  have prior := (a.openCall.start save ahead.mapped).2.trans ahead.frame
  have bytes := endpoint_retains h.entered.entry h.run
    (live := live) (fun q hq => a.apart q (.inl hq))
  have frame := h.frame a.openCall ahead.mapping ret.returned a.closeCall.seen
    (fun q hq => a.apart q (.inr hq))
  have prog := h.launch a.openCall ahead.mapping ret.returned
  exact a.closeCall.establish a.openCall.physical (prior.trans bytes) prog h.start frame ret bad

theorem endpoint_full {key alt : Fn} (used : Nat) (eq : SameCall s u)
    (a : EndpointFallback layout p c s m k x req sk live keep)
    (b : EndpointFallback otherLayout p c u d w x req other more nextKeep)
    (first : Saved c s m n snapshot) (second : Saved c u d l snapshot)
    (one : EndpointTransit layout p s t n k live)
    (two : EndpointTransit otherLayout p u v l w more)
    (bad : full x req.writes = true)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (altVal : alt.val = ofBytesBE other.toList) :
    ∃ out last rc tr,
      EndpointRound p s t k out x req sk rc tr ∧
      EndpointRound p u v w last x req other rc tr ∧
      tr.length ≤ 29089 ∧
      ∀ q z call1 call2,
        RestoreTransit layout c s q out call1 true live →
        RestoreTransit otherLayout c u z last call2 true more →
        Grant layout c s.pc (afterSetter true q) call1 ∧
        Grant otherLayout c u.pc (afterSetter true z) call2 ∧
        ∃ y finish restoredTrace,
          Restored c s.pc (afterSetter true q) call1 y restoredTrace ∧
          Restored c u.pc (afterSetter true z) call2 finish restoredTrace ∧
          Outcome x req sk key (stateAt s.mem (rootPtr s)) (window (virtualMemory c y) (rootPtr s)) used none ∧
          Outcome x req other alt (stateAt u.mem (rootPtr u)) (window (virtualMemory c finish) (rootPtr u)) used none := by
  obtain ⟨y,z,rc,tr,left,right,bound⟩ := endpoint_rounds eq a.openCall b.openCall first second one two
  refine ⟨y,z,rc,tr,left,right,bound,?_⟩
  intro q v' call1 call2 back ret
  obtain ⟨bad1,grant1⟩ := a.establish first one left back bad
  obtain ⟨bad2,grant2⟩ := b.establish second two right ret bad
  exact ⟨grant1,grant2,failed_pair used eq bad1 bad2 grant1 grant2 ordered val altVal⟩

end Discv5.RecordChange.RISCV64.Recovery
