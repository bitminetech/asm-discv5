import ImportedProofs.Secp256k1Sign.RecordChangeFailureX86_64

namespace Discv5.RecordChange.X86_64.Recovery

open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Copy.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] execute


open Crypto.Poly1305.X86_64 (move_effect)

open Crypto.X86_64 (byteView)
open Discv5.RecordBuild (stateAt)

structure Fallback (g : Grants) (s : Cpu) (live keep : Address → Prop) : Prop where
  restore : Loan g s
  retained : ∀ q, live q → keep q
  journal : covers keep (tmpPtr s) 1544
  span : covers live (copyPC s) Copy.Image.x86_64.length
  normal : canonical (s.rip + 96) = true
  target : canonical (s.rip + 132) = true
  build : canonical (s.rip - BitVec.ofNat 64 (distance .build)) = true
  push : ∀ q, keep q → 8 ≤ (q - (s.regs.rsp - 56 - 8)).toNat
  off : ∀ q, keep q → 8 ≤ (q - (rootPtr s + 104)).toNat

variable {s t u v : Cpu} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {e : EntrySet.Entry} {live keep more nextKeep : Address → Prop} {g k : Grants}

theorem Fallback.establish {ep : Bool}
    (a : Fallback g s live keep)
    (prior : Retained live s.mem.read t.mem.read)
    (frame : Retained keep t.mem.read v.mem.read)
    (prog : Progress s.rip ep t v x req sk (stateAt (byteView s.mem) (rootPtr s))
      (window t.mem.read (tmpPtr s)))
    (start : AfterSave s t x req sk)
    (dir : (afterSetter ep v).flags.df = false)
    (bad : full x req.writes = true) :
    Failed s (afterSetter ep v) x req sk ∧ Grant g s.rip (afterSetter ep v) := by
  have failure := failed_setter prog start frame a.journal a.off a.push dir bad
  refine ⟨failure,failure.grant a.restore ?_ a.span⟩
  rw [prog.2.1]
  exact prior.trans (frame.restrict a.retained)

structure EntryFallback (g : Grants) (s : Cpu) (x : Input) (e : EntrySet.Entry) (sk : Vector UInt8 32)
    (live keep : Address → Prop) : Prop where
  openCall : EntryLoan g s x e sk live
  closeCall : Fallback g s live keep
  apart : ∀ q, keep q → ¬(entrySite s e).stack.Contains q ∧ ¬(entrySite s e).table.Contains q

theorem EntryFallback.establish {snapshot tr} (a : EntryFallback g s x e sk live keep)
    (h : EntryRound g s t v x e sk snapshot tr)
    (bad : full x (Request.entry e).writes = true) :
    Failed s (afterSetter false v) x (.entry e) sk ∧ Grant g s.rip (afterSetter false v) := by
  have prior := (a.openCall.start h.save).2
  have frame := h.frame a.openCall a.closeCall.push a.apart
  have prog := h.launch a.openCall a.closeCall.normal a.closeCall.target a.closeCall.build
  exact a.closeCall.establish prior frame prog h.start
    (entry_forward h a.closeCall.normal a.closeCall.target) bad

theorem entry_full {key alt : Fn} (used : Nat) (eq : SameCall s u)
    (a : EntryFallback g s x e sk live keep)
    (b : EntryFallback k u x e other more nextKeep)
    (bad : full x (Request.entry e).writes = true)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (altVal : alt.val = ofBytesBE other.toList) :
    ∃ t v q w snapshot tr y z restoredTrace,
      EntryRound g s t q x e sk snapshot tr ∧
      EntryRound k u v w x e other snapshot tr ∧
      tr.length ≤ 6500 ∧
      Grant g s.rip (afterSetter false q) ∧ Grant k u.rip (afterSetter false w) ∧
      Restored s.rip (afterSetter false q) y restoredTrace ∧
      Restored u.rip (afterSetter false w) z restoredTrace ∧
      Outcome x (.entry e) sk key (stateAt (byteView s.mem) (rootPtr s)) (window y.mem.read (rootPtr s)) used none ∧
      Outcome x (.entry e) other alt (stateAt (byteView u.mem) (rootPtr u)) (window z.mem.read (rootPtr u)) used none := by
  obtain ⟨t,v,q,w,snap,tr,left,right,bound,_⟩ := entry_rounds eq a.openCall b.openCall
  obtain ⟨first,one⟩ := a.establish left bad
  obtain ⟨second,two⟩ := b.establish right bad
  obtain ⟨y,z,events,replay⟩ := failed_pair used eq first second one two ordered val altVal
  exact ⟨t,v,q,w,snap,tr,y,z,events,left,right,bound,one,two,replay⟩

structure EndpointFallback (g : Grants) (s : Cpu) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live keep : Address → Prop) : Prop where
  openCall : EndpointLoan g s x req sk live
  closeCall : Fallback g s live keep
  apart : ∀ q, keep q → ¬(endpointSite s).stack.Contains q ∧ ¬(endpointSite s).table.Contains q

theorem EndpointFallback.establish {snapshot tr} (a : EndpointFallback g s x req sk live keep)
    (h : EndpointRound g s t v x req sk snapshot tr)
    (bad : full x req.writes = true) :
    Failed s (afterSetter true v) x req sk ∧ Grant g s.rip (afterSetter true v) := by
  have prior := (a.openCall.start h.save).2
  have frame := h.frame a.openCall a.closeCall.push a.apart
  have prog := h.launch a.openCall a.closeCall.normal a.closeCall.target a.closeCall.build
  exact a.closeCall.establish prior frame prog h.start
    (endpoint_forward h a.closeCall.normal a.closeCall.target) bad

theorem endpoint_full {key alt : Fn} (used : Nat) (eq : SameCall s u)
    (a : EndpointFallback g s x req sk live keep)
    (b : EndpointFallback k u x req other more nextKeep)
    (bad : full x req.writes = true)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (altVal : alt.val = ofBytesBE other.toList) :
    ∃ t v q w snapshot tr y z restoredTrace,
      EndpointRound g s t q x req sk snapshot tr ∧
      EndpointRound k u v w x req other snapshot tr ∧
      tr.length ≤ 13200 ∧
      Grant g s.rip (afterSetter true q) ∧ Grant k u.rip (afterSetter true w) ∧
      Restored s.rip (afterSetter true q) y restoredTrace ∧
      Restored u.rip (afterSetter true w) z restoredTrace ∧
      Outcome x req sk key (stateAt (byteView s.mem) (rootPtr s)) (window y.mem.read (rootPtr s)) used none ∧
      Outcome x req other alt (stateAt (byteView u.mem) (rootPtr u)) (window z.mem.read (rootPtr u)) used none := by
  obtain ⟨t,v,q,w,snap,tr,left,right,bound,_⟩ := endpoint_rounds eq a.openCall b.openCall
  obtain ⟨first,one⟩ := a.establish left bad
  obtain ⟨second,two⟩ := b.establish right bad
  obtain ⟨y,z,events,replay⟩ := failed_pair used eq first second one two ordered val altVal
  exact ⟨t,v,q,w,snap,tr,y,z,events,left,right,bound,one,two,replay⟩

end Discv5.RecordChange.X86_64.Recovery
