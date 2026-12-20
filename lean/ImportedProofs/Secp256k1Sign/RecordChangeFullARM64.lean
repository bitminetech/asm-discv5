import ImportedProofs.Secp256k1Sign.RecordChangeFailureARM64

namespace Discv5.RecordChange.ARM64.Recovery

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded

open Discv5.RecordBuild (stateAt)

structure Fallback (s : State) (live keep : Address → Prop) : Prop where
  restore : Loan s
  retained : ∀ q, live q → keep q
  journal : covers keep (tmpPtr s) 1544
  seq : WritableSeq s.mem (rootPtr s)
  off : ∀ q, keep q → ∀ j : Fin 8, q ≠ rootPtr s + 104 + BitVec.ofNat 64 j.val

variable {s t u v : State} {x : Input} {req : Request} {sk other : Vector UInt8 32}
    {e : EntrySet.Entry} {live keep more nextKeep : Address → Prop}

theorem Fallback.establish {ep : Bool}
    (a : Fallback s live keep)
    (prior : Resident live s.mem t.mem)
    (frame : Resident keep t.mem v.mem)
    (prog : Progress s.pc ep t v x req sk (stateAt s.mem (rootPtr s))
      (window t.mem.read8 (tmpPtr s)))
    (start : AfterSave s t x req sk)
    (bad : full x req.writes = true) :
    Failed s (afterSetter ep v) x req sk ∧ Grant s.pc (afterSetter ep v) := by
  have failure := failed_setter prog start frame.bytes a.journal a.off bad
  refine ⟨failure,failure.grant (keep := live) a.restore ?_⟩
  rw [prog.2.1]
  exact ⟨fun q => (frame.perm q).trans (prior.perm q),
    fun q n r => frame.reads q n (prior.reads q n r),prior.text,
    prior.bytes.trans (frame.bytes.restrict a.retained)⟩

structure EntryFallback (s : State) (x : Input) (e : EntrySet.Entry) (sk : Vector UInt8 32)
    (live keep : Address → Prop) : Prop where
  openCall : EntryLoan s x e sk live
  closeCall : Fallback s live keep
  apart : ∀ q, keep q → ¬(entrySite s e).stack.Contains q ∧ ¬(entrySite s e).table.Contains q

theorem EntryFallback.establish {snapshot tr} (a : EntryFallback s x e sk live keep)
    (h : EntryRound s t v x e sk snapshot tr)
    (bad : full x (Request.entry e).writes = true) :
    Failed s (afterSetter false v) x (.entry e) sk ∧ Grant s.pc (afterSetter false v) := by
  have prior := (a.openCall.start h.save).2
  have frame := h.frame a.openCall (fun q exec => a.closeCall.retained q (a.openCall.code q exec)) a.apart
  have prog := h.launch a.openCall a.closeCall.seq
  exact a.closeCall.establish prior frame prog h.start
    bad

theorem entry_full {key alt : Fn} (used : Nat) (eq : SameCall s u)
    (a : EntryFallback s x e sk live keep)
    (b : EntryFallback u x e other more nextKeep)
    (bad : full x (Request.entry e).writes = true)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (altVal : alt.val = ofBytesBE other.toList) :
    ∃ t v q w snapshot tr y z restoredTrace,
      EntryRound s t q x e sk snapshot tr ∧
      EntryRound u v w x e other snapshot tr ∧
      tr.length ≤ 6500 ∧
      Grant s.pc (afterSetter false q) ∧ Grant u.pc (afterSetter false w) ∧
      Restored s.pc (afterSetter false q) y restoredTrace ∧
      Restored u.pc (afterSetter false w) z restoredTrace ∧
      Outcome x (.entry e) sk key (stateAt s.mem (rootPtr s)) (window y.mem.read8 (rootPtr s)) used none ∧
      Outcome x (.entry e) other alt (stateAt u.mem (rootPtr u)) (window z.mem.read8 (rootPtr u)) used none := by
  obtain ⟨t,v,q,w,snap,tr,left,right,bound,_⟩ := entry_rounds eq a.openCall b.openCall
  obtain ⟨first,one⟩ := a.establish left bad
  obtain ⟨second,two⟩ := b.establish right bad
  obtain ⟨y,z,events,replay⟩ := failed_pair used eq first second one two ordered val altVal
  exact ⟨t,v,q,w,snap,tr,y,z,events,left,right,bound,one,two,replay⟩

structure EndpointFallback (s : State) (x : Input) (req : Request) (sk : Vector UInt8 32)
    (live keep : Address → Prop) : Prop where
  openCall : EndpointLoan s x req sk live
  closeCall : Fallback s live keep
  apart : ∀ q, keep q → ¬(endpointSite s).stack.Contains q ∧ ¬(endpointSite s).table.Contains q

theorem EndpointFallback.establish {snapshot tr} (a : EndpointFallback s x req sk live keep)
    (h : EndpointRound s t v x req sk snapshot tr)
    (bad : full x req.writes = true) :
    Failed s (afterSetter true v) x req sk ∧ Grant s.pc (afterSetter true v) := by
  have prior := (a.openCall.start h.save).2
  have frame := h.frame a.openCall (fun q exec => a.closeCall.retained q (a.openCall.code q exec)) a.apart
  have prog := h.launch a.openCall a.closeCall.seq
  exact a.closeCall.establish prior frame prog h.start
    bad

theorem endpoint_full {key alt : Fn} (used : Nat) (eq : SameCall s u)
    (a : EndpointFallback s x req sk live keep)
    (b : EndpointFallback u x req other more nextKeep)
    (bad : full x req.writes = true)
    (ordered : Ordered x) (val : key.val = ofBytesBE sk.toList)
    (altVal : alt.val = ofBytesBE other.toList) :
    ∃ t v q w snapshot tr y z restoredTrace,
      EndpointRound s t q x req sk snapshot tr ∧
      EndpointRound u v w x req other snapshot tr ∧
      tr.length ≤ 13200 ∧
      Grant s.pc (afterSetter true q) ∧ Grant u.pc (afterSetter true w) ∧
      Restored s.pc (afterSetter true q) y restoredTrace ∧
      Restored u.pc (afterSetter true w) z restoredTrace ∧
      Outcome x req sk key (stateAt s.mem (rootPtr s)) (window y.mem.read8 (rootPtr s)) used none ∧
      Outcome x req other alt (stateAt u.mem (rootPtr u)) (window z.mem.read8 (rootPtr u)) used none := by
  obtain ⟨t,v,q,w,snap,tr,left,right,bound,_⟩ := endpoint_rounds eq a.openCall b.openCall
  obtain ⟨first,one⟩ := a.establish left bad
  obtain ⟨second,two⟩ := b.establish right bad
  obtain ⟨y,z,events,replay⟩ := failed_pair used eq first second one two ordered val altVal
  exact ⟨t,v,q,w,snap,tr,y,z,events,left,right,bound,one,two,replay⟩

end Discv5.RecordChange.ARM64.Recovery
