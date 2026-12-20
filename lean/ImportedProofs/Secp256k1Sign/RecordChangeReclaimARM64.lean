import ImportedProofs.Secp256k1Sign.RecordChangeRightsARM64

import ImportedProofs.Secp256k1Sign.RecordChangeDeliveredARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

open Crypto.HMACSHA256.ARM64 (writeWords_perm)

variable {t w : State} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry}



variable {u z v : State} {more also : Address → Prop}
    {a b : NestedBuild l base (Change.next x req.writes)}

def loaned (a : NestedBuild l base x) (q : Address) :=
  a.scope.protected q ∧ ¬footprint (statePtr a.cpu) (workPtr a.cpu) q

structure RecoverySpace (s : State) (a : NestedBuild l base x) (live keep : Address → Prop) : Prop where
  assets : Recovery.Fallback s live keep
  copy : covers live (copyPC s) 48
  exit : covers live (s.pc + 184) 4
  sequence : covers (loaned a) (rootPtr s + 104) 8
  table : covers (loaned a) (rootPtr s + 496) 1544

theorem RecoverySpace.grant (r : RecoverySpace s a live keep)
    (hold : ∀ q, keep q → loaned a q)
    (bad : Recovery.Failed s v x req a.key)
    (rights : AccessFrame (loaned a) s.mem v.mem)
    (bytes : Retained live s.mem.read8 v.mem.read8) :
    Recovery.Grant s.pc v := by
  have g := r.assets.restore
  have protectedText := fun q hq => hold q (r.assets.retained q hq)
  refine ⟨bad.running,bad.ip,?_,g.outside,?_,?_,?_,?_,g.save.text,?_,?_,?_,g.back,?_⟩
  · intro i
    have span : covers live (copyPC s + BitVec.ofNat 64 (4 * i.val)) 4 := by
      intro j hj
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact r.copy _ (by have := i.isLt;omega)
    exact rights.fetch bytes (fun j hj => protectedText _ (span j hj)) span (g.loaded i)
  · rw [bad.state];exact rights.canWrite r.table g.write
  · rw [bad.scratch];exact rights.read _ _ (fun j hj => hold _ (r.assets.journal j hj)) g.read
  · rw [bad.state];exact g.dataOnly
  · rw [bad.scratch,bad.state]
    intro q src dst
    obtain ⟨j,hj,eq⟩ := dst
    exact g.save.apart q ⟨496+j,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc];exact eq⟩ src
  · rw [bad.scratch];exact g.save.dst
  · rw [bad.state];exact g.save.src
  · rw [bad.stack];exact g.save.aligned
  · exact rights.canExec (fun j hj => protectedText _ (r.exit j hj)) g.resume

theorem AtBuild.failed {e : a.Environment} {tick y tr xs}
    (h : AtBuild s t w x req a live keep)
    (run : SignedRun s w x req a capacity used e tick y tr xs)
    (r : RecoverySpace s a live keep)
    (failure : route x req a.key = .failed) :
    let q := runDecoded RecordBuild.ARM64.leave y
    WritableSeq q.mem (rootPtr s) ∧ Recovery.Failed s (unbuild q) x req a.key ∧
    Recovery.Grant s.pc (unbuild q) ∧
    AccessFrame (loaned a) s.mem (unbuild q).mem ∧ Retained keep t.mem.read8 (unbuild q).mem.read8 := by
  let q := runDecoded RecordBuild.ARM64.leave y
  have rights := h.rights run (more := loaned a) (fun _ held => held)
  have access : WritableSeq q.mem (rootPtr s) :=
    ⟨rights.read _ _ r.sequence r.assets.seq.1,rights.canWrite r.sequence r.assets.seq.2⟩
  obtain ⟨bad,kept⟩ := Rejoined.unwind h.reach run h.prepared.ordered h.prepared.valid failure
    r.assets.journal h.held r.assets.off access
  have stable : AccessFrame (loaned a) s.mem (unbuild q).mem := by
    have pc : q.pc = s.pc + 140 := Rejoined.pc run
    have root : q.readReg64 .x20 = rootPtr s := (Rejoined.root run).trans h.reach.root
    have read : q.mem.canRead (q.readReg64 .x20 + 104) 8 = true := by rw [root];exact access.1
    have write : q.mem.canWrite (q.readReg64 .x20 + 104) 8 = true := by rw [root];exact access.2
    rw [unbuild,status_effect q true s.pc pc]
    let dst := s.pc + if q.readReg64 .x0 = 0#64 then (if true then 144 else 120) else (if true then 156 else 168)
    rw [(adjust_effect (s := q.setPC dst) false read write).2.2.2.1]
    exact rights.store _ _
  have bytes := h.site.loaded.trans (kept.restrict r.assets.retained)
  exact ⟨access,bad,r.grant h.held bad stable bytes,stable,h.stable.trans kept⟩

end Discv5.RecordChange.ARM64
