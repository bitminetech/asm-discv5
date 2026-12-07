import Proofs.Discv5SendPacketARM64Reserve

namespace Discv5.SendPacket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance)
open Discv5.Bucket.ARM64 (Access)
open Discv5.Model.NodeCount.ARM64 (writeAt eval_constant eval_move eval_add)

set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

def saveOutput (s v : State) : State := writeAt v.advancePC 22 (v.readReg64 .x0) (sitePC s.pc 18)
def endpointDestination (s v : State) : State :=
  writeAt (saveOutput s v) 0 (v.readReg64 .x0 + 16#64) (sitePC s.pc 19)
def endpointSource (s v : State) : State :=
  writeAt (endpointDestination s v) 1 (v.readReg64 (.gpr 19)) (sitePC s.pc 20)
def endpointArgs (s v : State) : State := writeAt (endpointSource s v) 2 32 (sitePC s.pc 21)
def endpointEntry (s v : State) : State :=
  writeAt (endpointArgs s v) 30 (endpointResume s.pc) (copyPC s.pc)

def lengthStore (s v : State) : State :=
  (v.setMem (v.mem.write64 (v.readReg64 (.gpr 22) + 48#64) (v.readReg64 (.gpr 21)))).setPC (sitePC s.pc 23)
def packetDestination (s v : State) : State :=
  writeAt (lengthStore s v) 0 (v.readReg64 (.gpr 22) + 56#64) (sitePC s.pc 24)
def packetSource (s v : State) : State :=
  writeAt (packetDestination s v) 1 (v.readReg64 (.gpr 20) + 24#64) (sitePC s.pc 25)
def packetArgs (s v : State) : State :=
  writeAt (packetSource s v) 2 (v.readReg64 (.gpr 21)) (sitePC s.pc 26)
def copyEntryState (s v : State) : State := writeAt (packetArgs s v) 30 (copyResume s.pc) (copyPC s.pc)

def rejectState (s v : State) : State := v.setPC (copyResume s.pc)
def storeEvent (s v : State) : Access := ⟨sitePC s.pc 22, none, some (v.readReg64 (.gpr 22) + 48#64, 8)⟩
def payloadTrace (s : State) : List Access :=
  [plain s 16, plain s 17, plain s 18, plain s 19, plain s 20, plain s 21]
def packetTrace (s v : State) : List Access :=
  [storeEvent s v, plain s 23, plain s 24, plain s 25, plain s 26]

private theorem eval_cbz (base : Address) (s : State) :
    (program base).evalInst instructions[16]! s =
      if s.readReg64 .x0 = 0#64 then s.setPC (s.pc + 44#64) else s.advancePC := by
  change (if s.readReg64 .x0 == 0#64 then s.setPC (s.pc + 44#64) else s.advancePC) = _
  by_cases zero : s.readReg64 .x0 = 0#64 <;> simp [zero]

theorem reject_branch {actual : Nat} {s v : State} (entry : Entry actual s)
    (loaded : ImageLoaded s.pc v.mem) (live : v.status = .Running) (pc : v.pc = actionResume s.pc)
    (empty : v.readReg64 .x0 = 0#64) :
    Replay s.pc (continuation s) v [plain s 16] (rejectState s v) := by
  have branch : sitePC s.pc 16 + 44#64 = copyResume s.pc := by
    unfold copyResume sitePC
    rw [BitVec.add_assoc]
    rfl
  have eval := eval_cbz s.pc v
  rw [if_pos empty, pc, actionResume, branch] at eval
  have step := retire_body entry 16 loaded live pc eval
  change Replay s.pc (continuation s) v [⟨v.pc, none, none⟩] (rejectState s v) at step
  rwa [pc] at step

theorem payload {actual : Nat} {s v : State} (entry : Entry actual s)
    (loaded : ImageLoaded s.pc v.mem) (live : v.status = .Running) (pc : v.pc = actionResume s.pc)
    (nonzero : v.readReg64 .x0 ≠ 0#64) :
    Replay s.pc (continuation s) v (payloadTrace s) (endpointEntry s v) := by
  have eval := eval_cbz s.pc v
  rw [if_neg nonzero] at eval
  have branch := retire_body entry 16 loaded live pc eval
  have advance : v.advancePC.pc = sitePC s.pc 17 := by
    change v.pc + 4#64 = _
    rw [pc, actionResume, site_advance]
  have saved := write_site (s := v.advancePC) entry 17 loaded live advance 22 (v.readReg64 .x0)
    (eval_move _ 22 0 (by decide)) rfl
  have dst := write_site (s := saveOutput s v) entry 18 loaded live rfl 0 (v.readReg64 .x0 + 16#64)
    (eval_add _ 0 22 16 (by decide)) rfl
  have src := write_site (s := endpointDestination s v) entry 19 loaded live rfl 1 (v.readReg64 (.gpr 19))
    (eval_move _ 1 19 (by decide)) rfl
  have count := write_site (s := endpointSource s v) entry 20 loaded live rfl 2 32
    (eval_constant _ 2 32 (by decide)) rfl
  have jump : (program s.pc).evalInst instructions[21]! (endpointArgs s v) = endpointEntry s v := by
    change writeAt (endpointArgs s v) 30 (sitePC s.pc 21 + 4#64) (sitePC s.pc 21 + (-6596#64)) = _
    rw [site_advance, endpoint_target]
    rfl
  have call := retire_body (current := endpointArgs s v) entry 21 loaded live rfl jump
  change Replay s.pc (continuation s) v [⟨v.pc, none, none⟩] v.advancePC at branch
  rw [pc] at branch
  exact branch.append (saved.append (dst.append (src.append (count.append call))))

theorem packet_setup {actual : Nat} {s v : State} (entry : Entry actual s)
    (loaded : ImageLoaded s.pc v.mem) (written : ImageLoaded s.pc (lengthStore s v).mem)
    (live : v.status = .Running) (pc : v.pc = endpointResume s.pc)
    (granted : v.mem.canWrite (v.readReg64 (.gpr 22) + 48#64) 8 = true) :
    Replay s.pc (continuation s) v (packetTrace s v) (copyEntryState s v) := by
  have store : (program s.pc).evalInst instructions[22]! v = lengthStore s v := by
    change (if !v.mem.canWrite (v.readReg64 (.gpr 22) + 48#64) 8 then _ else _) = _
    rw [granted]
    change (v.setMem (v.mem.write64 (v.readReg64 (.gpr 22) + 48#64) (v.readReg64 (.gpr 21)))).setPC
      (v.pc + 4#64) = _
    rw [pc, endpointResume, site_advance]
    rfl
  have h22 := retire_body (current := v) entry 22 loaded live pc store
  have dst := write_site (s := lengthStore s v) entry 23 written live rfl 0 (v.readReg64 (.gpr 22) + 56#64)
    (eval_add _ 0 22 56 (by decide)) rfl
  have src := write_site (s := packetDestination s v) entry 24 written live rfl 1 (v.readReg64 (.gpr 20) + 24#64)
    (eval_add _ 1 20 24 (by decide)) rfl
  have count := write_site (s := packetSource s v) entry 25 written live rfl 2 (v.readReg64 (.gpr 21))
    (eval_move _ 2 21 (by decide)) rfl
  have jump : (program s.pc).evalInst instructions[26]! (packetArgs s v) = copyEntryState s v := by
    change writeAt (packetArgs s v) 30 (sitePC s.pc 26 + 4#64) (sitePC s.pc 26 + (-6616#64)) = _
    rw [site_advance, copy_target]
    rfl
  have call := retire_body (current := packetArgs s v) entry 26 written live rfl jump
  change Replay s.pc (continuation s) v [⟨v.pc, none, some (v.readReg64 (.gpr 22) + 48#64, 8)⟩] (lengthStore s v) at h22
  rw [pc] at h22
  exact h22.append (dst.append (src.append (count.append call)))

end Discv5.SendPacket.ARM64
