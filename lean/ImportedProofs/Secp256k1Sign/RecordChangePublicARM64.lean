import ImportedProofs.Secp256k1Sign.RecordChangeBlocksARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Baseline (Address)

set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

def BlockAccess (s : State) : Block → Prop
  | .enter => SaveGrant s
  | .select => s.mem.canRead (s.readReg64 .x19 + 8) 8 = true
  | .entry => s.mem.canRead (s.readReg64 .x19 + 16) 8 = true ∧
      s.mem.canRead (s.readReg64 .x19 + 40) 8 = true
  | .increment | .decrement =>
      s.mem.canRead (s.readReg64 .x20 + 104) 8 = true ∧
      s.mem.canWrite (s.readReg64 .x20 + 104) 8 = true
  | .exit => s.spAligned = true ∧
      ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  | _ => True

def SameInputs (s t : State) : Block → Prop
  | .enter => s.readReg64 .x0 = t.readReg64 .x0
  | .select => s.readReg64 .x19 = t.readReg64 .x19 ∧ kind s = kind t
  | .entry => s.readReg64 .x19 = t.readReg64 .x19
  | .check | .status => s.readReg64 .x0 = t.readReg64 .x0
  | .increment | .decrement => s.readReg64 .x20 = t.readReg64 .x20
  | .exit => s.mem.read64 (s.sp + 8) = t.mem.read64 (t.sp + 8)
  | _ => True

theorem block_public {s t : State} (b : Block) (base : Address)
    (pc : s.pc = base + BitVec.ofNat 64 (offset b)) (ip : t.pc = s.pc)
    (sp : s.sp = t.sp) (left : BlockAccess s b) (right : BlockAccess t b)
    (same : SameInputs s t b) :
    decodedEvents (block b) s = decodedEvents (block b) t := by
  cases b <;> simp only [BlockAccess,SameInputs] at left right same
  case enter => rw [block,prepare_events s left,prepare_events t right,ip,sp,same]
  case exit =>
    rw [block,leave_events s left.1 left.2,leave_events t right.1 right.2,same,ip,sp]
  case call c => rw [block,call_events s base c pc,call_events t base c (ip.trans pc),sp]
  case select =>
    rw [block,dispatch_events s base pc left,dispatch_events t base (ip.trans pc) right,
      ip,sp,same.1,same.2]
  case entry => rw [block,entry_events s left.1 left.2,entry_events t right.1 right.2,ip,sp,same]
  case endpoint => rw [block,endpoint_events,endpoint_events,ip,sp]
  case restore => rw [block,restore_events,restore_events,ip,sp]
  case check =>
    rw [block,status_events s base false pc,status_events t base false (ip.trans pc),ip,sp,same]
  case status =>
    rw [block,status_events s base true pc,status_events t base true (ip.trans pc),ip,sp,same]
  case increment =>
    rw [block,adjust_events s true left.1 left.2,adjust_events t true right.1 right.2,ip,sp,same]
  case decrement =>
    rw [block,adjust_events s false left.1 left.2,adjust_events t false right.1 right.2,ip,sp,same]
  case join => rw [block,skip_events,skip_events,ip,sp]
  case done => rw [block,skip_events,skip_events,ip,sp]
  case build =>
    rw [block,show Reg.x20 = Reg.gpr 20 from rfl,move_events,move_events,ip,sp]
  case emit =>
    rw [block,show Reg.x28 = Reg.gpr 28 from rfl,move_events,move_events,ip,sp]

end Discv5.RecordChange.ARM64
