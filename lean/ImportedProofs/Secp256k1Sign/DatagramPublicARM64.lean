import ImportedProofs.Secp256k1Sign.DatagramBranchTraceARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Discv5.RecordBuild.ARM64 (observation read_word)
open Discv5.RecordChange.ARM64 (event_cons linear leave_events)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open private imm from ImportedProofs.Secp256k1Sign.DatagramOpenARM64

set_option maxHeartbeats 5200000
set_option maxRecDepth 50000

open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.RecordChange.ARM64 (skip_events)

def BlockAccess (s : State) : Block → Prop
  | .entry => SaveAccess s
  | .family => s.mem.canRead (incoming s + 40) 8 = true
  | .clear => s.mem.canWrite (incoming s + 52) 4 = true ∧
      (s.mem.write32 (incoming s + 52) 0).canWrite (incoming s + 56) 8 = true
  | .packet => PacketAccess s
  | .decode => s.mem.canRead (incoming s + 8) 8 = true
  | .message => MessageAccess s
  | .exit => s.spAligned = true ∧
      ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
  | _ => True

def SameInputs (s t : State) : Block → Prop
  | .family => incoming s = incoming t ∧ (familyWord s = 4#64 ↔ familyWord t = 4#64)
  | .clear | .decode => incoming s = incoming t
  | .packet => incoming s = incoming t ∧ eventLen s = eventLen t
  | .status => s.readReg64 .x0 = 0#64 ↔ t.readReg64 .x0 = 0#64
  | .message => incoming s = incoming t ∧ (flag s = 0 ↔ flag t = 0)
  | .challenge => s.readReg64 .x21 = 1 ↔ t.readReg64 .x21 = 1
  | .exit => s.mem.read64 (s.sp+8) = t.mem.read64 (t.sp+8)
  | _ => True

theorem block_public (l : LinkLayout) (b : Block) (base : Word) {s t : State}
    (pc : s.pc = base + BitVec.ofNat 64 (offset b)) (ip : t.pc = s.pc)
    (sp : s.sp = t.sp) (left : BlockAccess s b) (right : BlockAccess t b)
    (same : SameInputs s t b) :
    decodedEvents (block l b) s = decodedEvents (block l b) t := by
  cases b <;> simp only [BlockAccess,SameInputs] at left right same
  case entry => rw [prepare_events l left,prepare_events l right,ip,sp]
  case exit =>
    rw [exit_decoded,leave_events s left.1 left.2,leave_events t right.1 right.2,same,ip,sp]
  case call e => rw [call_events l e base s pc,call_events l e base t (ip.trans pc),ip,sp]
  case family =>
    rw [family_decoded,family_events s base pc left,family_events t base (ip.trans pc) right,
      ip,sp,same.1]
    simp only [same.2]
  case clear =>
    rw [clear_decoded,clear_events s left.1 left.2,clear_events t right.1 right.2,ip,sp,same]
  case packet =>
    rw [packet_decoded,packet_events s left,packet_events t right,ip,sp,same.1,same.2]
  case decode =>
    rw [decode_decoded,decode_events s left,decode_events t right,ip,sp,same]
  case status =>
    rw [status_events l s base pc,status_events l t base (ip.trans pc),ip,sp]
    simp only [same]
  case message =>
    have a := reset_effect s left
    have c := reset_effect t right
    rw [message_decoded,decodedEvents_append,decodedEvents_append,
      reset_events s left,reset_events t right,flag_events,flag_events,
      a.1,c.1,a.2.2.1,c.2.2.1,a.2.2.2.2.2.2,c.2.2.2.2.2.2,ip,sp,same.1]
    simp only [Bool.false_eq_true,if_false,same.2]
  case challenge =>
    rw [challenge_decoded,flag_events,flag_events,ip,sp]
    simp only [if_true,same]
  case afterMessage =>
    change decodedEvents [.b 24] s = decodedEvents [.b 24] t
    rw [skip_events,skip_events,ip,sp]
  case afterChallenge =>
    change decodedEvents [.b 8] s = decodedEvents [.b 8] t
    rw [skip_events,skip_events,ip,sp]

end Discv5.OnDatagram.ARM64
