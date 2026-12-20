import ImportedProofs.Secp256k1Sign.RecordTransferARM64
import ImportedProofs.Secp256k1Sign.RecordBody

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.IDVerify.ARM64 (address_effect run_cons move_effect)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 28000
set_option maxHeartbeats 2100000

def bodyStart : Envelope → Address
  | .content => 0x84
  | .record => 0xe8

def bodyCall (l : LinkLayout) (base : Address) (kind : Envelope) (s : State) :=
  child l base kind.bodyEdge (runDecoded copyArgs s)

structure BodyArgs (l : LinkLayout) (base : Address) (kind : Envelope) (s t : State) : Prop where
  targetPC : t.pc = target l base kind.bodyEdge
  link : t.readReg64 .lr = s.pc + 12
  stack : t.sp = s.sp
  live : t.status = s.status
  memory : t.mem = s.mem
  pointer : t.readReg64 .x0 = s.readReg64 .x0
  source : t.readReg64 .x1 = s.sp
  size : t.readReg64 .x2 = s.readReg64 .x20
  state : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x20 = s.readReg64 .x20

theorem body_args (l : LinkLayout) (base : Address) (kind : Envelope) (s : State) :
    BodyArgs l base kind s (bodyCall l base kind s) := by
  unfold bodyCall
  rw [copyArgs,run_cons,address_effect,run_cons,move_effect]
  constructor <;> try rfl
  · change s.pc + 4#64 + 4#64 + 4#64 = _
    simp [BitVec.add_assoc]
  · exact BitVec.add_zero _

variable {s t : State} {base : Address} {l : LinkLayout} {kind : Envelope} {x : Input}

theorem body_call (l : LinkLayout) (pc : s.pc = base + bodyStart kind) :
    runDecoded (copyArgs ++ [branch l kind.bodyEdge]) s = bodyCall l base kind s := by
  rw [Crypto.Poly1305.ARM64.run_append]
  apply call_effect
  have ip : (runDecoded copyArgs s).pc = s.pc + 4 + 4 := by rfl
  rw [ip,pc]
  cases kind <;> simp [BitVec.add_assoc,bodyStart,Envelope.bodyEdge,site]

theorem body_events (l : LinkLayout) (pc : s.pc = base + bodyStart kind) :
    decodedEvents (copyArgs ++ [branch l kind.bodyEdge]) s =
      [observation s.pc (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (s.pc + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4) (target l base kind.bodyEdge) s.sp s.sp] := by
  have ip : (runDecoded (copyArgs ++ [branch l kind.bodyEdge]) s).pc = target l base kind.bodyEdge :=
    congrArg State.pc (body_call l pc)
  rw [← ip]
  cases kind <;> rfl

end Discv5.RecordBuild.ARM64
