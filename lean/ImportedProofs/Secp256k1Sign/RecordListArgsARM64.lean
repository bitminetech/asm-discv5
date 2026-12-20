import ImportedProofs.Secp256k1Sign.RecordListARM64
import ImportedProofs.Secp256k1Sign.RecordGuardTraceARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.IDVerify.ARM64 (address_effect run_cons move_effect)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 28000
set_option maxHeartbeats 2100000

def listArgs : Envelope → List Instr
  | .content => contentArgs
  | .record => recordArgs

def listStart : Envelope → Address
  | .content => 0x74
  | .record => 0xcc

def listCall (l : LinkLayout) (base : Address) (kind : Envelope) (s : State) :=
  child l base kind.edge (runDecoded (listArgs kind) s)

def listExtra : Envelope → BitVec 64
  | .content => 0
  | .record => 66

structure ListArgs (l : LinkLayout) (base : Address) (kind : Envelope) (s t : State) : Prop where
  targetPC : t.pc = target l base kind.edge
  link : t.readReg64 .lr = s.pc + 16
  stack : t.sp = s.sp
  live : t.status = s.status
  memory : t.mem = s.mem
  pointer : t.readReg64 .x0 = kind.dest s.sp
  size : t.readReg64 .x1 = s.readReg64 .x20 + listExtra kind
  tag : t.readReg64 .x2 = 192
  state : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x20 = s.readReg64 .x20

theorem list_args (l : LinkLayout) (base : Address) (kind : Envelope) (s : State) :
    ListArgs l base kind s (listCall l base kind s) := by
  cases kind <;> unfold listCall listArgs
  · rw [contentArgs,run_cons,address_effect,run_cons,move_effect]
    constructor <;> try rfl
    · change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = _
      simp [BitVec.add_assoc]
    · exact (BitVec.add_zero _).symm
  · rw [recordArgs,run_cons,address_effect,run_cons,address_effect]
    constructor <;> try rfl
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = _
    simp [BitVec.add_assoc]

variable {s t : State} {base : Address} {l : LinkLayout} {kind : Envelope} {x : Input}

theorem ListArgs.position (a : ListArgs l base kind s t)
    (early : (payload x).length ≤ 233) (len : s.readReg64 .x20 = BitVec.ofNat 64 (payload x).length) :
    HeaderPosition kind s.sp x t := by
  refine ⟨early,a.pointer,?_,a.tag⟩
  rw [RLPHeader.ARM64.length,a.size,len]
  cases kind <;> simp [listExtra,Envelope.amount,BitVec.ofNat_add]

theorem list_call (l : LinkLayout) (pc : s.pc = base + listStart kind) :
    runDecoded (listArgs kind ++ [branch l kind.edge]) s = listCall l base kind s := by
  rw [Crypto.Poly1305.ARM64.run_append]
  apply call_effect
  have ip : (runDecoded (listArgs kind) s).pc = s.pc + 4 + 4 + 4 := by cases kind <;> rfl
  rw [ip,pc]
  cases kind <;> simp [BitVec.add_assoc,listStart,Envelope.edge,site]

theorem list_events (l : LinkLayout) (pc : s.pc = base + listStart kind) :
    decodedEvents (listArgs kind ++ [branch l kind.edge]) s =
      [observation s.pc (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (s.pc + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4) (s.pc + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4) (target l base kind.edge) s.sp s.sp] := by
  have ip : (runDecoded (listArgs kind ++ [branch l kind.edge]) s).pc = target l base kind.edge :=
    congrArg State.pc (list_call l pc)
  rw [← ip]
  cases kind <;> rfl

end Discv5.RecordBuild.ARM64
