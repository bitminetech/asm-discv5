import ImportedProofs.Secp256k1Sign.StepTailMoveARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {wake : Bool}

def afterTail (wake : Bool) := site (tailEdge wake) + 4

def fromTail (l : LinkLayout) (base : Word) (wake : Bool) (s : State) :=
  (s.writeReg64 .lr (s.pc + 4)).setPC (base + BitVec.ofInt 64 (targetOffset l (tailEdge wake)))

def tailEntry (l : LinkLayout) (base : Word) (wake : Bool) (s : State) :=
  fromTail l base wake (placed s)

theorem placed_site (pc : s.pc = base + BitVec.ofNat 64 (beforeTail wake)) :
    (placed s).pc = base + BitVec.ofNat 64 (site (tailEdge wake)) := by
  rw [placed_effect]
  change s.pc + 4 = _
  rw [pc,BitVec.add_assoc]
  cases wake <;> rfl

structure TailArgument (l : LinkLayout) (base : Word) (wake : Bool) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofInt 64 (targetOffset l (tailEdge wake))
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (afterTail wake)
  argument : t.readReg64 .x0 = s.readReg64 (.gpr 22)
  scratch : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  stack : t.sp = s.sp
  live : t.status = .Running
  memory : t.mem = s.mem

theorem tail_argument (l : LinkLayout)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail wake)) (live : s.status = .Running) :
    TailArgument l base wake s (tailEntry l base wake s) := by
  have sitePC := placed_site pc
  unfold tailEntry
  constructor
  · rfl
  · change (placed s).pc + 4 = _
    rw [sitePC,BitVec.add_assoc]
    cases wake <;> rfl
  all_goals rw [placed_effect]
  all_goals first | rfl | exact live

end Discv5.Step.ARM64
