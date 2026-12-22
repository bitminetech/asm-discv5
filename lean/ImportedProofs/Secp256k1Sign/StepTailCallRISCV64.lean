import ImportedProofs.Secp256k1Sign.StepTailMoveRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

variable {wake : Bool}

def afterTail (wake : Bool) := site (tailEdge wake) + 4

def fromTail (l : LinkLayout) (base : Word) (wake : Bool) (s : CPU) :=
  entryState l (tailEdge wake) base s

def tailEntry (l : LinkLayout) (base : Word) (wake : Bool) (s : CPU) :=
  fromTail l base wake (placed s)

theorem placed_site (pc : s.pc = base + BitVec.ofNat 64 (beforeTail wake)) :
    (placed s).pc = base + BitVec.ofNat 64 (site (tailEdge wake)) := by
  rw [placed_effect]
  change s.pc + 2 = _
  rw [pc,BitVec.add_assoc]
  cases wake <;> rfl

structure TailArgument (l : LinkLayout) (base : Word) (wake : Bool) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofInt 64 (targetOffset l (tailEdge wake))
  link : t.reg 1 = base + BitVec.ofNat 64 (afterTail wake)
  argument : t.reg 10 = s.reg 20
  scratch : t.reg 20 = s.reg 20
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem

theorem tail_argument (l : LinkLayout)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail wake)) :
    TailArgument l base wake s (tailEntry l base wake s) := by
  have sitePC := placed_site pc
  unfold tailEntry
  constructor
  · rfl
  · simp (config := {decide := true}) [fromTail,entryState,CPU.put,CPU.advance,CPU.reg,sitePC,
      afterTail,BitVec.ofNat_add,BitVec.add_assoc]
  all_goals rw [placed_effect]
  all_goals simp [fromTail,entryState,CPU.advance,CPU.reg,CPU.put]

end Discv5.Step.RISCV64
