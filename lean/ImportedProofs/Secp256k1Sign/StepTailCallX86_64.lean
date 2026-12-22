import ImportedProofs.Secp256k1Sign.StepTailMoveX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

variable {wake : Bool}

def afterTail (wake : Bool) := site (tailEdge wake) + 5

def fromTail (l : LinkLayout) (base : Word) (wake : Bool) (s : Cpu) :=
  enter l (tailEdge wake) base s

def tailEntry (l : LinkLayout) (base : Word) (wake : Bool) (s : Cpu) :=
  fromTail l base wake (placed s)

theorem placed_site (pc : s.rip = base + BitVec.ofNat 64 (beforeTail wake)) (live : s.ms = none) :
    (placed s).rip = base + BitVec.ofNat 64 (site (tailEdge wake)) := by
  rw [placed_effect s live]
  change s.rip + 3 = _
  rw [pc,BitVec.add_assoc]
  cases wake <;> rfl

structure TailArgument (l : LinkLayout) (base : Word) (wake : Bool) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofInt 64 (targetOffset l (tailEdge wake))
  link : t.mem.readSize .q t.regs.rsp = base + BitVec.ofNat 64 (afterTail wake)
  argument : t.regs.rdi = s.regs.r13
  scratch : t.regs.r13 = s.regs.r13
  stack : t.regs.rsp = s.regs.rsp - 8
  live : t.ms = none
  memory : t.mem = s.mem.writeSize .q (s.regs.rsp-8) (base + BitVec.ofNat 64 (afterTail wake))

theorem tail_argument (l : LinkLayout)
    (pc : s.rip = base + BitVec.ofNat 64 (beforeTail wake)) (live : s.ms = none) :
    TailArgument l base wake s (tailEntry l base wake s) := by
  have sitePC := placed_site pc live
  unfold tailEntry
  constructor
  · rfl
  · exact Discv5.Bucket.X86_64.read_write_word _ _ _
  all_goals rw [placed_effect s live]
  all_goals first | rfl | exact live

end Discv5.Step.X86_64
