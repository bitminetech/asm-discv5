import ImportedProofs.Secp256k1Sign.DatagramCompletionX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] execute Mem.readSize Mem.writeSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}


open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.PacketDecode.X86_64 (NativeSchedule NativeEvent)

variable {d : PacketDecode.X86_64.Program} {A : Authority} {v : Cpu}
  {a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List NativeEvent}

open Crypto.P256.PointLoad.X86_64 (parentTrace)

def lastEvents (l : LinkLayout) (i : Input) (v : Cpu) :=
  parentTrace (block l (nextBlock i)) (decideRoute l v)

theorem last_public {x y : Cpu} {j : Input}
    (left : Selected s.rip (s.regs.rsp-64+8) b i v (decideRoute l v))
    (right : Selected x.rip (x.regs.rsp-64+8) b j y (decideRoute l y))
    (same : OnDatagram.Public i j) (pc : s.rip = x.rip) (sp : s.regs.rsp = x.regs.rsp) :
    lastEvents l i v = lastEvents l j y := by
  have nxt := next_public same
  have stack : (decideRoute l v).regs.rsp = (decideRoute l y).regs.rsp := by
    rw [left.stack,right.stack,sp]
  unfold lastEvents
  rw [← nxt]
  refine block_public l _ left.live right.live (by rw [left.pc,right.pc,pc,nxt]) ?_
  unfold nextBlock
  cases reference i <;> exact stack

end Discv5.OnDatagram.X86_64
