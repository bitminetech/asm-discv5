import ImportedProofs.Secp256k1Sign.DatagramCompletionARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 dispatch normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}


variable {d : Decoder} {v : State}
  {a : Landing d l s.pc (s.sp-96) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List InstructionObservation}

structure ExitRead (s w : State) : Prop where
  access : BlockAccess w .exit
  link : w.mem.read64 (w.sp+8) = s.readReg64 .lr

theorem RouteAccess.exit_read (h : RouteAccess s t u a env tick)
    (copies : CopiedPacket l b i s t u xs ys) (path : Routed a env tick events v)
    (bad : reference i = none) : ExitRead s (decideRoute l v) := by
  have top := path.selected.stack
  have mem := (path.dropped bad).2
  have saved := copies.saved (fun j hj => (h.frame j hj).1) h.read
  have stack : RecordChange.ARM64.StackSaved s (decideRoute l v) := by
    intro j hj
    rw [mem]
    exact (read8_of_cell _ (path.keep _ (h.frame j hj).2.1)).trans (saved j hj)
  exact ⟨⟨by rw [State.spAligned,top,h.aligned]; rfl,
    by rw [mem,top]; exact h.leave _ _ path.run bad⟩,RecordChange.ARM64.frame_slots stack top 1⟩

def lastEvents (l : LinkLayout) (i : Input) (v : State) :=
  decodedEvents (block l (nextBlock i)) (decideRoute l v)

theorem last_public {x y : State} {j : Input}
    (left : Selected s.pc (s.sp-96) b i v (decideRoute l v))
    (right : Selected x.pc (x.sp-96) b j y (decideRoute l y))
    (read : reference i = none → ExitRead s (decideRoute l v))
    (other : reference j = none → ExitRead x (decideRoute l y))
    (same : OnDatagram.Public i j) (pc : s.pc = x.pc) (sp : s.sp = x.sp)
    (back : s.readReg64 .lr = x.readReg64 .lr) : lastEvents l i v = lastEvents l j y := by
  have nxt := next_public same
  have need : reference i = none → reference j = none := by
    intro eq
    have flags := same.flag
    cases h : reference j <;> simp_all only [Option.map_none,Option.map_some,reduceCtorEq]
  unfold lastEvents
  rw [← nxt]
  refine block_public l _ _ left.pc (by rw [right.pc,left.pc,pc,nxt])
    (by rw [left.stack,right.stack,sp]) ?_ ?_ ?_
  · unfold nextBlock
    cases h : reference i with
    | none => exact (read h).access
    | some => trivial
  · unfold nextBlock
    cases h : reference i with
    | none => exact (other (need h)).access
    | some => trivial
  · unfold nextBlock
    cases h : reference i with
    | none => exact (read h).link.trans (back.trans (other (need h)).link.symm)
    | some => trivial

end Discv5.OnDatagram.ARM64
