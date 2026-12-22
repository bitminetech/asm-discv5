import ImportedProofs.Secp256k1Sign.DatagramDropARM64
import ImportedProofs.Secp256k1Sign.DatagramTailARM64
import ImportedProofs.Secp256k1Sign.DatagramArrivalARM64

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


/-- Bytes the parent still needs after the handler returns. -/
def ParentByte (l : LinkLayout) (s : State) (q : Word) : Prop :=
  (∃ j < 96, q = s.sp-96 + BitVec.ofNat 64 j) ∨
  ∃ j < (image l s.pc).code.length, q = (image l s.pc).base + BitVec.ofNat 64 j

structure ParentFrame (l : LinkLayout) (s x : State) : Prop where
  saved : RecordChange.ARM64.StackSaved s x
  text : (image l s.pc).CodeLoaded x.mem

/-- Platform permissions required by the join and restore instructions. -/
structure ExitAccess (l : LinkLayout) (s y : State) : Prop where
  fetch : ∀ j < (image l s.pc).code.length, let p := (image l s.pc).base + BitVec.ofNat 64 j
    y.mem.perm p = some .rx ∧ y.mem.isLazyFree p = false
  stack : BlockAccess y .exit

variable {x y : State} {msg : Delivery}

theorem ParentFrame.tail {h : Handler} (f : ParentFrame l s x)
    (pc : y.pc = resume s.pc h) (live : y.status = .Running) (sp : y.sp = s.sp-96)
    (perm : ExitAccess l s y)
    (keep : ∀ q, ParentByte l s q → y.mem.read8 q = x.mem.read8 q) : Tail l s h y := by
  obtain ⟨align,fit,bytes⟩ := codeLoaded_iff.mp f.text
  refine ⟨pc,live,sp,codeLoaded_iff.mpr ⟨align,fit,?_⟩,?_,perm.stack⟩
  · exact fun j hj => ⟨(keep _ (.inr ⟨j,hj,rfl⟩)).trans (bytes j hj).1,perm.fetch j hj⟩
  · exact fun j hj => (keep _ (.inl ⟨j,hj,rfl⟩)).trans (f.saved j hj)

theorem Routed.handoff (p : Routed a env tick events v) (h : Continuation a env tick)
    (copies : CopiedPacket l b i s t u xs ys) (yes : reference i = some msg)
    (live : s.status = .Running) (read : BlockAccess u .decode)
    (code : (image l s.pc).CodeLoaded s.mem)
    (endpoint : TextApart l s.pc (b.scratch+32) 32)
    (packet : TextApart l s.pc (b.scratch+8104) i.packet.size)
    (text : ∀ j < (image l s.pc).code.length,
      Frozen a env ((image l s.pc).base + BitVec.ofNat 64 j))
    (frame : ∀ j < 96, let q := s.sp-96+BitVec.ofNat 64 j
      OutsideCopies b id q ∧ Frozen a env q ∧ ∀ k < 24, q ≠ b.scratch+5472+BitVec.ofNat 64 k) :
    let r := decideRoute l v
    let w := dispatchTo l msg.destination r
    FrontRun l s.pc s t u ∧ RouteRun l s.pc v ∧ LocalRun l s.pc (.call msg.destination.edge) r ∧
      Entered l s.pc (s.sp-96) b i msg w ∧ ParentFrame l s w := by
  obtain ⟨front,loaded⟩ := copies.front live read code endpoint packet
  obtain ⟨route,last⟩ := p.route h (p.loaded loaded text)
  obtain ⟨path,next,entry⟩ := p.enter yes last
  obtain ⟨_,_,_,_,_,mem,_⟩ := p.selected.called yes l
  have saved := copies.saved (fun j hj => (frame j hj).1) read
  refine ⟨front,route,path,entry,?_,next⟩
  intro j hj
  rw [mem,reset_outside _ _ _ (frame j hj).2.2]
  exact (read8_of_cell _ (p.keep _ (frame j hj).2.1)).trans (saved j hj)

end Discv5.OnDatagram.ARM64
