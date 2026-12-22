import ImportedProofs.Secp256k1Sign.DatagramSavedARM64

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

def Frozen (a : Landing d l s.pc (s.sp-96) b i (toDecoder l u))
    (env : a.entry.call.Environment) (q : Word) :=
  ¬a.entry.call.scope.exclusive q ∧
    ∀ j cpu, (env.advance j cpu).mem.cells q = cpu.mem.cells q

theorem Routed.keep (p : Routed a env tick events v) (q : Word) (h : Frozen a env q) :
    v.mem.cells q = (toDecoder l u).mem.cells q :=
  decoder_frame p.run.ran p.run.safe q h.1 h.2

theorem Routed.loaded (p : Routed a env tick events v)
    (code : (image l s.pc).CodeLoaded (toDecoder l u).mem)
    (text : ∀ j < (image l s.pc).code.length,
      Frozen a env ((image l s.pc).base + BitVec.ofNat 64 j)) :
    (image l s.pc).CodeLoaded v.mem := by
  obtain ⟨align,fit,data⟩ := codeLoaded_iff.mp code
  refine codeLoaded_iff.mpr ⟨align,fit,?_⟩
  intro j hj
  simpa only [Memory.read8,Memory.perm,Memory.isLazyFree,p.keep _ (text j hj)] using data j hj

theorem Routed.drop (p : Routed a env tick events v) (h : Continuation a env tick)
    (copies : CopiedPacket l b i s t u xs ys) (bad : reference i = none)
    (live : s.status = .Running) (read : BlockAccess u .decode)
    (code : (image l s.pc).CodeLoaded s.mem)
    (endpoint : TextApart l s.pc (b.scratch+32) 32)
    (packet : TextApart l s.pc (b.scratch+8104) i.packet.size)
    (text : ∀ j < (image l s.pc).code.length,
      Frozen a env ((image l s.pc).base + BitVec.ofNat 64 j))
    (frame : ∀ j < 96, let q := s.sp-96+BitVec.ofNat 64 j
      OutsideCopies b id q ∧ Frozen a env q)
    (aligned : (s.sp-96) &&& 15#64 = 0#64)
    (access : ∀ j : Fin 12, v.mem.canRead (s.sp-96 + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    let w := decideRoute l v
    let z := runDecoded (block l .exit) w
    FrontRun l s.pc s t u ∧ RouteRun l s.pc v ∧ LocalRun l s.pc .exit w ∧
      RecordBuild.ARM64.Returned s z ∧ z.mem = v.mem := by
  obtain ⟨front,loaded⟩ := copies.front live read code endpoint packet
  obtain ⟨route,last⟩ := p.route h (p.loaded loaded text)
  obtain ⟨ip,mem⟩ := p.dropped bad
  have top := p.selected.stack
  have saved := copies.saved (fun j hj => (frame j hj).1) read
  have stack : RecordChange.ARM64.StackSaved s (decideRoute l v) := by
    intro j hj
    rw [mem]
    exact (read8_of_cell _ (p.keep _ (frame j hj).2)).trans (saved j hj)
  obtain ⟨path,abi,keep⟩ := finish copies.start.frame ip top p.selected.live
    (by rw [top];exact aligned) (by rw [mem,top];exact access) stack last
  exact ⟨front,route,path,abi,keep.trans mem⟩

end Discv5.OnDatagram.ARM64
