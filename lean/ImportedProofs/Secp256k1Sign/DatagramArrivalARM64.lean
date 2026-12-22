import ImportedProofs.Secp256k1Sign.DatagramHandlersARM64
import ImportedProofs.Secp256k1Sign.DatagramRouteRunARM64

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


variable {base sp : Word} {d : Decoder} {a : Landing d l base sp b i s}
  {env : a.entry.call.Environment} {tick : Nat} {events : List InstructionObservation}

variable {msg : Delivery}

structure Entered (l : LinkLayout) (base sp : Word) (b : Buffers) (i : Input)
    (msg : Delivery) (u : State) : Prop where
  data : Delivered b i msg u.mem
  pc : u.pc = target l base msg.destination.edge
  arg : u.readReg64 .x0 = b.scratch
  context : u.readReg64 (.gpr 28) = b.scratch
  stack : u.sp = sp
  back : Bucket.ARM64.continuation u = resume base msg.destination
  live : u.status = .Running

theorem Routed.enter (p : Routed a env tick events t) (yes : reference i = some msg)
    (code : (image l base).CodeLoaded (decideRoute l t).mem) :
    let v := dispatchTo l msg.destination (decideRoute l t)
    LocalRun l base (.call msg.destination.edge) (decideRoute l t) ∧ (image l base).CodeLoaded v.mem ∧
    Entered l base sp b i msg v := by
  obtain ⟨path,next⟩ := p.selected.dispatch code yes
  obtain ⟨pc,arg,ctx,stack,back,_,live⟩ := p.selected.called yes l
  exact ⟨path,next,p.delivered msg yes,pc,arg,ctx,stack,back,live⟩

theorem Entered.returned (a : Entered l base sp b i msg u) (h : OnPing.ARM64.Returned u t) :
    t.pc = resume base msg.destination ∧ t.sp = sp ∧
    rejoin l msg.destination t = {t with pc := base+216} := by
  have pc := h.pc.trans a.back
  refine ⟨pc,?_,rejoin_effect l base msg.destination t pc⟩
  exact h.sp.trans a.stack

end Discv5.OnDatagram.ARM64
