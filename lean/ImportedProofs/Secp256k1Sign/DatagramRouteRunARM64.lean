import ImportedProofs.Secp256k1Sign.DatagramLandingARM64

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


open Crypto.Poly1305.ARM64 (run_append)
open private test_effect from ImportedProofs.Secp256k1Sign.DatagramSelectARM64

variable {base sp : Word} {d : Decoder} {a : Landing d l base sp b i s}
  {env : a.entry.call.Environment} {tick : Nat} {events : List InstructionObservation}

def tested (s : State) := runDecoded (testFlag false) (runDecoded resetArgs s)

def SelectRun (l : LinkLayout) (base : Word) (t : State) :=
  LocalRun l base .message t ∧ (flag t ≠ 0 → LocalRun l base .challenge (tested t))

theorem AtSite.select (a : AtSite base sp .message t)
    (code : (image l base).CodeLoaded t.mem) :
    SelectRun l base t ∧ (image l base).CodeLoaded (routed t).mem := by
  have pc : t.pc = base+144 := a.pc
  obtain ⟨start,live,stack,_,_,_,tag⟩ := reset_effect t a.access
  obtain ⟨ip,_,status,top,_⟩ := test_effect (runDecoded resetArgs t) false
  rw [tag,start,pc,BitVec.add_assoc] at ip
  simp only [Bool.false_eq_true,↓reduceIte] at ip
  have eq : runDecoded (block l .message) t = tested t := by rw [message_decoded,run_append]; rfl
  have ready : (tested t).status = .Running := status.trans (live.trans a.live)
  obtain ⟨path,mid⟩ := a.run code (eq.symm ▸ ready)
  rw [eq] at mid
  by_cases hit : flag t = 0
  · exact ⟨⟨path,fun no => False.elim (no hit)⟩,by simp only [routed,if_pos hit];exact mid⟩
  · rw [if_neg hit,BitVec.add_assoc] at ip
    have next : AtSite base sp .challenge (tested t) :=
      ⟨ip,top.trans (stack.trans a.top),ready,trivial⟩
    obtain ⟨later,last⟩ := next.run mid ((test_effect (tested t) true).2.2.1.trans ready)
    exact ⟨⟨path,fun _ => later⟩,by simp only [routed,if_neg hit];exact last⟩

def RouteRun (l : LinkLayout) (base : Word) (t : State) :=
  LocalRun l base .status t ∧ (t.readReg64 .x0 = 0#64 → SelectRun l base (checkResult l t))

theorem Routed.route (p : Routed a env tick events t) (h : Continuation a env tick)
    (code : (image l base).CodeLoaded t.mem) :
    RouteRun l base t ∧ (image l base).CodeLoaded (decideRoute l t).mem := by
  obtain ⟨pc,stack,live,_⟩ := p.run.returned
  have atTest : AtSite base sp .status t := ⟨pc,stack,live,trivial⟩
  have check := status_check l t base pc
  have ready : (runDecoded (block l .status) t).status = .Running := by rw [check];exact live
  obtain ⟨test,mid⟩ := atTest.run code ready
  by_cases good : t.readReg64 .x0 = 0#64
  · rw [if_pos good] at check
    have next : AtSite base sp .message (checkResult l t) := by
      refine ⟨?_,?_,ready,h.access events t p.run good⟩
      · rw [checkResult,check];rfl
      · rw [checkResult,check];exact stack
    obtain ⟨select,last⟩ := next.select mid
    exact ⟨⟨test,fun _ => select⟩,by simp only [decideRoute,if_pos good];exact last⟩
  · exact ⟨⟨test,fun yes => False.elim (good yes)⟩,by simp only [decideRoute,if_neg good];exact mid⟩

theorem Selected.dispatch {msg : Delivery} (p : Selected base sp b i t u)
    (code : (image l base).CodeLoaded u.mem) (yes : reference i = some msg) :
    LocalRun l base (.call msg.destination.edge) u ∧
      (image l base).CodeLoaded (dispatchTo l msg.destination u).mem := by
  have pc := p.pc
  rw [nextBlock,yes] at pc
  have call : AtSite base sp (.call msg.destination.edge) u := ⟨pc,p.stack,p.live,trivial⟩
  exact call.call code

end Discv5.OnDatagram.ARM64
