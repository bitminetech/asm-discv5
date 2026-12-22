import ImportedProofs.Secp256k1Sign.DatagramDecisionTrace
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


open Crypto.Poly1305.ARM64 (run_append)
open private test_effect from ImportedProofs.Secp256k1Sign.DatagramSelectARM64

variable {base sp : Word} {d : Decoder} {a : Landing d l base sp b i s}
  {env : a.entry.call.Environment} {tick : Nat} {events : List InstructionObservation}


structure RouteFields (l : LinkLayout) (base sp : Word) (b : Buffers) (i : Input) (t : State) : Prop where
  test : AtSite base sp .status t
  code : t.readReg64 .x0 = status i
  reset : t.readReg64 .x0 = 0 → AtSite base sp .message (checkResult l t)
  ctx : t.readReg64 .x0 = 0 → incoming (checkResult l t) = b.scratch
  dest : ∀ d, reference i = some d → fromFlag (flag (checkResult l t)) = d.destination
  second : t.readReg64 .x0 = 0 → flag (checkResult l t) ≠ 0 →
    AtSite base sp .challenge (tested (checkResult l t))
  value : t.readReg64 .x0 = 0 →
    (tested (checkResult l t)).readReg64 .x21 = flag (checkResult l t)
  last : ∀ d, reference i = some d → AtSite base sp (.call d.destination.edge) (decideRoute l t)

theorem AtSite.test_result {v : State} (h : AtSite base sp .message v) :
    ((flag v ≠ 0 → AtSite base sp .challenge (tested v)) ∧
      (tested v).readReg64 .x21 = flag v) := by
  have pc : v.pc = base+144 := h.pc
  obtain ⟨start,live,stack,_,_,_,tag⟩ := reset_effect v h.access
  obtain ⟨ip,_,ok,top,_,_,val⟩ := test_effect (runDecoded resetArgs v) false
  refine ⟨fun miss => ?_,val.trans tag⟩
  rw [tag,start,pc,BitVec.add_assoc] at ip
  simp only [Bool.false_eq_true,↓reduceIte,if_neg miss,BitVec.add_assoc] at ip
  exact ⟨ip,top.trans (stack.trans h.top),ok.trans (live.trans h.live),trivial⟩

theorem Routed.fields (p : Routed a env tick events t) (h : Continuation a env tick) :
    RouteFields l base sp b i t := by
  obtain ⟨pc,stack,live,code,reg,tag⟩ := p.run.returned
  have eq := status_check l t base pc
  change checkResult l t = _ at eq
  have enter (ok : t.readReg64 .x0 = 0) : checkResult l t = t.setPC (base+144) := by
    rw [eq,if_pos (show t.readReg64 .x0 = 0#64 from ok)]
  have resetSite (ok : t.readReg64 .x0 = 0) : AtSite base sp .message (checkResult l t) :=
    ⟨by rw [enter ok];rfl,by rw [enter ok];exact stack,by rw [enter ok];exact live,
      h.access events t p.run ok⟩
  have ctx : incoming t = b.scratch := reg.trans a.ctx
  refine ⟨⟨pc,stack,live,trivial⟩,code,resetSite,fun ok => ?_,?_,
    fun ok => (AtSite.test_result (resetSite ok)).1,fun ok => (AtSite.test_result (resetSite ok)).2,?_⟩
  · rw [enter ok];exact ctx
  · intro msg yes
    have empty : emptyMessage t = reset t.mem (incoming t) := by
      simp only [emptyMessage,reset,writePrefix,BitVec.add_assoc]
      rfl
    rw [enter (code.trans (success_status yes))]
    change fromFlag (flag t) = _
    rw [flag,empty,reset_flag,ctx]
    exact tag.select yes
  · intro msg yes
    have dst := p.selected.pc
    rw [nextBlock,yes] at dst
    exact ⟨dst,p.selected.stack,p.selected.live,trivial⟩

end Discv5.OnDatagram.ARM64
