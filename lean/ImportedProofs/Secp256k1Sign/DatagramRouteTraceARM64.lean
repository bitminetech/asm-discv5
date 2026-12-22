import ImportedProofs.Secp256k1Sign.DatagramRouteFieldsARM64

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



def routeEvents (l : LinkLayout) (t : State) :=
  (decodedEvents (block l .status) t,
   if t.readReg64 .x0 = 0 then decodedEvents (block l .message) (checkResult l t) else [],
   if t.readReg64 .x0 = 0 then
     if flag (checkResult l t) = 0 then [] else decodedEvents (block l .challenge) (tested (checkResult l t))
   else [])

theorem RouteFields.public {j : Input} {v : State} (left : RouteFields l base sp b i t)
    (right : RouteFields l base sp b j v) (h : OnDatagram.Public i j) :
    routeEvents l t = routeEvents l v := by
  have code : t.readReg64 .x0 = 0 ↔ v.readReg64 .x0 = 0 := by
    rw [left.code,right.code];exact h.success
  have test := left.test.public right.test l code
  unfold routeEvents
  rw [test]
  by_cases ok : t.readReg64 .x0 = 0
  · have good := code.mp ok
    have pair := h.test (left.code.symm.trans ok) left.dest right.dest
    have msg := (left.reset ok).public (right.reset good) l
      ⟨(left.ctx ok).trans (right.ctx good).symm,pair.1⟩
    rw [if_pos ok,if_pos good,if_pos ok,if_pos good,msg]
    by_cases hit : flag (checkResult l t) = 0
    · rw [if_pos hit,if_pos (pair.1.mp hit)]
    · have miss := mt pair.1.mpr hit
      have stage := (left.second ok hit).public (right.second good miss) l (by
        change (tested (checkResult l t)).readReg64 .x21 = 1 ↔ (tested (checkResult l v)).readReg64 .x21 = 1
        rw [left.value ok,right.value good];exact pair.2)
      rw [if_neg hit,if_neg miss,stage]
  · simp only [if_neg ok,if_neg (mt code.mpr ok)]

end Discv5.OnDatagram.ARM64
