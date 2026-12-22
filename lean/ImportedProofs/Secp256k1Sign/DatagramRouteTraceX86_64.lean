import ImportedProofs.Secp256k1Sign.DatagramRouteFieldsX86_64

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
open Crypto.Poly1305.X86_64 (execute_append DataGrants)
open Discv5.PacketDecode.X86_64 (NativeEvent)

variable {base sp : Word} {d : PacketDecode.X86_64.Program} {a : Landing d l base sp b i s}
  {env : a.entry.call.Environment} {tick : Nat} {events : List NativeEvent} {A : Authority}


open Crypto.X86_64 (byteView_write64)


open Crypto.P256.PointLoad.X86_64 (parentTrace)
def routeEvents (l : LinkLayout) (t : Cpu) :=
  (parentTrace (block l .status) t,
   if t.regs.rax = 0 then parentTrace (block l .message) (checkResult l t) else [],
   if t.regs.rax = 0 then
     if flag (checkResult l t) = 0 then [] else parentTrace (block l .challenge) (checked (checkResult l t))
   else [])

theorem RouteFields.public {j : Input} {v : Cpu} (left : RouteFields l base sp b i t)
    (right : RouteFields l base sp b j v) (h : OnDatagram.Public i j) :
    routeEvents l t = routeEvents l v := by
  have code : t.regs.rax = 0 ↔ v.regs.rax = 0 := by
    rw [left.code,right.code];exact h.success
  have test := left.test.public right.test l trivial
  unfold routeEvents
  rw [test]
  by_cases ok : t.regs.rax = 0
  · have good := code.mp ok
    have pair := h.test (left.code.symm.trans ok) left.dest right.dest
    have msg := (left.reset ok).public (right.reset good) l ((left.ctx ok).trans (right.ctx good).symm)
    rw [if_pos ok,if_pos good,if_pos ok,if_pos good,msg]
    by_cases hit : flag (checkResult l t) = 0
    · rw [if_pos hit,if_pos (pair.1.mp hit)]
    · have miss := mt pair.1.mpr hit
      have stage := (left.second ok hit).public (right.second good miss) l trivial
      rw [if_neg hit,if_neg miss,stage]
  · simp only [if_neg ok,if_neg (mt code.mpr ok)]

end Discv5.OnDatagram.X86_64
