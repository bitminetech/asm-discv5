import ImportedProofs.Secp256k1Sign.DatagramHandlersX86_64
import ImportedProofs.Secp256k1Sign.DatagramRouteRunX86_64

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

variable {msg : Delivery}

structure Entered (l : LinkLayout) (base sp : Word) (b : Buffers) (i : Input)
    (msg : Delivery) (u : Cpu) : Prop where
  data : Delivered b i msg (byteView u.mem)
  pc : u.rip = target l base msg.destination.edge
  arg : u.regs.rdi = b.scratch
  context : u.regs.r15 = b.scratch
  stack : u.regs.rsp = sp-8
  back : NodeAdd.X86_64.continuation u = resume base msg.destination
  live : u.ms = none

theorem Routed.enter (p : Routed a env tick events t) (yes : reference i = some msg)
    (h : Continuation a env tick)
    (code : Installed l A.executable base (decideRoute l t))
    (sep : ∀ q, A.executable q → ¬A.writable q) (push : Push A sp) :
    let v := dispatchTo l msg.destination (decideRoute l t)
    CallRun A l base msg.destination.edge (decideRoute l t) ∧ Installed l A.executable base v ∧
    Entered l base sp b i msg v := by
  obtain ⟨path,next⟩ := p.selected.dispatch code sep push (h.hit _) yes
  obtain ⟨pc,arg,ctx,stack,back,_,live,_⟩ := p.selected.called yes (h.hit _)
  exact ⟨path,next,p.delivered msg yes,pc,arg,ctx,stack,back,live⟩

theorem Entered.returned (a : Entered l base sp b i msg u) (h : OnPing.X86_64.Returned u t)
    (exit : canonical (base+208) = true) :
    t.rip = resume base msg.destination ∧ t.regs.rsp = sp ∧
    rejoin l msg.destination t = {t with rip := base+208} := by
  have pc := h.pc.trans a.back
  refine ⟨pc,?_,rejoin_effect l base msg.destination t pc h.running exit⟩
  rw [h.sp,a.stack]; exact BitVec.sub_add_cancel _ _

end Discv5.OnDatagram.X86_64
