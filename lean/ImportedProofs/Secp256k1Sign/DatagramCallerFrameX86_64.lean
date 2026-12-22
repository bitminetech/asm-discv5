import ImportedProofs.Secp256k1Sign.DatagramDropX86_64
import ImportedProofs.Secp256k1Sign.DatagramTailX86_64
import ImportedProofs.Secp256k1Sign.DatagramArrivalX86_64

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


def ParentByte (l : LinkLayout) (s : Cpu) (q : Word) : Prop :=
  (∃ j < 56, q = savedBase s + BitVec.ofNat 64 j) ∨
  ∃ j < (bytes l).length, q = s.rip + BitVec.ofNat 64 j

structure ParentFrame (A : Authority) (l : LinkLayout) (s x : Cpu) : Prop where
  saved : RecordBuild.X86_64.Saved s x
  text : Installed l A.executable s.rip x

structure ExitAccess (A : Authority) (l : LinkLayout) (s : Cpu) (h : Handler) (y : Cpu) : Prop where
  exit : canonical (s.rip+208) = true
  branch : ReturnGrants A l y h
  read : DataGrants A (block l .exit) (rejoin l h y)

variable {x y : Cpu} {msg : Delivery}

theorem ParentFrame.tail {h : Handler} (frame : ParentFrame A l s x)
    (pc : y.rip = resume s.rip h) (live : y.ms = none) (sp : y.regs.rsp = s.regs.rsp-56)
    (perm : ExitAccess A l s h y)
    (keep : ∀ q, ParentByte l s q → y.mem.read q = x.mem.read q) : Tail A l s h y := by
  refine ⟨pc,live,sp,⟨frame.text.fit,?_,frame.text.executable⟩,?_,perm.exit,perm.branch,perm.read⟩
  · exact fun j hj => (keep _ (.inr ⟨j,hj,rfl⟩)).trans (frame.text.loaded j hj)
  · exact fun j hj => (keep _ (.inl ⟨j,hj,rfl⟩)).trans (frame.saved j hj)

theorem Routed.handoff (p : Routed a env tick events v) (h : Continuation a env tick)
    (copies : CopiedPacket l b i f g s t u xs ys) (yes : reference i = some msg)
    (ok : FrontGrants A l s t u) (hit : canonical (target l s.rip .packetDecode) = true)
    (code : Installed l A.executable s.rip s)
    (endpoint : TextApart l s.rip (b.scratch+32) 32)
    (packet : TextApart l s.rip (b.scratch+8104) i.packet.size)
    (text : ∀ j < (bytes l).length, Frozen a env (s.rip + BitVec.ofNat 64 j))
    (frame : ∀ j < 56, let q := savedBase s + BitVec.ofNat 64 j
      OutsideCopies b id q ∧ Frozen a env q ∧ ∀ k < 24, q ≠ b.scratch+5472+BitVec.ofNat 64 k)
    (test : DataGrants A (block l .status) v)
    (select : SelectGrants A l (execute (block l .status) v))
    (push : Push A (s.regs.rsp-64+8)) :
    let r := decideRoute l v
    let w := dispatchTo l msg.destination r
    FrontRun A l s.rip s t u ∧ RouteRun A l v ∧ CallRun A l s.rip msg.destination.edge r ∧
      Entered l s.rip (s.regs.rsp-56) b i msg w ∧ ParentFrame A l s w := by
  obtain ⟨front,loaded⟩ := copies.front ok hit code endpoint packet
  obtain ⟨route,last⟩ := p.route h (p.loaded loaded text) ok.sep test (fun _ => select)
  obtain ⟨path,next,entry⟩ := p.enter yes h last ok.sep push
  obtain ⟨_,_,_,_,_,mem,_,_⟩ := p.selected.called yes (h.hit _)
  have top : s.regs.rsp-64+8 = s.regs.rsp-56 := by bv_omega
  rw [top] at entry
  have saved := copies.saved (fun j hj => (frame j hj).1) hit
  refine ⟨front,route,path,entry,?_,next⟩
  intro j hj
  rw [mem,BitVec.add_sub_cancel,store64_outside _ _ _ _ (saved_off s j hj)]
  have body := p.selected.mem
  rw [afterStatus,yes] at body
  rw [← byte_reader,body,reset_outside _ _ _ (frame j hj).2.2,byte_reader]
  exact (p.keep _ (frame j hj).2.1).trans (saved j hj)

end Discv5.OnDatagram.X86_64
