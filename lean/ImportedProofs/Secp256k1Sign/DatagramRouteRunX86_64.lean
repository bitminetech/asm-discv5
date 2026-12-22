import ImportedProofs.Secp256k1Sign.DatagramLandingX86_64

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

def checked (s : Cpu) := execute (testFlag 0) (execute resetArgs s)

def SelectRun (A : Authority) (l : LinkLayout) (t : Cpu) :=
  LocalRun A l .message t ∧ (flag t ≠ 0 → LocalRun A l .challenge (checked t))

structure SelectGrants (A : Authority) (l : LinkLayout) (t : Cpu) : Prop where
  reset : DataGrants A (block l .message) t
  test : flag t ≠ 0 → DataGrants A (block l .challenge) (checked t)

theorem AtSite.select (a : AtSite base sp .message t)
    (code : Installed l A.executable base t) (sep : ∀ q, A.executable q → ¬A.writable q)
    (ok : SelectGrants A l t) (first : canonical (base+190) = true)
    (last : canonical (base+203) = true) :
    SelectRun A l t ∧ Installed l A.executable base (routed t) := by
  have pc : t.rip = base+137 := a.pc
  obtain ⟨start,live,_,_,stack,_,_,tag⟩ := reset_effect t a.live
  obtain ⟨ip,_,status,regs,_⟩ := flag_effect _ 0 live (by
    rw [start,pc,BitVec.add_assoc,BitVec.add_assoc]; exact first)
  rw [tag,start,pc,BitVec.add_assoc] at ip
  have eq : execute (block l .message) t = checked t := by rw [message_decoded,execute_append]; rfl
  have ready : (checked t).ms = none := status
  obtain ⟨path,mid⟩ := a.run rfl code sep ok.reset (eq.symm ▸ ready)
  rw [eq] at mid
  by_cases hit : flag t = 0
  · exact ⟨⟨path,fun no => False.elim (no hit)⟩,by simp only [routed,if_pos hit];exact mid⟩
  · rw [if_neg hit,BitVec.add_assoc] at ip
    have next : AtSite base sp .challenge (checked t) :=
      ⟨ip,by rw [checked,regs];exact stack.trans a.top,ready⟩
    have done := (flag_effect _ 1 status (by rw [ip,BitVec.add_assoc];exact last)).2.2.1
    obtain ⟨later,text⟩ := next.run rfl mid sep (ok.test hit) done
    exact ⟨⟨path,fun _ => later⟩,by simp only [routed,if_neg hit];exact text⟩

def RouteRun (A : Authority) (l : LinkLayout) (t : Cpu) :=
  LocalRun A l .status t ∧ (t.regs.rax = 0 → SelectRun A l (execute (block l .status) t))

theorem Routed.route (p : Routed a env tick events t) (h : Continuation a env tick)
    (code : Installed l A.executable base t) (sep : ∀ q, A.executable q → ¬A.writable q)
    (status : DataGrants A (block l .status) t)
    (ok : t.regs.rax = 0 → SelectGrants A l (execute (block l .status) t)) :
    RouteRun A l t ∧ Installed l A.executable base (decideRoute l t) := by
  obtain ⟨pc,stack,live,_⟩ := p.run.returned
  change t.regs.rsp = sp-8+8 at stack
  rw [BitVec.sub_add_cancel] at stack
  have atTest : AtSite base sp .status t := ⟨pc,stack,live⟩
  obtain ⟨ip,ready,regs,_⟩ := status_check l t base live pc h.exit
  obtain ⟨test,mid⟩ := atTest.run rfl code sep status ready
  by_cases good : t.regs.rax = 0
  · rw [if_pos good] at ip
    have next : AtSite base sp .message (execute (block l .status) t) :=
      ⟨ip,by rw [regs,stack],ready⟩
    obtain ⟨select,last⟩ := next.select mid sep (ok good) h.first h.last
    exact ⟨⟨test,fun _ => select⟩,by simp only [decideRoute,if_pos good];exact last⟩
  · exact ⟨⟨test,fun yes => False.elim (good yes)⟩,by simp only [decideRoute,if_neg good];exact mid⟩

theorem Selected.dispatch {msg : Delivery} (p : Selected base sp b i t u)
    (code : Installed l A.executable base u) (sep : ∀ q, A.executable q → ¬A.writable q)
    (push : Push A sp) (hit : canonical (target l base msg.destination.edge) = true)
    (yes : reference i = some msg) :
    CallRun A l base msg.destination.edge u ∧
      Installed l A.executable base (dispatchTo l msg.destination u) := by
  have pc := p.pc
  rw [nextBlock,yes] at pc
  have call : AtSite base sp (.call msg.destination.edge) u := ⟨pc,p.stack,p.live⟩
  exact call.call code sep push hit

end Discv5.OnDatagram.X86_64
