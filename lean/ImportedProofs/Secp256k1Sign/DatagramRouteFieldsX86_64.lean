import ImportedProofs.Secp256k1Sign.DatagramDecisionTrace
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


open Crypto.X86_64 (byteView_write64)

def checkResult (l : LinkLayout) (s : Cpu) := execute (block l .status) s

structure RouteFields (l : LinkLayout) (base sp : Word) (b : Buffers) (i : Input) (t : Cpu) : Prop where
  test : AtSite base sp .status t
  code : t.regs.rax = status i
  reset : t.regs.rax = 0 → AtSite base sp .message (checkResult l t)
  ctx : t.regs.rax = 0 → (checkResult l t).regs.r15 = b.scratch
  dest : ∀ d, reference i = some d → fromFlag (flag (checkResult l t)) = d.destination
  second : t.regs.rax = 0 → flag (checkResult l t) ≠ 0 →
    AtSite base sp .challenge (checked (checkResult l t))
  last : AtSite base sp (nextBlock i) (decideRoute l t)

theorem AtSite.test_result {v : Cpu} (a : AtSite base sp .message v)
    (first : canonical (base+190) = true) (miss : flag v ≠ 0) :
    AtSite base sp .challenge (checked v) := by
  have pc : v.rip = base+137 := a.pc
  obtain ⟨start,live,_,_,stack,_,_,tag⟩ := reset_effect v a.live
  obtain ⟨ip,_,ok,regs,_⟩ := flag_effect _ 0 live (by
    rw [start,pc,BitVec.add_assoc,BitVec.add_assoc]; exact first)
  rw [tag,start,pc,BitVec.add_assoc,if_neg miss,BitVec.add_assoc] at ip
  exact ⟨ip,by rw [checked,regs];exact stack.trans a.top,ok⟩

theorem Routed.fields (p : Routed a env tick events t) (h : Continuation a env tick) :
    RouteFields l base sp b i t := by
  obtain ⟨pc,stack,live,code,reg,tag⟩ := p.run.returned
  change t.regs.rsp = sp-8+8 at stack
  rw [BitVec.sub_add_cancel] at stack
  obtain ⟨ip,ok,regs,mem,_⟩ := status_check l t base live pc h.exit
  have resetSite (good : t.regs.rax = 0) : AtSite base sp .message (checkResult l t) :=
    ⟨by rw [if_pos good] at ip;exact ip,by rw [checkResult,regs];exact stack,ok⟩
  have ctx : (checkResult l t).regs.r15 = b.scratch := by
    rw [checkResult,regs];exact reg.trans a.ctx
  refine ⟨⟨pc,stack,live⟩,code,resetSite,fun _ => ctx,?_,
    fun good => (resetSite good).test_result h.first,⟨p.selected.pc,p.selected.stack,p.selected.live⟩⟩
  intro msg yes
  let v := checkResult l t
  have empty : byteView (emptyMessage v) = reset (byteView v.mem) (v.regs.get .r15) := by
    simp only [emptyMessage,byteView_write64,reset,writePrefix,BitVec.add_assoc]
    rfl
  have root : v.regs.get .r15 = b.scratch := ctx
  change fromFlag (flag v) = _
  rw [flag,byteView_read64,empty,reset_flag,root]
  have memory : v.mem = t.mem := mem
  rw [memory]
  exact tag.select yes

end Discv5.OnDatagram.X86_64
