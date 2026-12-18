import Proofs.Discv5OnMessagePacketX86_64Segments
import ImportedProofs.Discv5OnMessagePacket.Ports

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

def entrySite : Port → Site
  | .session => 7
  | .decrypt => 15
  | .dispatch => 26
  | .probe => 29
  | .allocate => 37
  | .create => 42
  | .send => 46

def jumpSite : Port → Site
  | .session => 12
  | .decrypt => 20
  | .dispatch => 27
  | .probe => 33
  | .allocate => 41
  | .create => 45
  | .send => 48

def resumeSite : Port → Site
  | .session => 13
  | .decrypt => 21
  | .dispatch => 28
  | .probe => 34
  | .allocate => 42
  | .create => 46
  | .send => 49

def targetChild : Port → Child
  | .session => .session_find
  | .decrypt => .message_decrypt
  | .dispatch => .handle_message
  | .probe => .challenge_find
  | .allocate => .challenge_find
  | .create => .challenge_new
  | .send => .send_whoareyou

def prepareTrace (base : Address) : Port → List Access
  | .session => sessionArgsTrace base
  | .decrypt => decryptArgsTrace base
  | .dispatch => dispatchArgsTrace base
  | .probe => probeArgsTrace base
  | .allocate => allocateArgsTrace base
  | .create => createArgsTrace base
  | .send => sendArgsTrace base

def prepare (base : Address) (s : Cpu) : Port → Cpu
  | .session => sessionArgsState base s
  | .decrypt => decryptArgsState base s
  | .dispatch => dispatchArgsState base s
  | .probe => probeArgsState base s
  | .allocate => allocateArgsState base s
  | .create => createArgsState base s
  | .send => sendArgsState base s

structure Context (work : Address) (s : Cpu) : Prop where
  workReg : s.regs.r15 = work
  sender : s.regs.rbx = work+176
  endpoint : s.regs.rbp = work+32

def Before (work slot : Address) (s : Cpu) : Port → Prop
  | .session => s.regs.rdi = work
  | .decrypt | .create => Context work s ∧ s.regs.rax = slot
  | .send => Context work s ∧ s.regs.r12 = slot
  | _ => Context work s

def actual (s : Cpu) : List (Option Address) :=
  [some s.regs.rdi,
   some s.regs.rsi,
   some s.regs.rdx,
   some s.regs.rcx]

def Arguments (work slot : Address) (s : Cpu) (port : Port) :=
  (actual s).take (port.arguments work slot).length =
    (port.arguments work slot).map some

def InPlace (work slot : Address) (s : Cpu) (port : Port) :=
  Context work s ∧ Arguments work slot s port ∧
    (port.retainsSlot = true → s.regs.r12 = slot)

variable {initial s : Cpu} {work slot : Address}

theorem preparation (entry : SaveEntry initial) (port : Port)
    (pc : Cursor initial (entrySite port) s)
    (h : Before work slot s port) :
    let t := prepare initial.rip s port
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip port) t ∧ Cursor initial (jumpSite port) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace work slot t port := by
  cases port with
  | session =>
    change s.regs.rdi = work at h
    obtain ⟨path,last⟩ := sessionArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨h,congrArg (· + 176) h,congrArg (· + 32) h⟩,?_,by intro bad; contradiction⟩
    change [some (s.regs.rdi),some (s.regs.rdi+176),some (s.regs.rdi+32)] = [some (work),some (work+176),some (work+32)]
    simp only [h]
  | decrypt =>
    obtain ⟨ctx,value⟩ := h
    obtain ⟨path,last⟩ := decryptArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,?_,by intro; exact value⟩
    change [some (s.regs.r15+136),some (s.regs.rax+88),some (s.regs.r15+8080),some (s.regs.r15+5472)] = [some (work+136),some (slot+88),some (work+8080),some (work+5472)]
    simp only [ctx.workReg,value]
  | dispatch =>
    change Context work s at h
    obtain ⟨path,last⟩ := dispatchArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨h.workReg,h.sender,h.endpoint⟩,?_,by intro bad; contradiction⟩
    change [some (s.regs.r15)] = [some (work)]
    simp only [h.workReg]
  | probe =>
    change Context work s at h
    obtain ⟨path,last⟩ := probeArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨h.workReg,h.sender,h.endpoint⟩,?_,by intro bad; contradiction⟩
    change [some (s.regs.r15),some (s.regs.rbx),some (s.regs.rbp),some (0)] = [some (work),some (work+176),some (work+32),some (0)]
    simp only [h.workReg,h.sender,h.endpoint]
  | allocate =>
    change Context work s at h
    obtain ⟨path,last⟩ := allocateArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨h.workReg,h.sender,h.endpoint⟩,?_,by intro bad; contradiction⟩
    change [some (s.regs.r15),some (s.regs.rbx),some (s.regs.rbp),some (1)] = [some (work),some (work+176),some (work+32),some (1)]
    simp only [h.workReg,h.sender,h.endpoint]
  | create =>
    obtain ⟨ctx,value⟩ := h
    obtain ⟨path,last⟩ := createArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,?_,by intro; exact value⟩
    change [some (s.regs.r15),some (s.regs.rax)] = [some (work),some (slot)]
    simp only [ctx.workReg,value]
  | send =>
    obtain ⟨ctx,value⟩ := h
    obtain ⟨path,last⟩ := sendArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,?_,by intro; exact value⟩
    change [some (s.regs.r15),some (s.regs.r12)] = [some (work),some (slot)]
    simp only [ctx.workReg,value]

end Discv5.OnMessagePacket.X86_64
