import Proofs.Discv5OnMessagePacketARM64Segments
import ImportedProofs.Discv5OnMessagePacket.Ports

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

def entrySite : Port → Site
  | .session => 7
  | .decrypt => 14
  | .dispatch => 26
  | .probe => 29
  | .allocate => 36
  | .create => 41
  | .send => 45

def jumpSite : Port → Site
  | .session => 12
  | .decrypt => 21
  | .dispatch => 27
  | .probe => 33
  | .allocate => 40
  | .create => 44
  | .send => 47

def resumeSite : Port → Site
  | .session => 13
  | .decrypt => 22
  | .dispatch => 28
  | .probe => 34
  | .allocate => 41
  | .create => 45
  | .send => 48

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

def prepare (base : Address) (s : State) : Port → State
  | .session => sessionArgsState base s
  | .decrypt => decryptArgsState base s
  | .dispatch => dispatchArgsState base s
  | .probe => probeArgsState base s
  | .allocate => allocateArgsState base s
  | .create => createArgsState base s
  | .send => sendArgsState base s

structure Context (work : Address) (s : State) : Prop where
  workReg : s.readReg64 (.gpr 28) = work
  sender : s.readReg64 (.gpr 19) = work+176
  endpoint : s.readReg64 (.gpr 20) = work+32

def Before (work slot : Address) (s : State) : Port → Prop
  | .session => s.readReg64 (.gpr 0) = work
  | .decrypt | .create => Context work s ∧ s.readReg64 (.gpr 0) = slot
  | .send => Context work s ∧ s.readReg64 (.gpr 21) = slot
  | _ => Context work s

def actual (s : State) : List (Option Address) :=
  [some (s.readReg64 (.gpr 0)),
   some (s.readReg64 (.gpr 1)),
   some (s.readReg64 (.gpr 2)),
   some (s.readReg64 (.gpr 3))]

def Arguments (work slot : Address) (s : State) (port : Port) :=
  (actual s).take (port.arguments work slot).length =
    (port.arguments work slot).map some

def InPlace (work slot : Address) (s : State) (port : Port) :=
  Context work s ∧ Arguments work slot s port ∧
    (port.retainsSlot = true → s.readReg64 (.gpr 21) = slot)

variable {initial s : State} {work slot : Address}

theorem preparation (entry : SaveEntry initial) (port : Port)
    (pc : Cursor initial (entrySite port) s)
    (h : Before work slot s port) :
    let t := prepare initial.pc s port
    Replay initial.pc (continuation initial) s (prepareTrace initial.pc port) t ∧ Cursor initial (jumpSite port) t ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧
    InPlace work slot t port := by
  cases port with
  | session =>
    change s.readReg64 (.gpr 0) = work at h
    obtain ⟨path,last⟩ := sessionArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨h,congrArg (· + 176) h,congrArg (· + 32) h⟩,?_,by intro bad; contradiction⟩
    change [some (s.readReg64 (.gpr 0)),some (s.readReg64 (.gpr 0)+176),some (s.readReg64 (.gpr 0)+32)] = [some (work),some (work+176),some (work+32)]
    simp only [h]
  | decrypt =>
    obtain ⟨ctx,value⟩ := h
    obtain ⟨path,last⟩ := decryptArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,?_,by intro; exact value⟩
    change [some (s.readReg64 (.gpr 28)+136),some (s.readReg64 (.gpr 0)+88),some (s.readReg64 (.gpr 28)+8080),some (s.readReg64 (.gpr 28)+5472)] = [some (work+136),some (slot+88),some (work+8080),some (work+5472)]
    simp only [ctx.workReg,value]
  | dispatch =>
    change Context work s at h
    obtain ⟨path,last⟩ := dispatchArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨h.workReg,h.sender,h.endpoint⟩,?_,by intro bad; contradiction⟩
    change [some (s.readReg64 (.gpr 28))] = [some (work)]
    simp only [h.workReg]
  | probe =>
    change Context work s at h
    obtain ⟨path,last⟩ := probeArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨h.workReg,h.sender,h.endpoint⟩,?_,by intro bad; contradiction⟩
    change [some (s.readReg64 (.gpr 28)),some (s.readReg64 (.gpr 19)),some (s.readReg64 (.gpr 20)),some (0)] = [some (work),some (work+176),some (work+32),some (0)]
    simp only [h.workReg,h.sender,h.endpoint]
  | allocate =>
    change Context work s at h
    obtain ⟨path,last⟩ := allocateArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨h.workReg,h.sender,h.endpoint⟩,?_,by intro bad; contradiction⟩
    change [some (s.readReg64 (.gpr 28)),some (s.readReg64 (.gpr 19)),some (s.readReg64 (.gpr 20)),some (1)] = [some (work),some (work+176),some (work+32),some (1)]
    simp only [h.workReg,h.sender,h.endpoint]
  | create =>
    obtain ⟨ctx,value⟩ := h
    obtain ⟨path,last⟩ := createArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,?_,by intro; exact value⟩
    change [some (s.readReg64 (.gpr 28)),some (s.readReg64 (.gpr 0))] = [some (work),some (slot)]
    simp only [ctx.workReg,value]
  | send =>
    obtain ⟨ctx,value⟩ := h
    obtain ⟨path,last⟩ := sendArgs_run entry pc
    refine ⟨path,last,rfl,rfl,?_⟩
    refine ⟨⟨ctx.workReg,ctx.sender,ctx.endpoint⟩,?_,by intro; exact value⟩
    change [some (s.readReg64 (.gpr 28)),some (s.readReg64 (.gpr 21))] = [some (work),some (slot)]
    simp only [ctx.workReg,value]

end Discv5.OnMessagePacket.ARM64
