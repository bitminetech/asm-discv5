import Proofs.Discv5OnMessagePacketRISCV64Segments
import ImportedProofs.Discv5OnMessagePacket.Ports

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

def entrySite : Port → SiteIndex
  | .session => 14
  | .decrypt => 21
  | .dispatch => 35
  | .probe => 38
  | .allocate => 45
  | .create => 50
  | .send => 54

def jumpSite : Port → SiteIndex
  | .session => 19
  | .decrypt => 30
  | .dispatch => 36
  | .probe => 42
  | .allocate => 49
  | .create => 53
  | .send => 56

def resumeSite : Port → SiteIndex
  | .session => 20
  | .decrypt => 31
  | .dispatch => 37
  | .probe => 43
  | .allocate => 50
  | .create => 54
  | .send => 57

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

def prepare (base work slot : Address) (s : Machine) : Port → Machine
  | .session => sessionArgsState base work s
  | .decrypt => decryptArgsState base slot work s
  | .dispatch => dispatchArgsState base work s
  | .probe => probeArgsState base work (work+176) (work+32) s
  | .allocate => allocateArgsState base work (work+176) (work+32) s
  | .create => createArgsState base slot work s
  | .send => sendArgsState base work slot s

structure Context (work : Address) (s : Machine) : Prop where
  workReg : s.regs.get? .x26 = some (work)
  sender : s.regs.get? .x9 = some (work+176)
  endpoint : s.regs.get? .x18 = some (work+32)

def Before (work slot : Address) (s : Machine) : Port → Prop
  | .session => s.regs.get? .x10 = some (work)
  | .decrypt | .create => Context work s ∧ s.regs.get? .x10 = some (slot)
  | .send => Context work s ∧ s.regs.get? .x19 = some (slot)
  | _ => Context work s

def actual (s : Machine) : List (Option Address) :=
  [s.regs.get? .x10,
   s.regs.get? .x11,
   s.regs.get? .x12,
   s.regs.get? .x13]

def Arguments (work slot : Address) (s : Machine) (port : Port) :=
  (actual s).take (port.arguments work slot).length =
    (port.arguments work slot).map some

def InPlace (work slot : Address) (s : Machine) (port : Port) :=
  Context work s ∧ Arguments work slot s port ∧
    (port.retainsSlot = true → s.regs.get? .x19 = some (slot))

variable {p : Placement} {base stop : Address} {s : Machine} {work slot : Address}

theorem preparation (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (port : Port)
    (pc : s.regs.get? .PC = some (sitePC base (entrySite port)))
    (h : Before work slot s port) :
    let t := prepare base work slot s port
    BodyReplay base stop s (prepareTrace base port) t ∧ t.regs.get? .PC = some (sitePC base (jumpSite port)) ∧
    t.mem = s.mem ∧ Kept s t ∧
    InPlace work slot t port := by
  cases port with
  | session =>
    change s.regs.get? .x10 = some (work) at h
    obtain ⟨path,last⟩ := sessionArgs_run region pc h
    refine ⟨path,read_put _ _ _,rfl,last,?_⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,Port.retainsSlot,prepare,
        sessionArgsState,advance_here,advance_other] <;>
      first | rfl | exact h | exact h.workReg | exact h.sender | exact h.endpoint |
        exact ctx.workReg | exact ctx.sender | exact ctx.endpoint | (rw [h]; rfl) |
        (intro; first | contradiction | exact value | trivial)
  | decrypt =>
    obtain ⟨ctx,value⟩ := h
    obtain ⟨path,last⟩ := decryptArgs_run region pc value ctx.workReg
    refine ⟨path,read_put _ _ _,rfl,last,?_⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,Port.retainsSlot,prepare,
        decryptArgsState,advance_here,advance_other] <;>
      first | rfl | exact h | exact h.workReg | exact h.sender | exact h.endpoint |
        exact ctx.workReg | exact ctx.sender | exact ctx.endpoint | (rw [h]; rfl) |
        (intro; first | contradiction | exact value | trivial)
  | dispatch =>
    change Context work s at h
    obtain ⟨path,last⟩ := dispatchArgs_run region pc h.workReg
    refine ⟨path,read_put _ _ _,rfl,last,?_⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,Port.retainsSlot,prepare,
        dispatchArgsState,advance_here,advance_other] <;>
      first | rfl | exact h | exact h.workReg | exact h.sender | exact h.endpoint |
        exact ctx.workReg | exact ctx.sender | exact ctx.endpoint | (rw [h]; rfl) |
        (intro; first | contradiction | exact value | trivial)
  | probe =>
    change Context work s at h
    obtain ⟨path,last⟩ := probeArgs_run region pc h.workReg h.sender h.endpoint
    refine ⟨path,read_put _ _ _,rfl,last,?_⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,Port.retainsSlot,prepare,
        probeArgsState,advance_here,advance_other] <;>
      first | rfl | exact h | exact h.workReg | exact h.sender | exact h.endpoint |
        exact ctx.workReg | exact ctx.sender | exact ctx.endpoint | (rw [h]; rfl) |
        (intro; first | contradiction | exact value | trivial)
  | allocate =>
    change Context work s at h
    obtain ⟨path,last⟩ := allocateArgs_run region pc h.workReg h.sender h.endpoint
    refine ⟨path,read_put _ _ _,rfl,last,?_⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,Port.retainsSlot,prepare,
        allocateArgsState,advance_here,advance_other] <;>
      first | rfl | exact h | exact h.workReg | exact h.sender | exact h.endpoint |
        exact ctx.workReg | exact ctx.sender | exact ctx.endpoint | (rw [h]; rfl) |
        (intro; first | contradiction | exact value | trivial)
  | create =>
    obtain ⟨ctx,value⟩ := h
    obtain ⟨path,last⟩ := createArgs_run region pc value ctx.workReg
    refine ⟨path,read_put _ _ _,rfl,last,?_⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,Port.retainsSlot,prepare,
        createArgsState,advance_here,advance_other] <;>
      first | rfl | exact h | exact h.workReg | exact h.sender | exact h.endpoint |
        exact ctx.workReg | exact ctx.sender | exact ctx.endpoint | (rw [h]; rfl) |
        (intro; first | contradiction | exact value | trivial)
  | send =>
    obtain ⟨ctx,value⟩ := h
    obtain ⟨path,last⟩ := sendArgs_run region pc ctx.workReg value
    refine ⟨path,read_put _ _ _,rfl,last,?_⟩
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,Port.retainsSlot,prepare,
        sendArgsState,advance_here,advance_other] <;>
      first | rfl | exact h | exact h.workReg | exact h.sender | exact h.endpoint |
        exact ctx.workReg | exact ctx.sender | exact ctx.endpoint | (rw [h]; rfl) |
        (intro; first | contradiction | exact value | trivial)

end Discv5.OnMessagePacket.RISCV64
