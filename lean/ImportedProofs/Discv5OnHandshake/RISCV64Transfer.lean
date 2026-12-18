import ImportedProofs.Discv5OnHandshake.RISCV64Data
import ImportedProofs.Discv5OnHandshake.Ports

namespace Discv5.OnHandshake.RISCV64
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
  | .probe => 16
  | .decode => 32
  | .equal => 38
  | .node => 50
  | .verify => 55
  | .sender => 70
  | .recipient => 76
  | .derive => 79
  | .openMessage => 90
  | .put => 102
  | .add => 114
  | .dispatch => 120

def jumpSite : Port → SiteIndex
  | .probe => 20
  | .decode => 36
  | .equal => 43
  | .node => 52
  | .verify => 62
  | .sender => 75
  | .recipient => 78
  | .derive => 88
  | .openMessage => 100
  | .put => 111
  | .add => 119
  | .dispatch => 121

def resumeSite : Port → SiteIndex
  | .probe => 21
  | .decode => 37
  | .equal => 44
  | .node => 53
  | .verify => 63
  | .sender => 76
  | .recipient => 79
  | .derive => 89
  | .openMessage => 101
  | .put => 112
  | .add => 120
  | .dispatch => 122

def targetChild : Port → Child
  | .probe => .challenge_find
  | .decode => .enr_decode
  | .equal => .equal
  | .node => .node_find
  | .verify => .id_verify
  | .sender => .copy
  | .recipient => .copy
  | .derive => .derive_keys
  | .openMessage => .message_decrypt
  | .put => .session_put
  | .add => .node_add
  | .dispatch => .handle_message

def prepareTrace (base : Address) : Port → List Access
  | .probe => probeArgsTrace base
  | .decode => decodeArgsTrace base
  | .equal => equalArgsTrace base
  | .node => nodeArgsTrace base
  | .verify => verifyArgsTrace base
  | .sender => senderArgsTrace base
  | .recipient => recipientArgsTrace base
  | .derive => deriveArgsTrace base
  | .openMessage => openArgsTrace base
  | .put => putArgsTrace base
  | .add => addArgsTrace base
  | .dispatch => dispatchArgsTrace base

def prepare (base : Address) (q : Pointers) (s : Machine) : Port → Machine
  | .probe => probeArgsState base q.work s
  | .decode => decodeArgsState base q.work s
  | .equal => equalArgsState base q.work (q.work+176) s
  | .node => nodeArgsState base q.work (q.work+176) s
  | .verify => verifyArgsState base q.key q.slot q.work q.state s
  | .sender => senderArgsState base q.work (q.work+176) s
  | .recipient => recipientArgsState base q.state s
  | .derive => deriveArgsState base q.state q.work q.slot s
  | .openMessage => openArgsState base q.work s
  | .put => putArgsState base q.work (q.work+176) s
  | .add => addArgsState base q.work s
  | .dispatch => dispatchArgsState base q.work s

structure Held (q : Pointers) (s : Machine) : Prop where
  work : s.regs.get? .x26 = some (q.work)
  state : s.regs.get? .x19 = some (q.state)
  slot : s.regs.get? .x9 = some (q.slot)
  key : s.regs.get? .x18 = some (q.key)
  flag : s.regs.get? .x21 = some (q.flag)

structure Context (q : Pointers) (s : Machine) : Prop extends Held q s where
  sender : s.regs.get? .x20 = some ((q.work+176))

def Before (q : Pointers) (s : Machine) : Port → Prop
  | .probe => Held q s ∧ s.regs.get? .x10 = some (q.work)
  | .decode => Context q s ∧ s.regs.get? .x11 = some (q.work+13536)
  | .recipient => Context q s ∧ s.regs.get? .x10 = some (q.work+11056)
  | _ => Context q s

def actual (s : Machine) : List (Option Address) :=
  [s.regs.get? .x10,
   s.regs.get? .x11,
   s.regs.get? .x12,
   s.regs.get? .x13,
   s.regs.get? .x14]

def Arguments (q : Pointers) (s : Machine) (port : Port) :=
  (actual s).take (port.arguments q).length = (port.arguments q).map some

def InPlace (q : Pointers) (s : Machine) (port : Port) :=
  Context q s ∧ Arguments q s port

variable {p : Placement} {base stop : Address} {s : Machine} {q : Pointers}

theorem preparation (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop) (port : Port)
    (pc : s.regs.get? .PC = some (sitePC base (entrySite port)))
    (h : Before q s port) :
    let t := prepare base q s port
    BodyReplay base stop s (prepareTrace base port) t ∧ t.regs.get? .PC = some (sitePC base (jumpSite port)) ∧
    t.mem = s.mem ∧ Kept s t ∧
    InPlace q t port := by
  cases port with
  | probe =>
    obtain ⟨h,extra⟩ := h
    obtain ⟨path,last⟩ := probeArgs_run region pc h.work
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,probeArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender | (rw [extra]; rfl)
  | decode =>
    obtain ⟨h,extra⟩ := h
    obtain ⟨path,last⟩ := decodeArgs_run region pc h.work
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,decodeArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender | (rw [extra]; rfl)
  | equal =>
    change Context q s at h
    obtain ⟨path,last⟩ := equalArgs_run region pc h.work h.sender
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,equalArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender
  | node =>
    change Context q s at h
    obtain ⟨path,last⟩ := nodeArgs_run region pc h.work h.sender
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,nodeArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender
  | verify =>
    change Context q s at h
    obtain ⟨path,last⟩ := verifyArgs_run region pc h.key h.slot h.work h.state
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,verifyArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender
  | sender =>
    change Context q s at h
    obtain ⟨path,last⟩ := senderArgs_run region pc h.work h.sender
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,senderArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender
  | recipient =>
    obtain ⟨h,extra⟩ := h
    obtain ⟨path,last⟩ := recipientArgs_run region pc h.state
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,recipientArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender | (rw [extra]; rfl)
  | derive =>
    change Context q s at h
    obtain ⟨path,last⟩ := deriveArgs_run region pc h.state h.work h.slot
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,deriveArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender
  | openMessage =>
    change Context q s at h
    obtain ⟨path,last⟩ := openArgs_run region pc h.work
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,openArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender
  | put =>
    change Context q s at h
    obtain ⟨path,last⟩ := putArgs_run region pc h.work h.sender
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,putArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender
  | add =>
    change Context q s at h
    obtain ⟨path,last⟩ := addArgs_run region pc h.work
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,addArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender
  | dispatch =>
    change Context q s at h
    obtain ⟨path,last⟩ := dispatchArgs_run region pc h.work
    refine ⟨path,read_put _ _ _,rfl,last,⟨⟨⟨?_,?_,?_,?_,?_⟩,?_⟩,?_⟩⟩ <;>
      simp (disch := decide) only [Arguments,actual,Port.arguments,prepare,dispatchArgsState,advance_here,advance_other] <;>
      first | rfl | exact h.work | exact h.state | exact h.key | exact h.slot | exact h.flag | exact h.sender

end Discv5.OnHandshake.RISCV64
