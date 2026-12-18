import ImportedProofs.Discv5OnHandshake.ARM64Data
import ImportedProofs.Discv5OnHandshake.Ports

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

def entrySite : Port → Site
  | .probe => 9
  | .decode => 23
  | .equal => 28
  | .node => 38
  | .verify => 43
  | .sender => 56
  | .recipient => 61
  | .derive => 64
  | .openMessage => 73
  | .put => 82
  | .add => 92
  | .dispatch => 97

def jumpSite : Port → Site
  | .probe => 13
  | .decode => 26
  | .equal => 32
  | .node => 40
  | .verify => 49
  | .sender => 60
  | .recipient => 63
  | .derive => 71
  | .openMessage => 80
  | .put => 89
  | .add => 96
  | .dispatch => 98

def resumeSite : Port → Site
  | .probe => 14
  | .decode => 27
  | .equal => 33
  | .node => 41
  | .verify => 50
  | .sender => 61
  | .recipient => 64
  | .derive => 72
  | .openMessage => 81
  | .put => 90
  | .add => 97
  | .dispatch => 99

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

def prepare (base : Address) (s : State) : Port → State
  | .probe => probeArgsState base s
  | .decode => decodeArgsState base s
  | .equal => equalArgsState base s
  | .node => nodeArgsState base s
  | .verify => verifyArgsState base s
  | .sender => senderArgsState base s
  | .recipient => recipientArgsState base s
  | .derive => deriveArgsState base s
  | .openMessage => openArgsState base s
  | .put => putArgsState base s
  | .add => addArgsState base s
  | .dispatch => dispatchArgsState base s

structure Held (q : Pointers) (s : State) : Prop where
  work : s.readReg64 (.gpr 28) = q.work
  state : s.readReg64 (.gpr 21) = q.state
  slot : s.readReg64 (.gpr 19) = q.slot
  key : s.readReg64 (.gpr 20) = q.key
  flag : s.readReg64 (.gpr 23) = q.flag

structure Context (q : Pointers) (s : State) : Prop extends Held q s where
  sender : s.readReg64 (.gpr 22) = (q.work+176)

def Before (q : Pointers) (s : State) : Port → Prop
  | .probe => Held q s ∧ s.readReg64 (.gpr 0) = q.work
  | .decode => Context q s ∧ s.readReg64 (.gpr 1) = q.work+13536
  | .recipient => Context q s ∧ s.readReg64 (.gpr 0) = q.work+11056
  | _ => Context q s

def actual (s : State) : List (Option Address) :=
  [some (s.readReg64 (.gpr 0)),
   some (s.readReg64 (.gpr 1)),
   some (s.readReg64 (.gpr 2)),
   some (s.readReg64 (.gpr 3)),
   some (s.readReg64 (.gpr 4))]

def Arguments (q : Pointers) (s : State) (port : Port) :=
  (actual s).take (port.arguments q).length = (port.arguments q).map some

def InPlace (q : Pointers) (s : State) (port : Port) :=
  Context q s ∧ Arguments q s port

variable {initial s : State} {q : Pointers}

theorem preparation (entry : SaveEntry initial) (port : Port)
    (pc : Cursor initial (entrySite port) s)
    (h : Before q s port) :
    let t := prepare initial.pc s port
    Replay initial.pc (continuation initial) s (prepareTrace initial.pc port) t ∧ Cursor initial (jumpSite port) t ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧
    InPlace q t port := by
  cases port with
  | probe =>
    obtain ⟨h,extra⟩ := h
    obtain ⟨path,last⟩ := probeArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,congrArg (· + 176) h.work⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 0)),some (s.readReg64 (.gpr 28)+176),some (s.readReg64 (.gpr 28)+32),some (0)] =
      [some (q.work),some (q.work+176),some (q.work+32),some (0)]
    simp only [h.work,extra]
  | decode =>
    obtain ⟨h,extra⟩ := h
    obtain ⟨path,last⟩ := decodeArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 28)+336),some (s.readReg64 (.gpr 1)),some (s.readReg64 (.gpr 28)+2264)] =
      [some (q.work+336),some (q.work+13536),some (q.work+2264)]
    simp only [h.work,extra]
  | equal =>
    change Context q s at h
    obtain ⟨path,last⟩ := equalArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 28)+2264),some (s.readReg64 (.gpr 22)),some (32)] =
      [some (q.work+2264),some (q.work+176),some (32)]
    simp only [h.work,h.sender]
  | node =>
    change Context q s at h
    obtain ⟨path,last⟩ := nodeArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 28)),some (s.readReg64 (.gpr 22))] =
      [some (q.work),some (q.work+176)]
    simp only [h.work,h.sender]
  | verify =>
    change Context q s at h
    obtain ⟨path,last⟩ := verifyArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 20)),some (s.readReg64 (.gpr 19)+72),some (s.readReg64 (.gpr 28)+136),some (s.readReg64 (.gpr 21)+72),some (s.readReg64 (.gpr 28)+11016)] =
      [some (q.key),some (q.slot+72),some (q.work+136),some (q.state+72),some (q.work+11016)]
    simp only [h.work,h.state,h.slot,h.key]
  | sender =>
    change Context q s at h
    obtain ⟨path,last⟩ := senderArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 28)+11024),some (s.readReg64 (.gpr 22)),some (32)] =
      [some (q.work+11024),some (q.work+176),some (32)]
    simp only [h.work,h.sender]
  | recipient =>
    obtain ⟨h,extra⟩ := h
    obtain ⟨path,last⟩ := recipientArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 0)),some (s.readReg64 (.gpr 21)+72),some (32)] =
      [some (q.work+11056),some (q.state+72),some (32)]
    simp only [h.state,extra]
  | derive =>
    change Context q s at h
    obtain ⟨path,last⟩ := deriveArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 21)+0),some (s.readReg64 (.gpr 28)+296),some (s.readReg64 (.gpr 19)+72),some (s.readReg64 (.gpr 28)+11024),some (s.readReg64 (.gpr 28)+13064)] =
      [some (q.state),some (q.work+296),some (q.slot+72),some (q.work+11024),some (q.work+13064)]
    simp only [h.work,h.state,h.slot]
    rw [show q.state + 0 = q.state from BitVec.add_zero _]
  | openMessage =>
    change Context q s at h
    obtain ⟨path,last⟩ := openArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 28)+136),some (s.readReg64 (.gpr 28)+13064),some (s.readReg64 (.gpr 28)+8080),some (s.readReg64 (.gpr 28)+5472)] =
      [some (q.work+136),some (q.work+13064),some (q.work+8080),some (q.work+5472)]
    simp only [h.work]
  | put =>
    change Context q s at h
    obtain ⟨path,last⟩ := putArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 28)),some (s.readReg64 (.gpr 22)),some (s.readReg64 (.gpr 28)+32),some (s.readReg64 (.gpr 28)+13080),some (s.readReg64 (.gpr 28)+13064)] =
      [some (q.work),some (q.work+176),some (q.work+32),some (q.work+13080),some (q.work+13064)]
    simp only [h.work,h.sender]
  | add =>
    change Context q s at h
    obtain ⟨path,last⟩ := addArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 28)),some (s.readReg64 (.gpr 28)+2264),some (s.readReg64 (.gpr 28)+336)] =
      [some (q.work),some (q.work+2264),some (q.work+336)]
    simp only [h.work]
  | dispatch =>
    change Context q s at h
    obtain ⟨path,last⟩ := dispatchArgs_run entry pc
    refine ⟨path,last,rfl,rfl,⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩⟩
    change [some (s.readReg64 (.gpr 28))] =
      [some (q.work)]
    simp only [h.work]

end Discv5.OnHandshake.ARM64
