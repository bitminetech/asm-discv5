import ImportedProofs.Discv5OnHandshake.X86_64Data
import ImportedProofs.Discv5OnHandshake.Ports

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

def entrySite : Port → Site
  | .probe => 9
  | .decode => 22
  | .equal => 27
  | .node => 36
  | .verify => 42
  | .sender => 52
  | .recipient => 56
  | .derive => 60
  | .openMessage => 68
  | .put => 75
  | .add => 84
  | .dispatch => 88

def jumpSite : Port → Site
  | .probe => 13
  | .decode => 24
  | .equal => 30
  | .node => 38
  | .verify => 47
  | .sender => 55
  | .recipient => 59
  | .derive => 65
  | .openMessage => 72
  | .put => 80
  | .add => 87
  | .dispatch => 89

def resumeSite : Port → Site
  | .probe => 14
  | .decode => 25
  | .equal => 31
  | .node => 39
  | .verify => 48
  | .sender => 56
  | .recipient => 60
  | .derive => 66
  | .openMessage => 73
  | .put => 81
  | .add => 88
  | .dispatch => 90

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

def prepare (base : Address) (s : Cpu) : Port → Cpu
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

structure Held (q : Pointers) (s : Cpu) : Prop where
  work : s.regs.r15 = q.work
  state : s.regs.r12 = q.state
  slot : s.regs.rbx = q.slot
  key : s.regs.rbp = q.key
  flag : s.regs.r14 = q.flag

structure Context (q : Pointers) (s : Cpu) : Prop extends Held q s where
  sender : s.regs.r13 = (q.work+176)

def Before (q : Pointers) (s : Cpu) : Port → Prop
  | .probe => Held q s ∧ s.regs.rdi = q.work
  | .decode => Context q s ∧ s.regs.rsi = q.work+13536
  | .recipient => Context q s ∧ s.regs.rax = q.work+11056
  | _ => Context q s

def actual (s : Cpu) : List (Option Address) :=
  [some (s.regs.rdi),
   some (s.regs.rsi),
   some (s.regs.rdx),
   some (s.regs.rcx),
   some (s.regs.r8)]

def Arguments (q : Pointers) (s : Cpu) (port : Port) :=
  (actual s).take (port.arguments q).length = (port.arguments q).map some

def InPlace (q : Pointers) (s : Cpu) (port : Port) :=
  Context q s ∧ Arguments q s port

variable {initial s : Cpu} {q : Pointers}

private theorem prepare_probe (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .probe) s)
    (h : Before q s .probe) :
    let t := prepare initial.rip s .probe
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .probe) t ∧ Cursor initial (jumpSite .probe) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .probe := by
  obtain ⟨h,extra⟩ := h
  obtain ⟨path,last⟩ := probeArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,probeArgsState,movePC,Regs.set,Discv5.ChallengeFind.X86_64.zeroRegister]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,congrArg (· + 176) h.work⟩,?_⟩
  change [some (s.regs.rdi),some (s.regs.r15+176),some (s.regs.r15+32),some (0)] =
    [some (q.work),some (q.work+176),some (q.work+32),some (0)]
  simp only [h.work,extra]

private theorem prepare_decode (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .decode) s)
    (h : Before q s .decode) :
    let t := prepare initial.rip s .decode
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .decode) t ∧ Cursor initial (jumpSite .decode) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .decode := by
  obtain ⟨h,extra⟩ := h
  obtain ⟨path,last⟩ := decodeArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,decodeArgsState,movePC,Regs.set]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩
  change [some (s.regs.r15+336),some (s.regs.rsi),some (s.regs.r15+2264)] =
    [some (q.work+336),some (q.work+13536),some (q.work+2264)]
  simp only [h.work,extra]

private theorem prepare_equal (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .equal) s)
    (h : Before q s .equal) :
    let t := prepare initial.rip s .equal
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .equal) t ∧ Cursor initial (jumpSite .equal) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .equal := by
  change Context q s at h
  obtain ⟨path,last⟩ := equalArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,equalArgsState,movePC,Regs.set]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩
  change [some (s.regs.r15+2264),some (s.regs.r13),some (32)] =
    [some (q.work+2264),some (q.work+176),some (32)]
  simp only [h.work,h.sender]

private theorem prepare_node (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .node) s)
    (h : Before q s .node) :
    let t := prepare initial.rip s .node
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .node) t ∧ Cursor initial (jumpSite .node) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .node := by
  change Context q s at h
  obtain ⟨path,last⟩ := nodeArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,nodeArgsState,movePC,Regs.set]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩
  change [some (s.regs.r15),some (s.regs.r13)] =
    [some (q.work),some (q.work+176)]
  simp only [h.work,h.sender]

private theorem prepare_verify (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .verify) s)
    (h : Before q s .verify) :
    let t := prepare initial.rip s .verify
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .verify) t ∧ Cursor initial (jumpSite .verify) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .verify := by
  change Context q s at h
  obtain ⟨path,last⟩ := verifyArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,verifyArgsState,movePC,Regs.set]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩
  change [some (s.regs.rbp),some (s.regs.rbx+72),some (s.regs.r15+136),some (s.regs.r12+72),some (s.regs.r15+11016)] =
    [some (q.key),some (q.slot+72),some (q.work+136),some (q.state+72),some (q.work+11016)]
  simp only [h.work,h.state,h.slot,h.key]

private theorem prepare_sender (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .sender) s)
    (h : Before q s .sender) :
    let t := prepare initial.rip s .sender
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .sender) t ∧ Cursor initial (jumpSite .sender) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .sender := by
  change Context q s at h
  obtain ⟨path,last⟩ := senderArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,senderArgsState,movePC,Regs.set]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩
  change [some (s.regs.r15+11024),some (s.regs.r13),some (32)] =
    [some (q.work+11024),some (q.work+176),some (32)]
  simp only [h.work,h.sender]

private theorem prepare_recipient (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .recipient) s)
    (h : Before q s .recipient) :
    let t := prepare initial.rip s .recipient
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .recipient) t ∧ Cursor initial (jumpSite .recipient) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .recipient := by
  obtain ⟨h,extra⟩ := h
  obtain ⟨path,last⟩ := recipientArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,recipientArgsState,movePC,Regs.set]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩
  change [some (s.regs.rax),some (s.regs.r12+72),some (32)] =
    [some (q.work+11056),some (q.state+72),some (32)]
  simp only [h.state,extra]

private theorem prepare_derive (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .derive) s)
    (h : Before q s .derive) :
    let t := prepare initial.rip s .derive
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .derive) t ∧ Cursor initial (jumpSite .derive) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .derive := by
  change Context q s at h
  obtain ⟨path,last⟩ := deriveArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,deriveArgsState,movePC,Regs.set]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩
  change [some (s.regs.r12+0),some (s.regs.r15+296),some (s.regs.rbx+72),some (s.regs.r15+11024),some (s.regs.r15+13064)] =
    [some (q.state),some (q.work+296),some (q.slot+72),some (q.work+11024),some (q.work+13064)]
  simp only [h.work,h.state,h.slot]
  rw [show q.state + 0 = q.state from BitVec.add_zero _]

private theorem prepare_openMessage (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .openMessage) s)
    (h : Before q s .openMessage) :
    let t := prepare initial.rip s .openMessage
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .openMessage) t ∧ Cursor initial (jumpSite .openMessage) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .openMessage := by
  change Context q s at h
  obtain ⟨path,last⟩ := openArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,openArgsState,movePC,Regs.set]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩
  change [some (s.regs.r15+136),some (s.regs.r15+13064),some (s.regs.r15+8080),some (s.regs.r15+5472)] =
    [some (q.work+136),some (q.work+13064),some (q.work+8080),some (q.work+5472)]
  simp only [h.work]

private theorem prepare_put (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .put) s)
    (h : Before q s .put) :
    let t := prepare initial.rip s .put
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .put) t ∧ Cursor initial (jumpSite .put) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .put := by
  change Context q s at h
  obtain ⟨path,last⟩ := putArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,putArgsState,movePC,Regs.set]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩
  change [some (s.regs.r15),some (s.regs.r13),some (s.regs.r15+32),some (s.regs.r15+13080),some (s.regs.r15+13064)] =
    [some (q.work),some (q.work+176),some (q.work+32),some (q.work+13080),some (q.work+13064)]
  simp only [h.work,h.sender]

private theorem prepare_add (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .add) s)
    (h : Before q s .add) :
    let t := prepare initial.rip s .add
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .add) t ∧ Cursor initial (jumpSite .add) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .add := by
  change Context q s at h
  obtain ⟨path,last⟩ := addArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,addArgsState,movePC,Regs.set]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩
  change [some (s.regs.r15),some (s.regs.r15+2264),some (s.regs.r15+336)] =
    [some (q.work),some (q.work+2264),some (q.work+336)]
  simp only [h.work]

private theorem prepare_dispatch (entry : SaveEntry initial)
    (pc : Cursor initial (entrySite .dispatch) s)
    (h : Before q s .dispatch) :
    let t := prepare initial.rip s .dispatch
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip .dispatch) t ∧ Cursor initial (jumpSite .dispatch) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t .dispatch := by
  change Context q s at h
  obtain ⟨path,last⟩ := dispatchArgs_run entry pc
  refine ⟨path,last,?_⟩
  simp only [InPlace,prepare,dispatchArgsState,movePC,Regs.set]
  refine ⟨trivial,trivial,?_⟩
  refine ⟨⟨⟨h.work,h.state,h.slot,h.key,h.flag⟩,h.sender⟩,?_⟩
  change [some (s.regs.r15)] =
    [some (q.work)]
  simp only [h.work]

theorem preparation (entry : SaveEntry initial) (port : Port)
    (pc : Cursor initial (entrySite port) s)
    (h : Before q s port) :
    let t := prepare initial.rip s port
    Replay initial.rip (continuation initial) s (prepareTrace initial.rip port) t ∧ Cursor initial (jumpSite port) t ∧
    t.mem = s.mem ∧ t.regs.rsp = s.regs.rsp ∧
    InPlace q t port := by
  cases port with
  | probe => exact prepare_probe entry pc h
  | decode => exact prepare_decode entry pc h
  | equal => exact prepare_equal entry pc h
  | node => exact prepare_node entry pc h
  | verify => exact prepare_verify entry pc h
  | sender => exact prepare_sender entry pc h
  | recipient => exact prepare_recipient entry pc h
  | derive => exact prepare_derive entry pc h
  | openMessage => exact prepare_openMessage entry pc h
  | put => exact prepare_put entry pc h
  | add => exact prepare_add entry pc h
  | dispatch => exact prepare_dispatch entry pc h

end Discv5.OnHandshake.X86_64
