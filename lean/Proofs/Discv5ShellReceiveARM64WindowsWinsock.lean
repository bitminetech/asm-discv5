import Proofs.Discv5ShellReceiveARM64WindowsPacket

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

inductive Winsock
  | poll
  | receive
  | error

def Winsock.words : Winsock → List (BitVec 32)
  | .poll => pollThunk
  | .receive => receiveThunk
  | .error => errorThunk

def Winsock.thunkPC : Winsock → Address → Address
  | .poll => pollPC
  | .receive => receivePC
  | .error => errorPC

def Winsock.callSlot : Winsock → Slot
  | .poll => ⟨23, by decide⟩
  | .receive => ⟨36, by decide⟩
  | .error => ⟨65, by decide⟩

def Winsock.address (api : APIs) : Winsock → Address
  | .poll => api.poll
  | .receive => api.receive
  | .error => api.error

def Winsock.offset : Winsock → Address
  | .poll => 0xb80
  | .receive => 0xbb0
  | .error => 0xb78

def Winsock.delta : Winsock → Address
  | .poll => 0xba4
  | .receive => 0xb7c
  | .error => 0xacc

def Winsock.iat (c : Winsock) (base : Address) : Region :=
  ⟨iatSlot (c.thunkPC base) c.offset, 8⟩

private abbrev scratch : Reg := .gpr 16

private theorem thunk_code (c : Winsock) (base : Address) :
    (⟨c.thunkPC base, c.words.length * 4⟩ : Region) ∈ codeRegions base := by
  cases c <;> simp [Winsock.thunkPC, Winsock.words, pollThunk, receiveThunk, errorThunk, codeRegions]

private theorem thunk_slots (c : Winsock) (base : Address) : c.iat base ∈ iatRegions base := by
  cases c <;> simp [Winsock.iat, Winsock.thunkPC, Winsock.offset, iatRegions]

private theorem thunk_body {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (c : Winsock) :
    Loaded c.words (c.thunkPC owner.pc) owner.mem := by
  cases c
  · exact entry.pollThunkLoaded
  · exact entry.receiveThunkLoaded
  · exact entry.errorThunkLoaded

private theorem thunk_iat {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (c : Winsock) :
    owner.mem.read64 (c.iat owner.pc).base = c.address api := by
  cases c
  · exact entry.pollIAT
  · exact entry.receiveIAT
  · exact entry.errorIAT

private theorem thunk_slot_reads {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s) (c : Winsock) :
    Reads owner s (c.iat owner.pc).base 8 ∧ s.mem.read64 (c.iat owner.pc).base = c.address api := by
  let iat := c.iat owner.pc
  have onIAT := thunk_slots c owner.pc
  have member : iat ∈ stableData owner := by
    unfold stableData
    exact List.mem_append_right _ onIAT
  have readable : iat ∈ ownerReads owner := by
    unfold ownerReads
    exact List.mem_append_right _ onIAT
  have iv := entry.regionsValid iat (by simp [member])
  refine ⟨⟨fun j hj => ⟨iat, readable, offset_in iv hj⟩,
    stable.2.2 _ _ (entry.reads iat (by simp [member]))⟩, ?_⟩
  rw [← thunk_iat entry c]
  apply read64_same
  intro j hj
  exact stable.1 _ (fun out allowed => entry.immutable iat (by simp [member]) out allowed _ (offset_in iv hj))

private theorem retire_thunk {api table socket deadline owner s} {pending : Option UInt32}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s) (c : Winsock)
    (slot : Fin c.words.length) (pc : s.pc = sitePC (c.thunkPC owner.pc) slot.val)
    (live : s.status = .Running) (instr : Instr) (decoded : decode c.words[slot.val] = some instr)
    (loan : AccessLoan owner s instr) :
    Replay api owner socket s pending [.nativeInstruction (observe instr s)] []
      ((program owner.pc).evalInst instr s) pending := by
  let region : Region := ⟨c.thunkPC owner.pc, c.words.length * 4⟩
  have inCode : region ∈ codeRegions owner.pc := thunk_code c _
  have linked : region ∈ linkedCode owner := by simp [linkedCode, inCode]
  have valid := entry.regionsValid region (by simp [linked])
  have inside : region.Contains s.pc := by
    rw [pc]
    exact offset_in valid (by change 4 * slot.val < c.words.length * 4; have := slot.isLt; omega)
  have opcode : (program owner.pc).fetchMem s.mem s.pc = some instr := by
    rw [pc]
    exact (fetch_loaded (base := owner.pc) (stable_loaded entry stable linked (thunk_body entry c)) slot).trans decoded
  have found : (c.thunkPC owner.pc, c.words) ∈ [(owner.pc, words), (pollPC owner.pc, pollThunk),
      (receivePC owner.pc, receiveThunk), (errorPC owner.pc, errorThunk)] := by
    cases c <;> simp [Winsock.thunkPC, Winsock.words]
  exact .instruction instr live (fun same => entry.resumeOutside region linked (same ▸ inside))
    ⟨region, inCode, inside⟩ opcode ⟨_, _, found, slot, pc, decoded⟩ loan (.done _ _)

def Winsock.page (c : Winsock) (base : Address) : Address :=
  (c.thunkPC base &&& 0xfffffffffffff000#64) + 0x1000#64

def Winsock.pageState (c : Winsock) (owner s : State) : State :=
  (s.writeReg64 scratch (c.page owner.pc)).advancePC

def Winsock.addressState (c : Winsock) (owner s : State) (api : APIs) : State :=
  ((c.pageState owner s).writeReg64 scratch (c.address api)).advancePC

def Winsock.apiState (c : Winsock) (owner s : State) (api : APIs) : State :=
  (c.addressState owner s api).setPC (c.address api)

theorem winsock_thunk {api table socket deadline owner s} {pending : Option UInt32}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (c : Winsock) (pc : s.pc = c.thunkPC owner.pc) :
    ∃ trace, Replay api owner socket s pending trace [] (c.apiState owner s api) pending ∧ trace.length = 3 := by
  have len : c.words.length = 3 := by cases c <;> rfl
  let i0 : Fin c.words.length := ⟨0, by omega⟩
  let i1 : Fin c.words.length := ⟨1, by omega⟩
  let i2 : Fin c.words.length := ⟨2, by omega⟩
  let a := c.pageState owner s
  let b := c.addressState owner s api
  have pc0 : s.pc = sitePC (c.thunkPC owner.pc) 0 := by simpa [sitePC] using pc
  have pc1 : a.pc = sitePC (c.thunkPC owner.pc) 1 := by
    change s.pc + 4#64 = _
    rw [pc]
    rfl
  have pc2 : b.pc = sitePC (c.thunkPC owner.pc) 2 := by
    change s.pc + 4#64 + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have d0 : decode c.words[i0.val] = some (.adr true scratch 0x1000) := by
    rw [← getElem!_pos c.words i0.val i0.isLt]
    change decode c.words[0]! = some (.adr true scratch 0x1000)
    cases c <;> decide +kernel
  have d1 : decode c.words[i1.val] = some (.ldr .W64 .X64 false scratch (.Offset scratch c.offset)) := by
    rw [← getElem!_pos c.words i1.val i1.isLt]
    change decode c.words[1]! = some (.ldr .W64 .X64 false scratch (.Offset scratch c.offset))
    cases c <;> decide +kernel
  have d2 : decode c.words[i2.val] = some (.br scratch) := by
    rw [← getElem!_pos c.words i2.val i2.isLt]
    change decode c.words[2]! = some (.br scratch)
    cases c <;> decide +kernel
  have page : (program owner.pc).evalInst (.adr true scratch 0x1000) s = a := by
    change (s.writeReg64 scratch ((s.pc &&& 0xfffffffffffff000#64) + 0x1000#64)).advancePC = _
    rw [pc]
    rfl
  obtain ⟨read, addr⟩ := thunk_slot_reads entry (s := a) (frame_same_memory rfl stable) c
  have pointer : (program owner.pc).evalInst (.ldr .W64 .X64 false scratch (.Offset scratch c.offset)) a = b := by
    have granted : a.mem.canRead (a.readReg64 scratch + c.offset) 8 = true := read.2
    change (Discv5.Action.ARM64.program owner.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 16) (.Offset (.gpr 16) c.offset)) a = _
    have h := Discv5.Action.ARM64.load_gpr owner.pc a 16 16 c.offset granted
    change _ = (a.writeReg64 scratch (a.mem.read64 (c.iat owner.pc).base)).advancePC at h
    rw [h, addr]
    rfl
  have ldrLoan : AccessLoan owner a (.ldr .W64 .X64 false scratch (.Offset scratch c.offset)) := by
    constructor
    · intro p n eq
      change some ((c.iat owner.pc).base, 8) = some (p, n) at eq
      rw [Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact read
    · intro p n eq
      contradiction
  have r0 := retire_thunk (pending := pending) entry stable c i0 pc0 live _ d0
    (by constructor <;> simp [observe])
  have r1 := retire_thunk (pending := pending) entry (s := a) (frame_same_memory rfl stable) c i1 pc1 live _ d1 ldrLoan
  have r2 := retire_thunk (pending := pending) entry (s := b) (frame_same_memory rfl stable) c i2 pc2 live _ d2
    (by constructor <;> simp [observe])
  rw [page] at r0
  rw [pointer] at r1
  exact ⟨_, (r0.append r1).append r2, rfl⟩

def Winsock.link (c : Winsock) (base : Address) : Address :=
  atSlot base (c.callSlot.val + 1)

def Winsock.enterThunk (c : Winsock) (owner s : State) : State :=
  (s.writeReg64 .lr (c.link owner.pc)).setPC (c.thunkPC owner.pc)

theorem winsock_call {api table socket deadline owner s} {pending : Option UInt32}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (c : Winsock) (live : s.status = .Running)
    (pc : s.pc = pcAt owner.pc c.callSlot) :
    let child := c.enterThunk owner s
    let out := c.apiState owner child api
    ∃ trace, Replay api owner socket s pending trace [] out pending ∧
      trace.length = 4 ∧ out.status = .Running ∧ out.pc = c.address api ∧
      resume out = c.link owner.pc ∧ out.sp = s.sp ∧ Frame owner out := by
  let child := c.enterThunk owner s
  have decoded : decode words[c.callSlot.val] = some (.bl c.delta) := by cases c <;> decide +kernel
  have link : s.pc + 4 = c.link owner.pc := by
    rw [pc]
    cases c <;> simp only [Winsock.link, atSlot, pcAt, Winsock.callSlot, BitVec.add_assoc] <;> rfl
  have dest : s.pc + c.delta = c.thunkPC owner.pc := by
    rw [pc]
    cases c <;> simp only [pcAt, Winsock.callSlot, Winsock.delta, Winsock.thunkPC,
      pollPC, receivePC, errorPC, BitVec.add_assoc] <;> rfl
  have step : (program owner.pc).evalInst (.bl c.delta) s = child := by
    change ((s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + c.delta)) = _
    rw [link, dest]
    rfl
  have call := retire_wrapper (error := pending) entry (loaded_wrapper entry stable)
    c.callSlot live pc decoded (by constructor <;> simp [observe])
  rw [step] at call
  have childFrame : Frame owner child := frame_same_memory rfl stable
  obtain ⟨tail, thunk, length⟩ := winsock_thunk (pending := pending) entry childFrame live c rfl
  refine ⟨_, call.append thunk, by simp [length], live, rfl, rfl, rfl, ?_⟩
  exact frame_same_memory rfl stable

end Discv5.ShellReceive.ARM64.Windows
