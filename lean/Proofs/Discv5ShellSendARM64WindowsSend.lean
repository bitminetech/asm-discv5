import Proofs.Discv5ShellSendARM64WindowsChild
import Proofs.Discv5ShellSendARM64WindowsThunk

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (site_advance writeAt)

set_option maxRecDepth 5000
set_option maxHeartbeats 4500000

structure CallerValues (s t : State) : Prop where
  pc : t.pc = sitePC s.pc 22
  live : t.status = .Running
  sp : t.sp = (frame s).base
  desc : t.readReg64 (.gpr 19) = (context s).base
  act : t.readReg64 (.gpr 20) = s.readReg64 .x1
  event : t.readReg64 (.gpr 21) = (eventStorage s).base

theorem childValues {sendAPI errorAPI table socket dest payload s t trace}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s)
    (done : Discv5.ShellSockaddr.ARM64.Completed .windows (childBase s.pc) (childReturn s.pc) (atChild s) trace t) :
    CallerValues s t := by
  have abi := ARM64.Windows.discv5_shell_sockaddr.equal.abi _ _ _ (childEntry entry) done
  exact ⟨abi.2.1, abi.1, abi.2.2.1,
    abi.2.2.2 19 (by decide) (by decide) (by decide) (by decide) (by decide),
    abi.2.2.2 20 (by decide) (by decide) (by decide) (by decide) (by decide),
    abi.2.2.2 21 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

def b22 (s t : State) := regAt s 23 23 10047 t
def bBranch (s t : State) := (b22 s t).setPC (if t.readReg64 .x0 = 0#64 then sitePC s.pc 35 else sitePC s.pc 24)
def b24 (s t : State) := regAt s 25 5 ((t.readReg64 .x0).truncate 32 |>.zeroExtend 64) (bBranch s t)
def b25 (s t : State) := regAt s 26 0 (t.mem.read64 (context s).base) (b24 s t)
def b26 (s t : State) := regAt s 27 1 (s.readReg64 .x1 + 56#64) (b25 s t)
def b27 (s t : State) := regAt s 28 2 (t.mem.read64 (s.readReg64 .x1 + 48#64)) (b26 s t)
def b28 (s t : State) := regAt s 29 3 0 (b27 s t)
def b29 (s t : State) := regAt s 30 4 (sockaddrAddress s) (b28 s t)

def familyCheckTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 22, none, none⟩, .ordinary ⟨sitePC s.pc 23, none, none⟩]

theorem familyCheck {sendAPI errorAPI table socket act s t}
    (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) (v : CallerValues s t)
    (stable : MemoryFrame s t) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle t (familyCheckTrace s) [] .idle (bBranch s t) := by
  have eval21 : (program s.pc).evalInst instructions[22]! t = b22 s t :=
    reg_next s t 22 23 10047 v.pc
  have eval22 : (program s.pc).evalInst instructions[23]! (b22 s t) = bBranch s t := by
    have next : sitePC s.pc 23 + 4#64 = sitePC s.pc 24 := site_advance _ _
    have target : sitePC s.pc 23 + (48 : Address) = sitePC s.pc 35 := by
      unfold sitePC
      rw [BitVec.add_assoc]
      rfl
    change (if t.readReg64 .x0 == 0#64 then (b22 s t).setPC (sitePC s.pc 23 + (48 : Address))
      else (b22 s t).setPC (sitePC s.pc 23 + 4#64)) = _
    rw [next, target]
    unfold bBranch
    by_cases zero : t.readReg64 .x0 = 0#64 <;> simp [zero]
  have x21 := retire entry env .idle ⟨22, by decide⟩ stable v.live v.pc eval21
  have x22 := retire entry env .idle (u := b22 s t) ⟨23, by decide⟩ stable v.live rfl eval22
  change Replay env s.pc (continuation s) sendAPI errorAPI .idle t [.ordinary ⟨t.pc, none, none⟩] [] .idle _ at x21
  rw [v.pc] at x21
  exact x21.append x22

def sendSetupTrace (s : State) : List Observation :=
  [.ordinary ⟨sitePC s.pc 24, none, none⟩,
   .ordinary ⟨sitePC s.pc 25, some ((context s).base + 0#64, 8), none⟩,
   .ordinary ⟨sitePC s.pc 26, none, none⟩,
   .ordinary ⟨sitePC s.pc 27, some (s.readReg64 .x1 + 48, 8), none⟩,
   .ordinary ⟨sitePC s.pc 28, none, none⟩,
   .ordinary ⟨sitePC s.pc 29, none, none⟩]

theorem sendSetup {sendAPI errorAPI table socket dest payload s t}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) (env : Environment) (v : CallerValues s t)
    (stable : MemoryFrame s t) (nonempty : t.readReg64 .x0 ≠ 0#64) :
    Replay env s.pc (continuation s) sendAPI errorAPI .idle (bBranch s t) (sendSetupTrace s) [] .idle (b29 s t) := by
  have pc23 : (bBranch s t).pc = sitePC s.pc 24 := by
    change (if t.readReg64 .x0 = 0#64 then _ else _) = _
    rw [if_neg nonempty]
  have eval23 : (program s.pc).evalInst instructions[24]! (bBranch s t) = b24 s t := by
    change execLogicalShift .W32 .ORR (.gpr 5) .xzr .x0 .LSL 0 (bBranch s t) = _
    have next := reg_next s (bBranch s t) 24 5
      (((t.readReg64 .x0).truncate 32).zeroExtend 64) pc23
    refine Eq.trans ?_ next
    simp [execLogicalShift, evalLogical, shiftVal, State.readReg, State.writeReg, State.readReg32, shift32,
      show (bBranch s t).readReg64 .xzr = 0 from rfl,
      show (bBranch s t).readReg64 .x0 = t.readReg64 .x0 from rfl]
  have fd := read_permission stable (entry.read (context s) (by simp))
    (off := 0) (width := 8) (by change 8 ≤ 64; decide)
  have readDescriptor :
      (b24 s t).mem.canRead ((b24 s t).readReg64 (.gpr 19) + 0#64) 8 = true := by
    change t.mem.canRead (t.readReg64 (.gpr 19) + 0#64) 8 = true
    rw [v.desc]
    exact fd
  have eval24 : (program s.pc).evalInst instructions[25]! (b24 s t) = b25 s t := by
    refine (Discv5.ShellSockaddr.ARM64.eval_load64 .windows s.pc (b24 s t) 0 19 0 readDescriptor).trans ?_
    rw [show (b24 s t).pc + 4#64 = sitePC s.pc 26 from site_advance _ 25]
    have d : (b24 s t).readReg64 (.gpr 19) = (context s).base := v.desc
    rw [d, show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    rfl
  have eval25 : (program s.pc).evalInst instructions[26]! (b25 s t) = b26 s t := by
    refine (Discv5.Bucket.ARM64.add_imm s.pc (b25 s t) .x1 (.gpr 20) 56).trans ?_
    refine (reg_next s (b25 s t) 26 1 _ rfl).trans ?_
    have a : (b25 s t).readReg64 (.gpr 20) = s.readReg64 .x1 := v.act
    rw [a]
    rfl
  have size := read_permission stable (entry.read (actionStorage s (.send dest payload)) (by simp))
    (off := 48) (width := 8) (by change 56 ≤ 56 + payload.length; omega)
  have readSize : (b26 s t).mem.canRead ((b26 s t).readReg64 (.gpr 20) + 48#64) 8 = true := by
    change t.mem.canRead (t.readReg64 (.gpr 20) + 48#64) 8 = true
    rw [v.act]
    exact size
  have eval26 : (program s.pc).evalInst instructions[27]! (b26 s t) = b27 s t := by
    refine (Discv5.ShellSockaddr.ARM64.eval_load64 .windows s.pc (b26 s t) 2 20 48 readSize).trans ?_
    rw [show (b26 s t).pc + 4#64 = sitePC s.pc 28 from site_advance _ 27]
    have a : (b26 s t).readReg64 (.gpr 20) = s.readReg64 .x1 := v.act
    rw [a]
    rfl
  have eval27 : (program s.pc).evalInst instructions[28]! (b27 s t) = b28 s t :=
    reg_next s (b27 s t) 28 3 0 rfl
  have eval28 : (program s.pc).evalInst instructions[29]! (b28 s t) = b29 s t := by
    refine (Discv5.Bucket.ARM64.add_imm s.pc (b28 s t) (.gpr 4) .sp 0).trans ?_
    refine (reg_next s (b28 s t) 29 4 _ rfl).trans ?_
    have atStack : (b28 s t).readReg64 .sp = (frame s).base := v.sp
    change regAt s 30 4 ((b28 s t).readReg64 .sp + 0#64) (b28 s t) = _
    rw [atStack, BitVec.add_zero]
    rfl
  have x23 := retire entry env .idle (u := bBranch s t) ⟨24, by decide⟩ stable v.live pc23 eval23
  have x24 := retire entry env .idle (u := b24 s t) ⟨25, by decide⟩ stable v.live rfl eval24
  have x25 := retire entry env .idle (u := b25 s t) ⟨26, by decide⟩ stable v.live rfl eval25
  have x26 := retire entry env .idle (u := b26 s t) ⟨27, by decide⟩ stable v.live rfl eval26
  have x27 := retire entry env .idle (u := b27 s t) ⟨28, by decide⟩ stable v.live rfl eval27
  have x28 := retire entry env .idle (u := b28 s t) ⟨29, by decide⟩ stable v.live rfl eval28
  change Replay env s.pc (continuation s) sendAPI errorAPI .idle (bBranch s t) [.ordinary ⟨(bBranch s t).pc, none, none⟩] [] .idle _ at x23
  change Replay env s.pc (continuation s) sendAPI errorAPI .idle (b24 s t)
    [.ordinary ⟨sitePC s.pc 25, some (t.readReg64 (.gpr 19) + 0#64, 8), none⟩] [] .idle _ at x24
  change Replay env s.pc (continuation s) sendAPI errorAPI .idle (b26 s t)
    [.ordinary ⟨sitePC s.pc 27, some (t.readReg64 (.gpr 20) + 48#64, 8), none⟩] [] .idle _ at x26
  rw [pc23] at x23
  rw [v.desc] at x24
  rw [v.act] at x26
  exact x23.append (x24.append (x25.append (x26.append (x27.append x28))))


open Discv5.ShellSockaddr (sockaddr)

theorem layoutBound (socket : Socket) (dest : Discv5.ShellSockaddr.UDPEndpoint) :
    (sockaddr .windows socket.family dest).length ≤ 32 := by
  cases dest with
  | ipv4 endpoint port =>
    by_cases four : (socket.family == 4) = true <;> by_cases six : (socket.family == 6) = true <;>
      simp [sockaddr, four, six, Discv5.ShellSockaddr.encoded]
  | ipv6 endpoint port =>
    by_cases six : (socket.family == 6) = true <;>
      simp [sockaddr, six, Discv5.ShellSockaddr.encoded]

theorem childDestination {sendAPI errorAPI table socket dest payload s t trace}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s)
    (done : Discv5.ShellSockaddr.ARM64.Completed .windows (childBase s.pc) (childReturn s.pc) (atChild s) trace t) :
    let layout := sockaddr .windows socket.family dest
    t.readReg64 .x0 = BitVec.ofNat 64 layout.length ∧
      ∀ i < 32, t.mem.read8 (sockaddrAddress s + BitVec.ofNat 64 i) = (layout.byte i).toBitVec := by
  have result := ARM64.Windows.discv5_shell_sockaddr.equal.reference _ _ _ _ (childEntry entry) (childEncoding entry) done
  have stable := childFrame entry
  have family : Discv5.ShellSockaddr.ARM64.family (atChild s) = socket.family.toBitVec :=
    (contextWord entry stable 8 (by decide)).trans entry.socketEncoding.2
  have fam : UInt64.ofNat (Discv5.ShellSockaddr.ARM64.family (atChild s)).toNat = socket.family := by
    rw [family]
    exact UInt64.ofNat_toNat
  unfold Discv5.ShellSockaddr.ARM64.Result at result
  rw [fam] at result
  exact result

def nativeCall (socket : Socket) (s : State) (n length : Nat) : SendCall :=
  ⟨socket.descriptor.toBitVec, s.readReg64 .x1 + 56#64, BitVec.ofNat 32 n,
    0, sockaddrAddress s, BitVec.ofNat 32 length⟩

theorem boundArguments {sendAPI errorAPI table socket dest payload s t}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) (stable : MemoryFrame s t)
    (length : t.readReg64 .x0 = BitVec.ofNat 64 (sockaddr .windows socket.family dest).length) :
    arguments (b29 s t) = nativeCall socket s payload.length (sockaddr .windows socket.family dest).length := by
  have fd : t.mem.read64 (context s).base = socket.descriptor.toBitVec := by
    have h := (contextWord entry stable 0 (by decide)).trans
      (show s.mem.read64 ((context s).base + BitVec.ofNat 64 0) = socket.descriptor.toBitVec by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact entry.socketEncoding.1)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
    exact h
  have size : t.mem.read64 (s.readReg64 .x1 + 48#64) = BitVec.ofNat 64 payload.length :=
    (actionWord entry stable 48 (by change 56 ≤ 56 + payload.length; omega)).trans entry.actionEncoding.2.2.1
  change (⟨t.mem.read64 (context s).base, s.readReg64 .x1 + 56#64,
    (t.mem.read64 (s.readReg64 .x1 + 48#64)).truncate 32, 0, sockaddrAddress s,
    ((t.readReg64 .x0).truncate 32 |>.zeroExtend 64).truncate 32⟩ : SendCall) = _
  rw [fd, size, length]
  simp [nativeCall, BitVec.truncate]

theorem payloadStable {sendAPI errorAPI table socket dest payload s t}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s) (stable : MemoryFrame s t) :
    readBytes t.mem (s.readReg64 .x1 + 56#64) payload.length = payload := by
  refine Eq.trans ?_ entry.actionEncoding.2.2.2
  apply List.map_congr_left
  intro i member
  have hi := List.mem_range.mp member
  have contained := offset_span (entry.valid (actionStorage s (.send dest payload)) (by simp))
    (off := 56) (width := payload.length) (by change 56 + payload.length ≤ 56 + payload.length; omega) i hi
  have bytes : t.mem.cells (s.readReg64 .x1 + 56#64 + BitVec.ofNat 64 i) =
      s.mem.cells (s.readReg64 .x1 + 56#64 + BitVec.ofNat 64 i) := actionByte entry stable contained
  simp only [Memory.read8, bytes]

theorem destinationBytes {sendAPI errorAPI table socket dest payload s t trace}
    (entry : Entry sendAPI errorAPI table socket (.send dest payload) s)
    (done : Discv5.ShellSockaddr.ARM64.Completed .windows (childBase s.pc) (childReturn s.pc) (atChild s) trace t) :
    let layout := sockaddr .windows socket.family dest
    readBytes t.mem (sockaddrAddress s) layout.length = (List.range layout.length).map layout.byte := by
  intro layout
  apply List.map_congr_left
  intro i member
  have hi := List.mem_range.mp member
  have byte := (childDestination entry done).2 i (Nat.lt_of_lt_of_le hi (layoutBound socket dest))
  change UInt8.ofBitVec (t.mem.read8 (sockaddrAddress s + BitVec.ofNat 64 i)) = layout.byte i
  rw [byte]

end Discv5.ShellSend.ARM64.Windows
