import Proofs.Discv5ShellReceiveX86_64LinuxChildPeer
import Proofs.Discv5ShellOpenX86_64WindowsTraces

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)
open Discv5.ShellReceive.X86_64.Linux (patch ReadOutside WriteOutside signedByte load store lea Native fetch
  patch_write_byte patch_endpoint_instruction)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def Peer (s : Cpu) (address : Val) : Prop :=
  ¬ Code s address ∧ ¬ Reads s address ∧ ¬ Writes s address ∧
    (∀ op, ¬(stubText s.rip op).Contains address ∧ ¬(iat s.rip op).Contains address ∧ address ≠ api s op)

theorem peer_input {s : Cpu} {a : Val} (peer : Peer s a)
    {base : Val} {n : Nat} (region : ∀ i < n, Reads s (base + BitVec.ofNat 64 i)) :
    ∀ i < n, a ≠ base + BitVec.ofNat 64 i := by
  intro i fit same
  exact peer.2.1 (same ▸ region i fit)

theorem peer_output {s : Cpu} {a : Val} (peer : Peer s a)
    {base : Val} {n : Nat} (region : ∀ i < n, Writes s (base + BitVec.ofNat 64 i)) :
    ∀ i < n, a ≠ base + BitVec.ofNat 64 i := by
  intro i fit same
  exact peer.2.2.1 (same ▸ region i fit)

theorem peer_return {g ep s a} (e : Entry g ep s)
    (peer : Peer s a) (b : BitVec 8) :
    continuation (patch s a b) = continuation s := by
  apply patch_readN
  apply peer_input peer
  intro i fit
  right
  left
  exact Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) fit

theorem AccessWithin.peer {s : Cpu} {obs : Discv5.Action.X86_64.Access} {a : Val}
    (inside : AccessWithin s obs) (away : Peer s a) :
    ReadOutside a obs ∧ WriteOutside a obs :=
  ⟨fun p n read => peer_input away (inside.reads p n read),
    fun p n write => peer_output away (inside.writes p n write)⟩

local macro "patch_native_step" u:ident a:ident byte:ident rd:ident wr:ident live:ident : tactic =>
  `(tactic| (
    refine ⟨rfl, ?_⟩
    have read (p k) (eq : (observe $u _).read = some (p,k)) :
        (patchMemory ($u).mem $a $byte).readN p k = ($u).mem.readN p k :=
      patch_readN _ _ _ _ _ ($rd p k eq)
    have write (p k) (eq : (observe $u _).write = some (p,k)) (v : Val) :
        (patchMemory ($u).mem $a $byte).writeN p v k = patchMemory (($u).mem.writeN p v k) $a $byte :=
      patch_writeN _ _ _ _ _ _ ($wr p k eq)
    simp [observe, Discv5.ShellSend.X86_64.memoryOperand, Discv5.ShellSend.X86_64.leaOp,
      load, store, lea, signedByte, Ea.addr, Ea.offset, Regs.get, Size.bytes] at read write
    have liveState := $live
    simp (config := { maxSteps := 25000 }) [step, liveState, Cpu.stopped, wellFormed2, Operand.isMem, Operand.locked, Cpu.setRip, Cpu.setReg,
      Cpu.push, Cpu.popValue, Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
      Cpu.readMem, Cpu.writeMem, Cpu.undefBit, Oracle.draw, Regs.set, Regs.get, Value.writeView,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Cpu.setRipChecked, Cpu.halt, Cpu.setMdPair, Cpu.mdHi,
      Discv5.ShellSend.X86_64.memoryOperand, Discv5.ShellSend.X86_64.leaOp, load, store, lea, signedByte, patch,
      Mem.readSize, Mem.writeSize, Size.bytes, stringIter, repApplies, RepPrefix.terminates, read, write]
    <;> (repeat first | (split <;> simp_all (config := { maxSteps := 25000 }) [Cpu.halt, Cpu.setRipChecked, patch]) | rfl)
  ))

private theorem patch_block0 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 0 ≤ i.val) (high : i.val < 10)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 0 ≤ n at low
  change n < 10 at high
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block1 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 10 ≤ i.val) (high : i.val < 20)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 10 ≤ n at low
  change n < 20 at high
  have options : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block2 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 20 ≤ i.val) (high : i.val < 30)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 20 ≤ n at low
  change n < 30 at high
  have options : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block3 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 30 ≤ i.val) (high : i.val < 40)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 30 ≤ n at low
  change n < 40 at high
  have options : n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block4 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 40 ≤ i.val) (high : i.val < 50)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 40 ≤ n at low
  change n < 50 at high
  have options : n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨ n = 48 ∨ n = 49 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block5 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 50 ≤ i.val) (high : i.val < 60)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 50 ≤ n at low
  change n < 60 at high
  have options : n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block6 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 60 ≤ i.val) (high : i.val < 70)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 60 ≤ n at low
  change n < 70 at high
  have options : n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block7 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 70 ≤ i.val) (high : i.val < 80)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 70 ≤ n at low
  change n < 80 at high
  have options : n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block8 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 80 ≤ i.val) (high : i.val < 90)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 80 ≤ n at low
  change n < 90 at high
  have options : n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 ∨ n = 85 ∨ n = 86 ∨ n = 87 ∨ n = 88 ∨ n = 89 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block9 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 90 ≤ i.val) (high : i.val < 100)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 90 ≤ n at low
  change n < 100 at high
  have options : n = 90 ∨ n = 91 ∨ n = 92 ∨ n = 93 ∨ n = 94 ∨ n = 95 ∨ n = 96 ∨ n = 97 ∨ n = 98 ∨ n = 99 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block10 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 100 ≤ i.val) (high : i.val < 110)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 100 ≤ n at low
  change n < 110 at high
  have options : n = 100 ∨ n = 101 ∨ n = 102 ∨ n = 103 ∨ n = 104 ∨ n = 105 ∨ n = 106 ∨ n = 107 ∨ n = 108 ∨ n = 109 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

private theorem patch_block11 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 110 ≤ i.val) (high : i.val < 116)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 110 ≤ n at low
  change n < 116 at high
  have options : n = 110 ∨ n = 111 ∨ n = 112 ∨ n = 113 ∨ n = 114 ∨ n = 115 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

theorem patch_user (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (patch u a byte) instr = observe u instr ∧
      step instr (patch u a byte) = patch (step instr u) a byte := by
  have imageEnd : i.val < 116 := i.isLt
  by_cases bound0 : i.val < 10
  · exact patch_block0 i u instr a byte (by omega) bound0 code live rd wr
  by_cases bound1 : i.val < 20
  · exact patch_block1 i u instr a byte (by omega) bound1 code live rd wr
  by_cases bound2 : i.val < 30
  · exact patch_block2 i u instr a byte (by omega) bound2 code live rd wr
  by_cases bound3 : i.val < 40
  · exact patch_block3 i u instr a byte (by omega) bound3 code live rd wr
  by_cases bound4 : i.val < 50
  · exact patch_block4 i u instr a byte (by omega) bound4 code live rd wr
  by_cases bound5 : i.val < 60
  · exact patch_block5 i u instr a byte (by omega) bound5 code live rd wr
  by_cases bound6 : i.val < 70
  · exact patch_block6 i u instr a byte (by omega) bound6 code live rd wr
  by_cases bound7 : i.val < 80
  · exact patch_block7 i u instr a byte (by omega) bound7 code live rd wr
  by_cases bound8 : i.val < 90
  · exact patch_block8 i u instr a byte (by omega) bound8 code live rd wr
  by_cases bound9 : i.val < 100
  · exact patch_block9 i u instr a byte (by omega) bound9 code live rd wr
  by_cases bound10 : i.val < 110
  · exact patch_block10 i u instr a byte (by omega) bound10 code live rd wr
  exact patch_block11 i u instr a byte (by omega) imageEnd code live rd wr

end Discv5.ShellOpen.X86_64.Windows
