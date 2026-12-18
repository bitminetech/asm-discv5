import Proofs.Discv5ShellReceiveX86_64LinuxChildPeer
import Proofs.Discv5ShellOpenX86_64MacOSAmbient

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)
open Discv5.ShellReceive.X86_64.Linux (ReadOutside WriteOutside signedByte load store lea fetch
  patch_write_byte patch_endpoint_instruction)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def Peer (s : Cpu) (address : Val) : Prop :=
  ¬ Code s address ∧ ¬ Reads s address ∧ ¬ Writes s address

theorem peer_input {s : Cpu} {a : Val} (peer : Peer s a)
    {base : Val} {n : Nat} (region : ∀ i < n, Reads s (base + BitVec.ofNat 64 i)) :
    ∀ i < n, a ≠ base + BitVec.ofNat 64 i := by
  intro i fit same
  exact peer.2.1 (same ▸ region i fit)

theorem peer_output {s : Cpu} {a : Val} (peer : Peer s a)
    {base : Val} {n : Nat} (region : ∀ i < n, Writes s (base + BitVec.ofNat 64 i)) :
    ∀ i < n, a ≠ base + BitVec.ofNat 64 i := by
  intro i fit same
  exact peer.2.2 (same ▸ region i fit)

theorem peer_return {g ep s a} (e : Entry g ep s)
    (peer : Peer s a) (b : BitVec 8) :
    continuation (Discv5.ShellReceive.X86_64.Linux.patch s a b) = continuation s := by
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
      Discv5.ShellSend.X86_64.memoryOperand, Discv5.ShellSend.X86_64.leaOp, load, store, lea, signedByte, Discv5.ShellReceive.X86_64.Linux.patch,
      Mem.readSize, Mem.writeSize, Size.bytes, stringIter, repApplies, RepPrefix.terminates, read, write]
    <;> (repeat first | (split <;> simp_all (config := { maxSteps := 25000 }) [Cpu.halt, Cpu.setRipChecked, Discv5.ShellReceive.X86_64.Linux.patch]) | rfl)
  ))

omit host in
private theorem patch_block0 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 0 ≤ i.val) (high : i.val < 10)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (Discv5.ShellReceive.X86_64.Linux.patch u a byte) instr = observe u instr ∧
      step instr (Discv5.ShellReceive.X86_64.Linux.patch u a byte) = Discv5.ShellReceive.X86_64.Linux.patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 0 ≤ n at low
  change n < 10 at high
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

omit host in
private theorem patch_block1 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 10 ≤ i.val) (high : i.val < 20)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (Discv5.ShellReceive.X86_64.Linux.patch u a byte) instr = observe u instr ∧
      step instr (Discv5.ShellReceive.X86_64.Linux.patch u a byte) = Discv5.ShellReceive.X86_64.Linux.patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 10 ≤ n at low
  change n < 20 at high
  have options : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨
      n = 18 ∨ n = 19 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

omit host in
private theorem patch_block2 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 20 ≤ i.val) (high : i.val < 30)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (Discv5.ShellReceive.X86_64.Linux.patch u a byte) instr = observe u instr ∧
      step instr (Discv5.ShellReceive.X86_64.Linux.patch u a byte) = Discv5.ShellReceive.X86_64.Linux.patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 20 ≤ n at low
  change n < 30 at high
  have options : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨
      n = 28 ∨ n = 29 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

omit host in
private theorem patch_block3 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 30 ≤ i.val) (high : i.val < 40)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (Discv5.ShellReceive.X86_64.Linux.patch u a byte) instr = observe u instr ∧
      step instr (Discv5.ShellReceive.X86_64.Linux.patch u a byte) = Discv5.ShellReceive.X86_64.Linux.patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 30 ≤ n at low
  change n < 40 at high
  have options : n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨
      n = 38 ∨ n = 39 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

omit host in
private theorem patch_block4 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 40 ≤ i.val) (high : i.val < 50)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (Discv5.ShellReceive.X86_64.Linux.patch u a byte) instr = observe u instr ∧
      step instr (Discv5.ShellReceive.X86_64.Linux.patch u a byte) = Discv5.ShellReceive.X86_64.Linux.patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 40 ≤ n at low
  change n < 50 at high
  have options : n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 ∨
      n = 48 ∨ n = 49 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

omit host in
private theorem patch_block5 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 50 ≤ i.val) (high : i.val < 60)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (Discv5.ShellReceive.X86_64.Linux.patch u a byte) instr = observe u instr ∧
      step instr (Discv5.ShellReceive.X86_64.Linux.patch u a byte) = Discv5.ShellReceive.X86_64.Linux.patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 50 ≤ n at low
  change n < 60 at high
  have options : n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 ∨
      n = 58 ∨ n = 59 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

omit host in
private theorem patch_block6 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 60 ≤ i.val) (high : i.val < 70)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (Discv5.ShellReceive.X86_64.Linux.patch u a byte) instr = observe u instr ∧
      step instr (Discv5.ShellReceive.X86_64.Linux.patch u a byte) = Discv5.ShellReceive.X86_64.Linux.patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 60 ≤ n at low
  change n < 70 at high
  have options : n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 ∨ n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨
      n = 68 ∨ n = 69 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

omit host in
private theorem patch_block7 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 70 ≤ i.val) (high : i.val < 80)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (Discv5.ShellReceive.X86_64.Linux.patch u a byte) instr = observe u instr ∧
      step instr (Discv5.ShellReceive.X86_64.Linux.patch u a byte) = Discv5.ShellReceive.X86_64.Linux.patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 70 ≤ n at low
  change n < 80 at high
  have options : n = 70 ∨ n = 71 ∨ n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨
      n = 78 ∨ n = 79 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

omit host in
private theorem patch_block8 (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 80 ≤ i.val) (high : i.val < 85)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (Discv5.ShellReceive.X86_64.Linux.patch u a byte) instr = observe u instr ∧
      step instr (Discv5.ShellReceive.X86_64.Linux.patch u a byte) = Discv5.ShellReceive.X86_64.Linux.patch (step instr u) a byte := by
  obtain ⟨n, bound⟩ := i
  change 80 ≤ n at low
  change n < 85 at high
  have options : n = 80 ∨ n = 81 ∨ n = 82 ∨ n = 83 ∨ n = 84 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl
  all_goals cases code
  all_goals patch_native_step u a byte rd wr live

omit host in
theorem patch_user (i : Slot) (u : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (code : decode (bytesAt i) = some instr) (live : u.ms = none)
    (rd : ReadOutside a (observe u instr)) (wr : WriteOutside a (observe u instr)) :
    observe (Discv5.ShellReceive.X86_64.Linux.patch u a byte) instr = observe u instr ∧
      step instr (Discv5.ShellReceive.X86_64.Linux.patch u a byte) = Discv5.ShellReceive.X86_64.Linux.patch (step instr u) a byte := by
  have imageEnd : i.val < 85 := i.isLt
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
  exact patch_block8 i u instr a byte (by omega) imageEnd code live rd wr
end Discv5.ShellOpen.X86_64.MacOS
