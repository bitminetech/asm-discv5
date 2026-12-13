import Proofs.Discv5ShellReceiveX86_64WindowsNativePeer

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_outside patch_readN patch_writeN)
open Discv5.ShellReceive.X86_64.Linux (ReadOutside WriteOutside load store lea signedByte)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

local macro "patch_native_step" u:ident a:ident byte:ident rd:ident wr:ident live:ident : tactic =>
  `(tactic| (
    refine ⟨rfl, ?_⟩
    have read (p k) (eq : (observe $u _).read = some (p,k)) :
        (patchMemory ($u).mem $a $byte).readN p k = ($u).mem.readN p k :=
      patch_readN _ _ _ _ _ ($rd p k eq)
    have write (p k) (eq : (observe $u _).write = some (p,k)) (v : Val) :
        (patchMemory ($u).mem $a $byte).writeN p v k = patchMemory (($u).mem.writeN p v k) $a $byte :=
      patch_writeN _ _ _ _ _ _ ($wr p k eq)
    simp [observe, Discv5.ShellReceive.X86_64.Linux.observe, Discv5.ShellSend.X86_64.memoryOperand, Discv5.ShellSend.X86_64.leaOp,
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



private theorem peer_slots_0 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 0 ≤ slot.val) (high : slot.val < 8)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, fits⟩ := slot
  change 0 ≤ n at low
  change n < 8 at high
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals patch_native_step s a byte rd wr live

private theorem peer_slots_8 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 8 ≤ slot.val) (high : slot.val < 16)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, fits⟩ := slot
  change 8 ≤ n at low
  change n < 16 at high
  have options : n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals patch_native_step s a byte rd wr live

private theorem peer_slots_16 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 16 ≤ slot.val) (high : slot.val < 24)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, fits⟩ := slot
  change 16 ≤ n at low
  change n < 24 at high
  have options : n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals patch_native_step s a byte rd wr live

private theorem peer_slots_24 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 24 ≤ slot.val) (high : slot.val < 32)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, fits⟩ := slot
  change 24 ≤ n at low
  change n < 32 at high
  have options : n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals patch_native_step s a byte rd wr live

private theorem peer_slots_32 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 32 ≤ slot.val) (high : slot.val < 40)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, fits⟩ := slot
  change 32 ≤ n at low
  change n < 40 at high
  have options : n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals patch_native_step s a byte rd wr live

private theorem peer_slots_40 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 40 ≤ slot.val) (high : slot.val < 48)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, fits⟩ := slot
  change 40 ≤ n at low
  change n < 48 at high
  have options : n = 40 ∨ n = 41 ∨ n = 42 ∨ n = 43 ∨ n = 44 ∨ n = 45 ∨ n = 46 ∨ n = 47 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals patch_native_step s a byte rd wr live

private theorem peer_slots_48 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 48 ≤ slot.val) (high : slot.val < 56)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, fits⟩ := slot
  change 48 ≤ n at low
  change n < 56 at high
  have options : n = 48 ∨ n = 49 ∨ n = 50 ∨ n = 51 ∨ n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals patch_native_step s a byte rd wr live

private theorem peer_slots_56 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 56 ≤ slot.val) (high : slot.val < 64)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, fits⟩ := slot
  change 56 ≤ n at low
  change n < 64 at high
  have options : n = 56 ∨ n = 57 ∨ n = 58 ∨ n = 59 ∨ n = 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals patch_native_step s a byte rd wr live

private theorem peer_slots_64 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 64 ≤ slot.val) (high : slot.val < 72)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, fits⟩ := slot
  change 64 ≤ n at low
  change n < 72 at high
  have options : n = 64 ∨ n = 65 ∨ n = 66 ∨ n = 67 ∨ n = 68 ∨ n = 69 ∨ n = 70 ∨ n = 71 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals patch_native_step s a byte rd wr live

private theorem peer_slots_72 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 72 ≤ slot.val) (high : slot.val < 80)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, fits⟩ := slot
  change 72 ≤ n at low
  change n < 80 at high
  have options : n = 72 ∨ n = 73 ∨ n = 74 ∨ n = 75 ∨ n = 76 ∨ n = 77 ∨ n = 78 ∨ n = 79 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals cases decoded
  all_goals patch_native_step s a byte rd wr live

private theorem peer_slots_80 (slot : Fin chunks.length) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (low : 80 ≤ slot.val) (high : slot.val < 82)
    (decoded : decode (Site.wrapper slot).encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  obtain ⟨n, fits⟩ := slot
  change 80 ≤ n at low
  change n < 82 at high
  have options : n = 80 ∨ n = 81 := by omega
  rcases options with rfl | rfl
  all_goals cases decoded
  all_goals patch_native_step s a byte rd wr live

theorem instruction_peer (site : Site) (s : Cpu) (instr : Instr) (a : Val) (byte : BitVec 8)
    (decoded : decode site.encoding = some instr) (live : s.ms = none)
    (rd : ReadOutside a (observe s instr)) (wr : WriteOutside a (observe s instr)) :
    observe (patch s a byte) instr = observe s instr ∧
      step instr (patch s a byte) = patch (step instr s) a byte := by
  cases site with
  | wrapper slot =>
    by_cases bound0 : slot.val < 8
    · exact peer_slots_0 slot s instr a byte (by omega) bound0 decoded live rd wr
    by_cases bound8 : slot.val < 16
    · exact peer_slots_8 slot s instr a byte (by omega) bound8 decoded live rd wr
    by_cases bound16 : slot.val < 24
    · exact peer_slots_16 slot s instr a byte (by omega) bound16 decoded live rd wr
    by_cases bound24 : slot.val < 32
    · exact peer_slots_24 slot s instr a byte (by omega) bound24 decoded live rd wr
    by_cases bound32 : slot.val < 40
    · exact peer_slots_32 slot s instr a byte (by omega) bound32 decoded live rd wr
    by_cases bound40 : slot.val < 48
    · exact peer_slots_40 slot s instr a byte (by omega) bound40 decoded live rd wr
    by_cases bound48 : slot.val < 56
    · exact peer_slots_48 slot s instr a byte (by omega) bound48 decoded live rd wr
    by_cases bound56 : slot.val < 64
    · exact peer_slots_56 slot s instr a byte (by omega) bound56 decoded live rd wr
    by_cases bound64 : slot.val < 72
    · exact peer_slots_64 slot s instr a byte (by omega) bound64 decoded live rd wr
    by_cases bound72 : slot.val < 80
    · exact peer_slots_72 slot s instr a byte (by omega) bound72 decoded live rd wr
    exact peer_slots_80 slot s instr a byte (by omega) slot.isLt decoded live rd wr
  | pollThunk | receiveThunk | errorThunk =>
    cases decoded
    all_goals patch_native_step s a byte rd wr live

theorem instruction_loan_peer {api owner address g s instr} (peer : Peer api owner address)
    (site : Site) (decoded : decode site.encoding = some instr) (live : s.ms = none)
    (loan : AccessLoan g owner s instr) (byte : BitVec 8) :
    AccessLoan g (patch owner address byte) (patch s address byte) instr ∧
      observe (patch s address byte) instr = observe s instr ∧
      step instr (patch s address byte) = patch (step instr s) address byte := by
  have result := instruction_peer site s instr address byte decoded live
    (fun p size read => peer_read peer (loan.1 p size read))
    (fun p size write => peer_write peer (loan.2 p size write))
  refine ⟨?_, result⟩
  change AccessLoan g owner (patch s address byte) instr
  unfold AccessLoan
  rw [result.1]
  exact loan

theorem fetch_peer {api table socket deadline owner address g s} {site : Site} (peer : Peer api owner address)
    (entry : Entry g api table socket deadline owner) (pc : s.rip = site.pc owner.rip)
    (byte : BitVec 8) :
    fetch (patch s address byte) site.encoding.length = fetch s site.encoding.length := by
  unfold fetch Discv5.ShellNow.X86_64.Windows.fetch
  apply List.map_congr_left
  intro i member
  have fit := List.mem_range.mp member
  have apart : address ≠ s.rip + BitVec.ofNat 64 i := by
    have code (r : Region) (listed : r ∈ linkedCode owner) :=
      peer_region peer (r := r) (by simp [listed]) (entry.regionsValid _ (by simp [listed]))
    rw [pc]
    cases site with
    | wrapper index =>
      obtain ⟨_, bound, _⟩ := wrapperShape index
      change i < chunks[index.val]!.length at fit
      change address ≠ owner.rip + BitVec.ofNat 64 offsets[index.val]! + BitVec.ofNat 64 i
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code ⟨owner.rip, body.length⟩ (by simp [linkedCode, codeRegions]) _ (by change offsets[index.val]! + i < body.length; omega)
    | pollThunk =>
      exact code ⟨pollPC owner.rip, 6⟩ (by simp [linkedCode, codeRegions]) i fit
    | receiveThunk =>
      exact code ⟨receivePC owner.rip, 6⟩ (by simp [linkedCode, codeRegions]) i fit
    | errorThunk =>
      exact code ⟨errorPC owner.rip, 6⟩ (by simp [linkedCode, codeRegions]) i fit
  exact congrArg (fun v : BitVec 8 => UInt8.ofNat v.toNat) (patch_outside _ _ _ _ apart.symm)

end Discv5.ShellReceive.X86_64.Windows
