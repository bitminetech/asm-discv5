import ImportedProofs.Secp256k1ECDH.X86_64.Replay
import Proofs.P256PointLoad.X86Paths

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants execute_live_before localAccesses)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape wrapper_form)
open Crypto.P256.PointLoad.X86_64 (scalar_access)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem wrapper_fragment_traced {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded instructions base s) (code : CodeAuthority instructions base a)
    (grants : DataGrants a ops s) (live : (execute ops s).ms = none) :
    LinkedReplay (familyAt base) a s (publicEvents ops s) (execute ops s) ∧
      (publicEvents ops s).length = ops.length := by
  induction ops generalizing s off with
  | nil => exact ⟨.nil _, rfl⟩
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨parsed, size, fit⟩, supported⟩, linear⟩, rest⟩ := checked
    have form := wrapper_form supported
    obtain ⟨⟨data, observed, allowed⟩, remaining⟩ := grants
    have seen : wrapperObserves s i = some data := (scalar_access supported).trans observed
    have access : PermittedAccesses a s i data := by
      refine ⟨?_, allowed⟩
      rintro _ ⟨j, inside, rfl⟩
      change j < i.len at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by omega)
    have running := execute_live_before (i :: tail) s live
    have fetch := fetch_loaded image pc fit parsed
    have first : LinkedReplay (familyAt base) a s [(s.rip, i, data)] (step i s) :=
      .step (r := Image.wrapper) running fetch (.scalar form) seen access (.nil _)
    change LinkedReplay (familyAt base) a s
      ((s.rip, i, (localAccesses s i).getD []) :: publicEvents tail (step i s)) (execute (i :: tail) s) ∧
        ((s.rip, i, (localAccesses s i).getD []) :: publicEvents tail (step i s)).length = (i :: tail).length
    rw [observed]
    cases tail with
    | nil => exact ⟨first, rfl⟩
    | cons op more =>
      have nextLive := execute_live_before (op :: more) (step i s) live
      have nextPC := form.next_pc running nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      obtain ⟨later, length⟩ := ih rest nextPC (first.keeps_code code image) remaining live
      exact ⟨first.append later, congrArg Nat.succ length⟩

theorem wrapper_fragment {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkFragment off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded instructions base s) (code : CodeAuthority instructions base a)
    (grants : DataGrants a ops s) (live : (execute ops s).ms = none) :
    ∃ events, LinkedReplay (familyAt base) a s events (execute ops s) ∧ events.length = ops.length := by
  exact ⟨publicEvents ops s, wrapper_fragment_traced checked pc image code grants live⟩

def testStatus : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def branchReject : Instr := ⟨.jcc .ne 0x106#64, 6⟩
def dispatch : List Instr := [testStatus, branchReject]

structure Dispatched (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + (if s.regs.get .rax = 0#64 then 0x2f#64 else 0x135#64)
  regs : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

set_option linter.unusedSimpArgs false in
theorem dispatch_effect {base : Val} {s : Cpu} (atReturn : s.rip = base + 0x26#64)
    (live : s.ms = none) (target : canonical (base + 0x135#64) = true) :
    Dispatched base s (execute dispatch s) := by
  let t := step testStatus s
  have test : t = {s with
      flags := Flags.logic .q (s.regs.get .rax) s.oracle.draw.1 s.flags
      oracle := s.oracle.draw.2
      rip := s.rip + 3#64} := by
    simp [t, testStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Value.trunc_q]
  have ready : t.ms = none := by rw [test]; exact live
  have canonicalBranch : canonical (t.rip + 6#64 + 0x106#64) = true := by
    rw [test, atReturn]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using target
  have zero : t.flags.zf = (s.regs.get .rax == 0#64) := by
    simp [test, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]
  change Dispatched base s (step branchReject t)
  rw [branchReject, step_jcc _ _ ready (fun _ => canonicalBranch)]
  simp only [Cc.eval, zero]
  by_cases status : s.regs.get .rax = 0#64 <;>
    constructor <;> simp [status, Cpu.setRip, test, atReturn, BitVec.add_assoc, live]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem dispatch_checked : checkFragment 0x26 dispatch = true := by decide +kernel

theorem dispatch_replay {base : Val} {s : Cpu} {a : Authority}
    (atReturn : s.rip = base + 0x26#64) (live : s.ms = none)
    (target : canonical (base + 0x135#64) = true)
    (image : loaded instructions base s) (code : CodeAuthority instructions base a)
    (grants : DataGrants a dispatch s) :
    LinkedReplay (familyAt base) a s (publicEvents dispatch s) (execute dispatch s) :=
  (wrapper_fragment_traced dispatch_checked atReturn image code grants (dispatch_effect atReturn live target).live).1

end Discv5.Imported.Secp256k1ECDH.X86_64
