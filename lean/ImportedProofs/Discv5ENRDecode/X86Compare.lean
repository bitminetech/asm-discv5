import ImportedProofs.Discv5ENRDecode.X86Run

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
def compared (s : Cpu) (value constant : Val) (n : Nat) : Cpu :=
  {s with flags := Flags.sub .q value constant s.flags, rip := s.rip + BitVec.ofNat 64 n}

def jumped (s : Cpu) (cc : Cc) (distance : Val) (n : Nat) : Cpu :=
  {s with rip := if cc.eval s.flags then s.rip + BitVec.ofNat 64 n + distance else s.rip + BitVec.ofNat 64 n}

def tested (s : Cpu) (reg : GPR) (disp constant : Val) (n : Nat) (cc : Cc) (distance : Val) :=
  jumped (compared s (s.mem.readSize .q (s.regs.get reg + disp)) constant n) cc distance 6

theorem run_compare (a : Authority) (s : Cpu) (reg : GPR) (disp constant : Val) (n : Nat)
    (live : s.ms = none) (read : DataPermitted a ⟨false, s.regs.get reg + disp, 8⟩) :
    Run a s [⟨.bin .cmp .q (.mem (baseAddress reg disp)) (.imm constant), n⟩]
      (compared s (s.mem.readSize .q (s.regs.get reg + disp)) constant n) := by
  refine ⟨⟨⟨[⟨false, s.regs.get reg + disp, 8⟩], ?_, by simpa using read⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, (baseAddress reg disp).addr s (s.rip + BitVec.ofNat 64 n), 8⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    rw [address_at]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_cmp_mem_imm _ _ _ live rfl, address_at, Value.trunc_q]
    rfl

theorem run_jcc (a : Authority) (s : Cpu) (cc : Cc) (distance : Val) (n : Nat)
    (live : s.ms = none) (target : canonical (s.rip + BitVec.ofNat 64 n + distance) = true) :
    Run a s [⟨.jcc cc distance, n⟩] (jumped s cc distance n) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_jcc _ _ live (fun _ => target)]
  rfl

theorem run_test (a : Authority) (s : Cpu) (reg : GPR) (disp constant : Val) (n : Nat)
    (cc : Cc) (distance : Val) (live : s.ms = none)
    (read : DataPermitted a ⟨false, s.regs.get reg + disp, 8⟩)
    (target : canonical (s.rip + BitVec.ofNat 64 n + 6#64 + distance) = true) :
    Run a s [⟨.bin .cmp .q (.mem (baseAddress reg disp)) (.imm constant), n⟩, ⟨.jcc cc distance, 6⟩]
      (tested s reg disp constant n cc distance) := by
  have cmp := run_compare a s reg disp constant n live read
  exact cmp.append (run_jcc _ _ cc distance 6 cmp.live target)

theorem cmp_ne (x y : Val) (flags : Flags) :
    Cc.ne.eval (Flags.sub .q x y flags) = true ↔ x ≠ y := by
  have eq : x - y = 0#64 ↔ x = y := by bv_omega
  simp [Cc.eval, Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc_q, eq]

theorem cmp_be (x y : Val) (flags : Flags) :
    Cc.be.eval (Flags.sub .q x y flags) = true ↔ x.toNat ≤ y.toNat := by
  have eq : x - y = 0#64 ↔ x = y := by bv_omega
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult, Value.uval,
    Value.isZero, Value.trunc_q, eq, ← BitVec.toNat_inj]
  omega

end Discv5.ENRDecode.X86_64
