import ImportedProofs.Discv5ENRDecode.X86KeyRead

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
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record)

def compareQ (s : Cpu) (x y : GPR) (cc : Cc) (delta : Val) (n : Nat) :=
  jumped (compared s (s.regs.get x) (s.regs.get y) 3) cc delta n

def jumpTo (s : Cpu) (distance : Val) (n : Nat) :=
  {s with rip := s.rip + BitVec.ofNat 64 n + distance}

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem run_compareQ (a : Authority) (s : Cpu) (x y : GPR) (cc : Cc) (delta : Val) (n : Nat)
    (live : s.ms = none) (target : canonical (s.rip + 3#64 + BitVec.ofNat 64 n + delta) = true) :
    Run a s [⟨.bin .cmp .q (.reg x) (.reg y), 3⟩, ⟨.jcc cc delta, n⟩] (compareQ s x y cc delta n) := by
  have cmp : Run a s [⟨.bin .cmp .q (.reg x) (.reg y), 3⟩]
      (compared s (s.regs.get x) (s.regs.get y) 3) := by
    refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
    simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_cmp_reg_reg _ _ _ live]
    simp [compared, Cpu.getReg, Value.trunc_q]
  exact cmp.append (run_jcc _ _ cc delta n cmp.live target)

theorem run_jump (a : Authority) (s : Cpu) (delta : Val) (n : Nat)
    (live : s.ms = none) (target : canonical (s.rip + BitVec.ofNat 64 n + delta) = true) :
    Run a s [⟨.jmp (.rel delta), n⟩] (jumpTo s delta n) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  exact step_jmp_rel _ live target

theorem cmp_b (x y : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = true ↔ x.toNat < y.toNat := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc_q]

theorem cmp_a (x y : Val) (f : Flags) :
    Cc.a.eval (Flags.sub .q x y f) = true ↔ y.toNat < x.toNat := by
  have eq : x - y = 0#64 ↔ x = y := by bv_omega
  simp [Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult, Value.uval,
    Value.isZero, Value.trunc_q, eq, ← BitVec.toNat_inj]
  omega

structure OrderFrame (t u : Cpu) : Prop where
  live : u.ms = none
  forward : u.flags.df = t.flags.df
  mem : u.mem = t.mem
  stack : u.regs.get .rsp = t.regs.get .rsp
  input : u.regs.get .rbx = t.regs.get .rbx
  scratch : u.regs.get .rbp = t.regs.get .rbp
  output : u.regs.get .r12 = t.regs.get .r12
  payload : u.regs.get .r13 = t.regs.get .r13
  root : u.regs.get .r14 = t.regs.get .r14
  index : u.regs.get .r15 = t.regs.get .r15
  prior : u.regs.get .rdi = t.regs.get .rdi
  key : u.regs.get .rsi = t.regs.get .rsi
  width : u.regs.get .rdx = t.regs.get .rdx
  savedWidth : u.regs.get .r8 = t.regs.get .r8

theorem OrderFrame.trans (f : OrderFrame s t) (g : OrderFrame t u) : OrderFrame s u :=
  ⟨g.live, g.forward.trans f.forward, g.mem.trans f.mem, g.stack.trans f.stack, g.input.trans f.input,
    g.scratch.trans f.scratch, g.output.trans f.output, g.payload.trans f.payload, g.root.trans f.root,
    g.index.trans f.index, g.prior.trans f.prior, g.key.trans f.key, g.width.trans f.width,
    g.savedWidth.trans f.savedWidth⟩

theorem OrderFrame.scan (f : OrderFrame t u) (r : ScanState s t a off wire rows) :
    ScanState s u a off wire rows := by
  have regs : ParseRegisters s u := ⟨f.live, f.forward.trans r.regs.forward, f.stack.trans r.regs.stack,
    f.input.trans r.regs.input, f.scratch.trans r.regs.scratch, f.output.trans r.regs.output⟩
  refine ⟨⟨regs, ⟨f.live, regs.stack, ?_, ?_⟩, ?_, f.root.trans r.root, ?_⟩,
    f.payload.trans r.payload, ?_, ?_, ?_⟩
  all_goals rw [f.mem]
  · exact r.frame.link
  · exact r.frame.saved
  · exact r.table
  · exact r.count
  · exact r.bytes
  · exact r.signature
  · exact r.seq

end Discv5.ENRDecode.X86_64
