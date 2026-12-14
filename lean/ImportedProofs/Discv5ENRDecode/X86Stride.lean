import ImportedProofs.Discv5ENRDecode.X86OrderEvents
import ImportedProofs.Discv5ENRDecode.X86ScanGuard
import ImportedProofs.Discv5ENRDecode.X86Special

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
open Crypto.Poly1305.X86_64 (move move_effect)

def copyReg (t : Cpu) (dst src : GPR) :=
  {t with regs := t.regs.set dst (t.regs.get src), rip := t.rip + 3#64}

def stride (t : Cpu) (reg : GPR) : Cpu :=
  let value := t.regs.get reg <<< 5
  {t with
    regs := t.regs.set reg value, rip := t.rip + 4#64
    flags := Flags.shiftFlags .shl .q (t.regs.get reg) value 5
      (t.oracle.bits t.oracle.cursor) (t.oracle.bits (t.oracle.cursor + 1))
      (t.oracle.bits (t.oracle.cursor + 2)) t.flags
    oracle := {t.oracle with cursor := t.oracle.cursor + 3}}

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem run_copyReg (a : Authority) (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    Run a s [move dst src] (copyReg s dst src) :=
  ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, move_effect s dst src live, live⟩

theorem stride_step (t : Cpu) (reg : GPR) (live : t.ms = none) :
    step ⟨.shift .shl .q (.reg reg) (.imm8 5), 4⟩ t = stride t reg := by
  rw [step_shift_reg_nonzero _ _ _ _ live (by decide)]
  simp only [Cpu.getReg, Value.trunc_q, Value.writeView_q]
  rfl

theorem stride_value (t : Cpu) (reg : GPR) (i : Nat) (index : t.regs.get reg = BitVec.ofNat 64 i) :
    (stride t reg).regs.get reg = BitVec.ofNat 64 (32 * i) := by
  simp only [stride, Regs.get_set_same, index, BitVec.shiftLeft_eq_mul_twoPow,
    BitVec.ofNat_mul, BitVec.mul_comm (BitVec.ofNat 64 32)]
  rfl

def keyStride (t : Cpu) := stride (copyReg t .rcx .r15) .rcx

theorem ScanState.stride_key (r : ScanState s t a off wire rows) (pc : t.rip = base + 305#64)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a) :
    ∃ seen, Limited 3 (family base layout) a t seen (keyStride t) ∧
      seen = blockEvents base .at305 {} ++ [(base + 308#64, Extra.stride.instr, [])] ∧
      ScanState s (keyStride t) a off wire rows ∧ (keyStride t).rip = base + 312#64 ∧
      (keyStride t).regs.get .rcx = BitVec.ofNat 64 (32 * (t.regs.get .r15).toNat) := by
  let c := copyReg t .rcx .r15
  have start : Run a t Block.at305.ops c := run_copyReg a t .rcx .r15 r.regs.live
  have first := start.replay (b := .at305) pc image code
  have next : c.rip = base + 308#64 := by simp only [c, copyReg, pc, BitVec.add_assoc]; rfl
  have second := Special.keyRow.replay next start.live
    (first.keeps_code ⟨code.code, code.separate⟩ image) code (by simp [Special.operation, Extra.data])
  rw [show step Special.keyRow.operation.instr c = keyStride t from stride_step c .rcx start.live] at second
  refine ⟨_, ⟨first.append second, by count_steps⟩, ?_, ⟨⟨⟨r.regs.live, r.regs.forward, r.regs.stack,
    r.regs.input, r.regs.scratch, r.regs.output⟩, ⟨r.frame.live, r.frame.stack, r.frame.link,
    r.frame.saved⟩, r.table, r.root, r.count⟩, r.payload, r.bytes, r.signature, r.seq⟩, ?_,
    stride_value c .rcx _ ?_⟩
  · have head : parentTrace Block.at305.ops t = blockEvents base .at305 {} :=
      trace305 r.regs.live rfl pc
    rw [head, next]; rfl
  · change c.rip + 4#64 = _
    rw [next, BitVec.add_assoc]; rfl
  · change t.regs.get .r15 = _
    simp

end Discv5.ENRDecode.X86_64
